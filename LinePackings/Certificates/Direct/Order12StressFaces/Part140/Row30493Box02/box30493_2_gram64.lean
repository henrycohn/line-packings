module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram42_right.bind (run row30493Orientation.signs 6 0x3120215387929832b3613120))).map Grid.toRows)
private def box30493_2_gram64_run0 : Option (Grid 12) := box30493_2_gram64_run0Rows.map Grid.ofRows
private theorem box30493_2_gram64_run0_eq : (box30493_2_gram42_right.bind (run row30493Orientation.signs 6 0x3120215387929832b3613120)) = box30493_2_gram64_run0 := by decide +kernel

private theorem box30493_2_gram64_run : box30493_2_gram42_right.bind (run row30493Orientation.signs 6 0x3120215387929832b3613120) = box30493_2_gram64_run0 :=
  box30493_2_gram64_run0_eq

private def box30493_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram64_run0 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box30493_2_gram64_left : Option (Grid 12) := box30493_2_gram64_leftRows.map Grid.ofRows
private theorem box30493_2_gram64_left_eq : splitChild? row30493Orientation.signs box30493_2_gram64_run0 0 0 3 5 (-86682027774671) false = box30493_2_gram64_left := by decide +kernel

private def box30493_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram64_run0 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box30493_2_gram64_right : Option (Grid 12) := box30493_2_gram64_rightRows.map Grid.ofRows
private theorem box30493_2_gram64_right_eq : splitChild? row30493Orientation.signs box30493_2_gram64_run0 0 0 3 5 (-86682027774671) true = box30493_2_gram64_right := by decide +kernel

private def box30493_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram64_left.bind (run row30493Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box30493_2_gram65_run0 : Option (Grid 12) := box30493_2_gram65_run0Rows.map Grid.ofRows
private theorem box30493_2_gram65_run0_eq : (box30493_2_gram64_left.bind (run row30493Orientation.signs 2 0x31202153)) = box30493_2_gram65_run0 := by decide +kernel

private theorem box30493_2_gram65_run : box30493_2_gram64_left.bind (run row30493Orientation.signs 2 0x31202153) = box30493_2_gram65_run0 :=
  box30493_2_gram65_run0_eq

private def box30493_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram65_run0 0 0 2 3 (98503444083134) false).map Grid.toRows)
private def box30493_2_gram65_left : Option (Grid 12) := box30493_2_gram65_leftRows.map Grid.ofRows
private theorem box30493_2_gram65_left_eq : splitChild? row30493Orientation.signs box30493_2_gram65_run0 0 0 2 3 (98503444083134) false = box30493_2_gram65_left := by decide +kernel

private def box30493_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram65_run0 0 0 2 3 (98503444083134) true).map Grid.toRows)
private def box30493_2_gram65_right : Option (Grid 12) := box30493_2_gram65_rightRows.map Grid.ofRows
private theorem box30493_2_gram65_right_eq : splitChild? row30493Orientation.signs box30493_2_gram65_run0 0 0 2 3 (98503444083134) true = box30493_2_gram65_right := by decide +kernel

private def box30493_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram65_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_2_gram66_run0 : Option (Grid 12) := box30493_2_gram66_run0Rows.map Grid.ofRows
private theorem box30493_2_gram66_run0_eq : (box30493_2_gram65_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram66_run0 := by decide +kernel

private theorem box30493_2_gram66_run : box30493_2_gram65_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram66_run0 :=
  box30493_2_gram66_run0_eq

private def box30493_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram66_run0 0 0 3 5 (-98503444083135) false).map Grid.toRows)
private def box30493_2_gram66_left : Option (Grid 12) := box30493_2_gram66_leftRows.map Grid.ofRows
private theorem box30493_2_gram66_left_eq : splitChild? row30493Orientation.signs box30493_2_gram66_run0 0 0 3 5 (-98503444083135) false = box30493_2_gram66_left := by decide +kernel

private def box30493_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram66_run0 0 0 3 5 (-98503444083135) true).map Grid.toRows)
private def box30493_2_gram66_right : Option (Grid 12) := box30493_2_gram66_rightRows.map Grid.ofRows
private theorem box30493_2_gram66_right_eq : splitChild? row30493Orientation.signs box30493_2_gram66_run0 0 0 3 5 (-98503444083135) true = box30493_2_gram66_right := by decide +kernel

private def box30493_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram66_left.bind (run row30493Orientation.signs 7 0x4031765031202153635295325032))).map Grid.toRows)
private def box30493_2_gram67_run0 : Option (Grid 12) := box30493_2_gram67_run0Rows.map Grid.ofRows
private theorem box30493_2_gram67_run0_eq : (box30493_2_gram66_left.bind (run row30493Orientation.signs 7 0x4031765031202153635295325032)) = box30493_2_gram67_run0 := by decide +kernel

private theorem box30493_2_gram67_run : box30493_2_gram66_left.bind (run row30493Orientation.signs 7 0x4031765031202153635295325032) = box30493_2_gram67_run0 :=
  box30493_2_gram67_run0_eq

private def box30493_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram67_run0 0 0 2 3 (92592735928902) false).map Grid.toRows)
private def box30493_2_gram67_left : Option (Grid 12) := box30493_2_gram67_leftRows.map Grid.ofRows
private theorem box30493_2_gram67_left_eq : splitChild? row30493Orientation.signs box30493_2_gram67_run0 0 0 2 3 (92592735928902) false = box30493_2_gram67_left := by decide +kernel

private def box30493_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram67_run0 0 0 2 3 (92592735928902) true).map Grid.toRows)
private def box30493_2_gram67_right : Option (Grid 12) := box30493_2_gram67_rightRows.map Grid.ofRows
private theorem box30493_2_gram67_right_eq : splitChild? row30493Orientation.signs box30493_2_gram67_run0 0 0 2 3 (92592735928902) true = box30493_2_gram67_right := by decide +kernel

private def box30493_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram67_left.bind (run row30493Orientation.signs 32 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041b48084ba81baa3b8b1a8a185b375a5b3b860b560b16081608650b450a3b85496b375b07560727632b860b56086506410b0758073875363526052753270325032))).map Grid.toRows)
private def box30493_2_gram68_run0 : Option (Grid 12) := box30493_2_gram68_run0Rows.map Grid.ofRows
private theorem box30493_2_gram68_run0_eq : (box30493_2_gram67_left.bind (run row30493Orientation.signs 32 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041b48084ba81baa3b8b1a8a185b375a5b3b860b560b16081608650b450a3b85496b375b07560727632b860b56086506410b0758073875363526052753270325032)) = box30493_2_gram68_run0 := by decide +kernel

private def box30493_2_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram68_run0.bind (run row30493Orientation.signs 12 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041))).map Grid.toRows)
private def box30493_2_gram68_run32 : Option (Grid 12) := box30493_2_gram68_run32Rows.map Grid.ofRows
private theorem box30493_2_gram68_run32_eq : (box30493_2_gram68_run0.bind (run row30493Orientation.signs 12 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041)) = box30493_2_gram68_run32 := by decide +kernel

private theorem box30493_2_gram68_run : box30493_2_gram67_left.bind (run row30493Orientation.signs 44 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041b48084ba81baa3b8b1a8a185b375a5b3b860b560b16081608650b450a3b85496b375b07560727632b860b56086506410b0758073875363526052753270325032) = box30493_2_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041b48084ba81baa3b8b1a8a185b375a5b3b860b560b16081608650b450a3b85496b375b07560727632b860b56086506410b0758073875363526052753270325032 box30493_2_gram68_run0_eq (box30493_2_gram68_run32_eq)

def box30493_2_gram68 : Tree 12 := .close 44 0x81b5b1a4b8a0b560b41081baa185b075b1a4a5b3a083a041b48084ba81baa3b8b1a8a185b375a5b3b860b560b16081608650b450a3b85496b375b07560727632b860b56086506410b0758073875363526052753270325032
private theorem box30493_2_gram68_checked : box30493_2_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram68_run (by decide +kernel)

private def box30493_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram67_right.bind (run row30493Orientation.signs 32 0xb0a8a085a5b3a083a3b1a581a041b160a3b8b1a8a185b075a5b3b860b5608160a3b8b375b0756072756276324031b860b56086503120b07580738753607275626352763270325032))).map Grid.toRows)
private def box30493_2_gram69_run0 : Option (Grid 12) := box30493_2_gram69_run0Rows.map Grid.ofRows
private theorem box30493_2_gram69_run0_eq : (box30493_2_gram67_right.bind (run row30493Orientation.signs 32 0xb0a8a085a5b3a083a3b1a581a041b160a3b8b1a8a185b075a5b3b860b5608160a3b8b375b0756072756276324031b860b56086503120b07580738753607275626352763270325032)) = box30493_2_gram69_run0 := by decide +kernel

private def box30493_2_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram69_run0.bind (run row30493Orientation.signs 4 0xb0a8a085a5b3a083))).map Grid.toRows)
private def box30493_2_gram69_run32 : Option (Grid 12) := box30493_2_gram69_run32Rows.map Grid.ofRows
private theorem box30493_2_gram69_run32_eq : (box30493_2_gram69_run0.bind (run row30493Orientation.signs 4 0xb0a8a085a5b3a083)) = box30493_2_gram69_run32 := by decide +kernel

private theorem box30493_2_gram69_run : box30493_2_gram67_right.bind (run row30493Orientation.signs 36 0xb0a8a085a5b3a083a3b1a581a041b160a3b8b1a8a185b075a5b3b860b5608160a3b8b375b0756072756276324031b860b56086503120b07580738753607275626352763270325032) = box30493_2_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb0a8a085a5b3a083a3b1a581a041b160a3b8b1a8a185b075a5b3b860b5608160a3b8b375b0756072756276324031b860b56086503120b07580738753607275626352763270325032 box30493_2_gram69_run0_eq (box30493_2_gram69_run32_eq)

def box30493_2_gram69 : Tree 12 := .close 36 0xb0a8a085a5b3a083a3b1a581a041b160a3b8b1a8a185b075a5b3b860b5608160a3b8b375b0756072756276324031b860b56086503120b07580738753607275626352763270325032
private theorem box30493_2_gram69_checked : box30493_2_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram69_run (by decide +kernel)

def box30493_2_gram67 : Tree 12 := .split 7 0x4031765031202153635295325032 2 3 (92592735928902) box30493_2_gram68 box30493_2_gram69
private theorem box30493_2_gram67_checked : box30493_2_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram67_run box30493_2_gram67_left_eq box30493_2_gram67_right_eq box30493_2_gram68_checked box30493_2_gram69_checked

private def box30493_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram66_right.bind (run row30493Orientation.signs 17 0xa1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032))).map Grid.toRows)
private def box30493_2_gram70_run0 : Option (Grid 12) := box30493_2_gram70_run0Rows.map Grid.ofRows
private theorem box30493_2_gram70_run0_eq : (box30493_2_gram66_right.bind (run row30493Orientation.signs 17 0xa1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032)) = box30493_2_gram70_run0 := by decide +kernel

private theorem box30493_2_gram70_run : box30493_2_gram66_right.bind (run row30493Orientation.signs 17 0xa1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032) = box30493_2_gram70_run0 :=
  box30493_2_gram70_run0_eq

private def box30493_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram70_run0 0 0 2 3 (92592735928902) false).map Grid.toRows)
private def box30493_2_gram70_left : Option (Grid 12) := box30493_2_gram70_leftRows.map Grid.ofRows
private theorem box30493_2_gram70_left_eq : splitChild? row30493Orientation.signs box30493_2_gram70_run0 0 0 2 3 (92592735928902) false = box30493_2_gram70_left := by decide +kernel

private def box30493_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram70_run0 0 0 2 3 (92592735928902) true).map Grid.toRows)
private def box30493_2_gram70_right : Option (Grid 12) := box30493_2_gram70_rightRows.map Grid.ofRows
private theorem box30493_2_gram70_right_eq : splitChild? row30493Orientation.signs box30493_2_gram70_run0 0 0 2 3 (92592735928902) true = box30493_2_gram70_right := by decide +kernel

private def box30493_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram70_left.bind (run row30493Orientation.signs 29 0xb8a0b860b0a8a063a061a6b0a3b8a185b075a5b3a083a0414031a680b860b5603120a3b8b375b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_2_gram71_run0 : Option (Grid 12) := box30493_2_gram71_run0Rows.map Grid.ofRows
private theorem box30493_2_gram71_run0_eq : (box30493_2_gram70_left.bind (run row30493Orientation.signs 29 0xb8a0b860b0a8a063a061a6b0a3b8a185b075a5b3a083a0414031a680b860b5603120a3b8b375b075807387538653215363526052753270325032)) = box30493_2_gram71_run0 := by decide +kernel

private theorem box30493_2_gram71_run : box30493_2_gram70_left.bind (run row30493Orientation.signs 29 0xb8a0b860b0a8a063a061a6b0a3b8a185b075a5b3a083a0414031a680b860b5603120a3b8b375b075807387538653215363526052753270325032) = box30493_2_gram71_run0 :=
  box30493_2_gram71_run0_eq

def box30493_2_gram71 : Tree 12 := .close 29 0xb8a0b860b0a8a063a061a6b0a3b8a185b075a5b3a083a0414031a680b860b5603120a3b8b375b075807387538653215363526052753270325032
private theorem box30493_2_gram71_checked : box30493_2_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram71_run (by decide +kernel)

private def box30493_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram70_right.bind (run row30493Orientation.signs 30 0xb8a0b860b0a8a086a6b3a063a061a041a6b0a680a3b8b075a1b3a083b853a0414031b860b560b1608650a3b8b375b075807363526052753270325032))).map Grid.toRows)
private def box30493_2_gram72_run0 : Option (Grid 12) := box30493_2_gram72_run0Rows.map Grid.ofRows
private theorem box30493_2_gram72_run0_eq : (box30493_2_gram70_right.bind (run row30493Orientation.signs 30 0xb8a0b860b0a8a086a6b3a063a061a041a6b0a680a3b8b075a1b3a083b853a0414031b860b560b1608650a3b8b375b075807363526052753270325032)) = box30493_2_gram72_run0 := by decide +kernel

private theorem box30493_2_gram72_run : box30493_2_gram70_right.bind (run row30493Orientation.signs 30 0xb8a0b860b0a8a086a6b3a063a061a041a6b0a680a3b8b075a1b3a083b853a0414031b860b560b1608650a3b8b375b075807363526052753270325032) = box30493_2_gram72_run0 :=
  box30493_2_gram72_run0_eq

def box30493_2_gram72 : Tree 12 := .close 30 0xb8a0b860b0a8a086a6b3a063a061a041a6b0a680a3b8b075a1b3a083b853a0414031b860b560b1608650a3b8b375b075807363526052753270325032
private theorem box30493_2_gram72_checked : box30493_2_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram72_run (by decide +kernel)

def box30493_2_gram70 : Tree 12 := .split 17 0xa1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032 2 3 (92592735928902) box30493_2_gram71 box30493_2_gram72
private theorem box30493_2_gram70_checked : box30493_2_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram70_run box30493_2_gram70_left_eq box30493_2_gram70_right_eq box30493_2_gram71_checked box30493_2_gram72_checked

def box30493_2_gram66 : Tree 12 := .split 1 0x7032 3 5 (-98503444083135) box30493_2_gram67 box30493_2_gram70
private theorem box30493_2_gram66_checked : box30493_2_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram66_run box30493_2_gram66_left_eq box30493_2_gram66_right_eq box30493_2_gram67_checked box30493_2_gram70_checked

private def box30493_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram65_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130))).map Grid.toRows)
private def box30493_2_gram73_run0 : Option (Grid 12) := box30493_2_gram73_run0Rows.map Grid.ofRows
private theorem box30493_2_gram73_run0_eq : (box30493_2_gram65_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130)) = box30493_2_gram73_run0 := by decide +kernel

private theorem box30493_2_gram73_run : box30493_2_gram65_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130) = box30493_2_gram73_run0 :=
  box30493_2_gram73_run0_eq

private def box30493_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram73_run0 0 0 3 5 (-98503444083135) false).map Grid.toRows)
private def box30493_2_gram73_left : Option (Grid 12) := box30493_2_gram73_leftRows.map Grid.ofRows
private theorem box30493_2_gram73_left_eq : splitChild? row30493Orientation.signs box30493_2_gram73_run0 0 0 3 5 (-98503444083135) false = box30493_2_gram73_left := by decide +kernel

private def box30493_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram73_run0 0 0 3 5 (-98503444083135) true).map Grid.toRows)
private def box30493_2_gram73_right : Option (Grid 12) := box30493_2_gram73_rightRows.map Grid.ofRows
private theorem box30493_2_gram73_right_eq : splitChild? row30493Orientation.signs box30493_2_gram73_run0 0 0 3 5 (-98503444083135) true = box30493_2_gram73_right := by decide +kernel

private def box30493_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram73_left.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a1847631b480b86084bab075607275624031b860b160816086507650b45031205496b075807387537153615321536352953250327531))).map Grid.toRows)
private def box30493_2_gram74_run0 : Option (Grid 12) := box30493_2_gram74_run0Rows.map Grid.ofRows
private theorem box30493_2_gram74_run0_eq : (box30493_2_gram73_left.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a1847631b480b86084bab075607275624031b860b160816086507650b45031205496b075807387537153615321536352953250327531)) = box30493_2_gram74_run0 := by decide +kernel

private def box30493_2_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram74_run0.bind (run row30493Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30493_2_gram74_run32 : Option (Grid 12) := box30493_2_gram74_run32Rows.map Grid.ofRows
private theorem box30493_2_gram74_run32_eq : (box30493_2_gram74_run0.bind (run row30493Orientation.signs 1 0xb073)) = box30493_2_gram74_run32 := by decide +kernel

private theorem box30493_2_gram74_run : box30493_2_gram73_left.bind (run row30493Orientation.signs 33 0xb073b371b361b06171b6b1a4a1847631b480b86084bab075607275624031b860b160816086507650b45031205496b075807387537153615321536352953250327531) = box30493_2_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb073b371b361b06171b6b1a4a1847631b480b86084bab075607275624031b860b160816086507650b45031205496b075807387537153615321536352953250327531 box30493_2_gram74_run0_eq (box30493_2_gram74_run32_eq)

def box30493_2_gram74 : Tree 12 := .close 33 0xb073b371b361b06171b6b1a4a1847631b480b86084bab075607275624031b860b160816086507650b45031205496b075807387537153615321536352953250327531
private theorem box30493_2_gram74_checked : box30493_2_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram74_run (by decide +kernel)

private def box30493_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram73_right.bind (run row30493Orientation.signs 9 0xb8539853b860b375b0757562763295716352))).map Grid.toRows)
private def box30493_2_gram75_run0 : Option (Grid 12) := box30493_2_gram75_run0Rows.map Grid.ofRows
private theorem box30493_2_gram75_run0_eq : (box30493_2_gram73_right.bind (run row30493Orientation.signs 9 0xb8539853b860b375b0757562763295716352)) = box30493_2_gram75_run0 := by decide +kernel

private theorem box30493_2_gram75_run : box30493_2_gram73_right.bind (run row30493Orientation.signs 9 0xb8539853b860b375b0757562763295716352) = box30493_2_gram75_run0 :=
  box30493_2_gram75_run0_eq

private def box30493_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram75_run0 0 0 2 3 (104414152237366) false).map Grid.toRows)
private def box30493_2_gram75_left : Option (Grid 12) := box30493_2_gram75_leftRows.map Grid.ofRows
private theorem box30493_2_gram75_left_eq : splitChild? row30493Orientation.signs box30493_2_gram75_run0 0 0 2 3 (104414152237366) false = box30493_2_gram75_left := by decide +kernel

private def box30493_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram75_run0 0 0 2 3 (104414152237366) true).map Grid.toRows)
private def box30493_2_gram75_right : Option (Grid 12) := box30493_2_gram75_rightRows.map Grid.ofRows
private theorem box30493_2_gram75_right_eq : splitChild? row30493Orientation.signs box30493_2_gram75_run0 0 0 2 3 (104414152237366) true = box30493_2_gram75_right := by decide +kernel

private def box30493_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram75_left.bind (run row30493Orientation.signs 32 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8b496a185b075a5b38073b9536072763250329571b860b56081608650872071206410a3b8b3759175b07597838073507387536072765263527632753270325032))).map Grid.toRows)
private def box30493_2_gram76_run0 : Option (Grid 12) := box30493_2_gram76_run0Rows.map Grid.ofRows
private theorem box30493_2_gram76_run0_eq : (box30493_2_gram75_left.bind (run row30493Orientation.signs 32 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8b496a185b075a5b38073b9536072763250329571b860b56081608650872071206410a3b8b3759175b07597838073507387536072765263527632753270325032)) = box30493_2_gram76_run0 := by decide +kernel

private def box30493_2_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram76_run0.bind (run row30493Orientation.signs 32 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8))).map Grid.toRows)
private def box30493_2_gram76_run32 : Option (Grid 12) := box30493_2_gram76_run32Rows.map Grid.ofRows
private theorem box30493_2_gram76_run32_eq : (box30493_2_gram76_run0.bind (run row30493Orientation.signs 32 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8)) = box30493_2_gram76_run32 := by decide +kernel

private def box30493_2_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram76_run32.bind (run row30493Orientation.signs 1 0xa065))).map Grid.toRows)
private def box30493_2_gram76_run64 : Option (Grid 12) := box30493_2_gram76_run64Rows.map Grid.ofRows
private theorem box30493_2_gram76_run64_eq : (box30493_2_gram76_run32.bind (run row30493Orientation.signs 1 0xa065)) = box30493_2_gram76_run64 := by decide +kernel

private theorem box30493_2_gram76_run : box30493_2_gram75_left.bind (run row30493Orientation.signs 65 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8b496a185b075a5b38073b9536072763250329571b860b56081608650872071206410a3b8b3759175b07597838073507387536072765263527632753270325032) = box30493_2_gram76_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8b496a185b075a5b38073b9536072763250329571b860b56081608650872071206410a3b8b3759175b07597838073507387536072765263527632753270325032 box30493_2_gram76_run0_eq (run_from_eq row30493Orientation.signs 32 1 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8 box30493_2_gram76_run32_eq (box30493_2_gram76_run64_eq))

def box30493_2_gram76 : Tree 12 := .close 65 0xa065a6b3a5b3a0b3a583637276b1a3b150b1b371b361b061a6b061b0a680b560b160a3b871b5b375b075b1a4a1b3a083a041b480b860b560b160865084baa3b8b1a8b496a185b075a5b38073b9536072763250329571b860b56081608650872071206410a3b8b3759175b07597838073507387536072765263527632753270325032
private theorem box30493_2_gram76_checked : box30493_2_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram76_run (by decide +kernel)

private def box30493_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram75_right.bind (run row30493Orientation.signs 32 0xb371b3616351b16061b771b5b1a4a184b480b860b56084bab496b975b075978387537562763295714031b860b560816086508720712031206410b07580738753215360727562635298327632953270325032403121303120))).map Grid.toRows)
private def box30493_2_gram77_run0 : Option (Grid 12) := box30493_2_gram77_run0Rows.map Grid.ofRows
private theorem box30493_2_gram77_run0_eq : (box30493_2_gram75_right.bind (run row30493Orientation.signs 32 0xb371b3616351b16061b771b5b1a4a184b480b860b56084bab496b975b075978387537562763295714031b860b560816086508720712031206410b07580738753215360727562635298327632953270325032403121303120)) = box30493_2_gram77_run0 := by decide +kernel

private def box30493_2_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram77_run0.bind (run row30493Orientation.signs 12 0xb371b3616351b16061b771b5b1a4a184b480b860b56084ba))).map Grid.toRows)
private def box30493_2_gram77_run32 : Option (Grid 12) := box30493_2_gram77_run32Rows.map Grid.ofRows
private theorem box30493_2_gram77_run32_eq : (box30493_2_gram77_run0.bind (run row30493Orientation.signs 12 0xb371b3616351b16061b771b5b1a4a184b480b860b56084ba)) = box30493_2_gram77_run32 := by decide +kernel

private theorem box30493_2_gram77_run : box30493_2_gram75_right.bind (run row30493Orientation.signs 44 0xb371b3616351b16061b771b5b1a4a184b480b860b56084bab496b975b075978387537562763295714031b860b560816086508720712031206410b07580738753215360727562635298327632953270325032403121303120) = box30493_2_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb371b3616351b16061b771b5b1a4a184b480b860b56084bab496b975b075978387537562763295714031b860b560816086508720712031206410b07580738753215360727562635298327632953270325032403121303120 box30493_2_gram77_run0_eq (box30493_2_gram77_run32_eq)

def box30493_2_gram77 : Tree 12 := .close 44 0xb371b3616351b16061b771b5b1a4a184b480b860b56084bab496b975b075978387537562763295714031b860b560816086508720712031206410b07580738753215360727562635298327632953270325032403121303120
private theorem box30493_2_gram77_checked : box30493_2_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram77_run (by decide +kernel)

def box30493_2_gram75 : Tree 12 := .split 9 0xb8539853b860b375b0757562763295716352 2 3 (104414152237366) box30493_2_gram76 box30493_2_gram77
private theorem box30493_2_gram75_checked : box30493_2_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram75_run box30493_2_gram75_left_eq box30493_2_gram75_right_eq box30493_2_gram76_checked box30493_2_gram77_checked

def box30493_2_gram73 : Tree 12 := .split 13 0x6410607240317650712031202153983276329532703250322130 3 5 (-98503444083135) box30493_2_gram74 box30493_2_gram75
private theorem box30493_2_gram73_checked : box30493_2_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram73_run box30493_2_gram73_left_eq box30493_2_gram73_right_eq box30493_2_gram74_checked box30493_2_gram75_checked

def box30493_2_gram65 : Tree 12 := .split 2 0x31202153 2 3 (98503444083134) box30493_2_gram66 box30493_2_gram73
private theorem box30493_2_gram65_checked : box30493_2_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram65_run box30493_2_gram65_left_eq box30493_2_gram65_right_eq box30493_2_gram66_checked box30493_2_gram73_checked

private theorem box30493_2_gram78_run : box30493_2_gram64_right.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram64_right :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram64_right

private def box30493_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram64_right 0 0 2 3 (98503444083134) false).map Grid.toRows)
private def box30493_2_gram78_left : Option (Grid 12) := box30493_2_gram78_leftRows.map Grid.ofRows
private theorem box30493_2_gram78_left_eq : splitChild? row30493Orientation.signs box30493_2_gram64_right 0 0 2 3 (98503444083134) false = box30493_2_gram78_left := by decide +kernel

private def box30493_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram64_right 0 0 2 3 (98503444083134) true).map Grid.toRows)
private def box30493_2_gram78_right : Option (Grid 12) := box30493_2_gram78_rightRows.map Grid.ofRows
private theorem box30493_2_gram78_right_eq : splitChild? row30493Orientation.signs box30493_2_gram64_right 0 0 2 3 (98503444083134) true = box30493_2_gram78_right := by decide +kernel

private def box30493_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram78_left.bind (run row30493Orientation.signs 5 0x4051b375753270325032))).map Grid.toRows)
private def box30493_2_gram79_run0 : Option (Grid 12) := box30493_2_gram79_run0Rows.map Grid.ofRows
private theorem box30493_2_gram79_run0_eq : (box30493_2_gram78_left.bind (run row30493Orientation.signs 5 0x4051b375753270325032)) = box30493_2_gram79_run0 := by decide +kernel

private theorem box30493_2_gram79_run : box30493_2_gram78_left.bind (run row30493Orientation.signs 5 0x4051b375753270325032) = box30493_2_gram79_run0 :=
  box30493_2_gram79_run0_eq

private def box30493_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram79_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box30493_2_gram79_left : Option (Grid 12) := box30493_2_gram79_leftRows.map Grid.ofRows
private theorem box30493_2_gram79_left_eq : splitChild? row30493Orientation.signs box30493_2_gram79_run0 0 0 3 5 (-74860611466207) false = box30493_2_gram79_left := by decide +kernel

private def box30493_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram79_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box30493_2_gram79_right : Option (Grid 12) := box30493_2_gram79_rightRows.map Grid.ofRows
private theorem box30493_2_gram79_right_eq : splitChild? row30493Orientation.signs box30493_2_gram79_run0 0 0 3 5 (-74860611466207) true = box30493_2_gram79_right := by decide +kernel

private def box30493_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram79_left.bind (run row30493Orientation.signs 32 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061a6b0a6807120a7b3a1b3a083b1532153a04140313120a3b8a185a5b3b853763281602150a3b8b375b0758073b853875386537653715321536352605275325032))).map Grid.toRows)
private def box30493_2_gram80_run0 : Option (Grid 12) := box30493_2_gram80_run0Rows.map Grid.ofRows
private theorem box30493_2_gram80_run0_eq : (box30493_2_gram79_left.bind (run row30493Orientation.signs 32 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061a6b0a6807120a7b3a1b3a083b1532153a04140313120a3b8a185a5b3b853763281602150a3b8b375b0758073b853875386537653715321536352605275325032)) = box30493_2_gram80_run0 := by decide +kernel

private def box30493_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram80_run0.bind (run row30493Orientation.signs 21 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061))).map Grid.toRows)
private def box30493_2_gram80_run32 : Option (Grid 12) := box30493_2_gram80_run32Rows.map Grid.ofRows
private theorem box30493_2_gram80_run32_eq : (box30493_2_gram80_run0.bind (run row30493Orientation.signs 21 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061)) = box30493_2_gram80_run32 := by decide +kernel

private theorem box30493_2_gram80_run : box30493_2_gram79_left.bind (run row30493Orientation.signs 53 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061a6b0a6807120a7b3a1b3a083b1532153a04140313120a3b8a185a5b3b853763281602150a3b8b375b0758073b853875386537653715321536352605275325032) = box30493_2_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061a6b0a6807120a7b3a1b3a083b1532153a04140313120a3b8a185a5b3b853763281602150a3b8b375b0758073b853875386537653715321536352605275325032 box30493_2_gram80_run0_eq (box30493_2_gram80_run32_eq)

def box30493_2_gram80 : Tree 12 := .close 53 0x518081ba81b5b175a1b3b1a3b8a0a3b8b1a8a185a5b3a061a6b0b8a0a3b8a076a761a061a6b0b8a0a061a6b0a6807120a7b3a1b3a083b1532153a04140313120a3b8a185a5b3b853763281602150a3b8b375b0758073b853875386537653715321536352605275325032
private theorem box30493_2_gram80_checked : box30493_2_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram80_run (by decide +kernel)

private def box30493_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram79_right.bind (run row30493Orientation.signs 32 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031816071608120a3b8a1856185a5b3b85398539753b25376324051816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032))).map Grid.toRows)
private def box30493_2_gram81_run0 : Option (Grid 12) := box30493_2_gram81_run0Rows.map Grid.ofRows
private theorem box30493_2_gram81_run0_eq : (box30493_2_gram79_right.bind (run row30493Orientation.signs 32 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031816071608120a3b8a1856185a5b3b85398539753b25376324051816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032)) = box30493_2_gram81_run0 := by decide +kernel

private def box30493_2_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram81_run0.bind (run row30493Orientation.signs 32 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031))).map Grid.toRows)
private def box30493_2_gram81_run32 : Option (Grid 12) := box30493_2_gram81_run32Rows.map Grid.ofRows
private theorem box30493_2_gram81_run32_eq : (box30493_2_gram81_run0.bind (run row30493Orientation.signs 32 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031)) = box30493_2_gram81_run32 := by decide +kernel

private def box30493_2_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram81_run32.bind (run row30493Orientation.signs 26 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0))).map Grid.toRows)
private def box30493_2_gram81_run64 : Option (Grid 12) := box30493_2_gram81_run64Rows.map Grid.ofRows
private theorem box30493_2_gram81_run64_eq : (box30493_2_gram81_run32.bind (run row30493Orientation.signs 26 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0)) = box30493_2_gram81_run64 := by decide +kernel

private theorem box30493_2_gram81_run : box30493_2_gram79_right.bind (run row30493Orientation.signs 90 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031816071608120a3b8a1856185a5b3b85398539753b25376324051816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032) = box30493_2_gram81_run64 :=
  run_from_eq row30493Orientation.signs 32 58 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031816071608120a3b8a1856185a5b3b85398539753b25376324051816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032 box30493_2_gram81_run0_eq (run_from_eq row30493Orientation.signs 32 26 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031 box30493_2_gram81_run32_eq (box30493_2_gram81_run64_eq))

def box30493_2_gram81 : Tree 12 := .close 90 0x3195917591a4a19495639753a98263919571a961a941a6b0a280a160a0b8b0a83196618591a4a2b3a982a382a061a941a6b086b0b8a0a280a160a3b8a0b8b0a8a2b7a07691a4a061a941a6b0b8a0a760a076618591a4a6b3a051a6b0a6808160a5b7a18561859175a7b3a5b3a083b072a0414031816071608120a3b8a1856185a5b3b85398539753b25376324051816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032
private theorem box30493_2_gram81_checked : box30493_2_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram81_run (by decide +kernel)

def box30493_2_gram79 : Tree 12 := .split 5 0x4051b375753270325032 3 5 (-74860611466207) box30493_2_gram80 box30493_2_gram81
private theorem box30493_2_gram79_checked : box30493_2_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram78_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram79_run box30493_2_gram79_left_eq box30493_2_gram79_right_eq box30493_2_gram80_checked box30493_2_gram81_checked

private def box30493_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram78_right.bind (run row30493Orientation.signs 8 0x40313120b37550732153953270322130))).map Grid.toRows)
private def box30493_2_gram82_run0 : Option (Grid 12) := box30493_2_gram82_run0Rows.map Grid.ofRows
private theorem box30493_2_gram82_run0_eq : (box30493_2_gram78_right.bind (run row30493Orientation.signs 8 0x40313120b37550732153953270322130)) = box30493_2_gram82_run0 := by decide +kernel

private theorem box30493_2_gram82_run : box30493_2_gram78_right.bind (run row30493Orientation.signs 8 0x40313120b37550732153953270322130) = box30493_2_gram82_run0 :=
  box30493_2_gram82_run0_eq

private def box30493_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram82_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box30493_2_gram82_left : Option (Grid 12) := box30493_2_gram82_leftRows.map Grid.ofRows
private theorem box30493_2_gram82_left_eq : splitChild? row30493Orientation.signs box30493_2_gram82_run0 0 0 3 5 (-74860611466207) false = box30493_2_gram82_left := by decide +kernel

private def box30493_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram82_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box30493_2_gram82_right : Option (Grid 12) := box30493_2_gram82_rightRows.map Grid.ofRows
private theorem box30493_2_gram82_right_eq : splitChild? row30493Orientation.signs box30493_2_gram82_run0 0 0 3 5 (-74860611466207) true = box30493_2_gram82_right := by decide +kernel

private def box30493_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram82_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496a1b3b15361532153641040313120615321533120a3b8a185a5b3b953b853215381603120a3b8b375b07580739563b85387538653215363526052953275325032))).map Grid.toRows)
private def box30493_2_gram83_run0 : Option (Grid 12) := box30493_2_gram83_run0Rows.map Grid.ofRows
private theorem box30493_2_gram83_run0_eq : (box30493_2_gram82_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496a1b3b15361532153641040313120615321533120a3b8a185a5b3b953b853215381603120a3b8b375b07580739563b85387538653215363526052953275325032)) = box30493_2_gram83_run0 := by decide +kernel

private def box30493_2_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram83_run0.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496))).map Grid.toRows)
private def box30493_2_gram83_run32 : Option (Grid 12) := box30493_2_gram83_run32Rows.map Grid.ofRows
private theorem box30493_2_gram83_run32_eq : (box30493_2_gram83_run0.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496)) = box30493_2_gram83_run32 := by decide +kernel

private def box30493_2_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram83_run32.bind (run row30493Orientation.signs 6 0x821081bab1a8a185a5b3a3b1))).map Grid.toRows)
private def box30493_2_gram83_run64 : Option (Grid 12) := box30493_2_gram83_run64Rows.map Grid.ofRows
private theorem box30493_2_gram83_run64_eq : (box30493_2_gram83_run32.bind (run row30493Orientation.signs 6 0x821081bab1a8a185a5b3a3b1)) = box30493_2_gram83_run64 := by decide +kernel

private theorem box30493_2_gram83_run : box30493_2_gram82_left.bind (run row30493Orientation.signs 70 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496a1b3b15361532153641040313120615321533120a3b8a185a5b3b953b853215381603120a3b8b375b07580739563b85387538653215363526052953275325032) = box30493_2_gram83_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496a1b3b15361532153641040313120615321533120a3b8a185a5b3b953b853215381603120a3b8b375b07580739563b85387538653215363526052953275325032 box30493_2_gram83_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496 box30493_2_gram83_run32_eq (box30493_2_gram83_run64_eq))

def box30493_2_gram83 : Tree 12 := .close 70 0x821081bab1a8a185a5b3a3b1a581b8a081baa185b1a4a5b3a083a3b8b496a041b8a06410a1b3a073b15381536153a3b1a04140313120b1a4a1b3a783b1532153a3b1b496b1a431206410b496a1b3b15361532153641040313120615321533120a3b8a185a5b3b953b853215381603120a3b8b375b07580739563b85387538653215363526052953275325032
private theorem box30493_2_gram83_checked : box30493_2_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram83_run (by decide +kernel)

private def box30493_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram82_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3b480816084baa3b8b496a185a5b3b953b853b1536052405181206410a3b8b375b075807350739563b853875386538253615321536352605275325032))).map Grid.toRows)
private def box30493_2_gram84_run0 : Option (Grid 12) := box30493_2_gram84_run0Rows.map Grid.ofRows
private theorem box30493_2_gram84_run0_eq : (box30493_2_gram82_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3b480816084baa3b8b496a185a5b3b953b853b1536052405181206410a3b8b375b075807350739563b853875386538253615321536352605275325032)) = box30493_2_gram84_run0 := by decide +kernel

private def box30493_2_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram84_run0.bind (run row30493Orientation.signs 3 0x821081baa185))).map Grid.toRows)
private def box30493_2_gram84_run32 : Option (Grid 12) := box30493_2_gram84_run32Rows.map Grid.ofRows
private theorem box30493_2_gram84_run32_eq : (box30493_2_gram84_run0.bind (run row30493Orientation.signs 3 0x821081baa185)) = box30493_2_gram84_run32 := by decide +kernel

private theorem box30493_2_gram84_run : box30493_2_gram82_right.bind (run row30493Orientation.signs 35 0x821081baa185b1a4a5b3b480816084baa3b8b496a185a5b3b953b853b1536052405181206410a3b8b375b075807350739563b853875386538253615321536352605275325032) = box30493_2_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x821081baa185b1a4a5b3b480816084baa3b8b496a185a5b3b953b853b1536052405181206410a3b8b375b075807350739563b853875386538253615321536352605275325032 box30493_2_gram84_run0_eq (box30493_2_gram84_run32_eq)

def box30493_2_gram84 : Tree 12 := .close 35 0x821081baa185b1a4a5b3b480816084baa3b8b496a185a5b3b953b853b1536052405181206410a3b8b375b075807350739563b853875386538253615321536352605275325032
private theorem box30493_2_gram84_checked : box30493_2_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram84_run (by decide +kernel)

def box30493_2_gram82 : Tree 12 := .split 8 0x40313120b37550732153953270322130 3 5 (-74860611466207) box30493_2_gram83 box30493_2_gram84
private theorem box30493_2_gram82_checked : box30493_2_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram78_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram82_run box30493_2_gram82_left_eq box30493_2_gram82_right_eq box30493_2_gram83_checked box30493_2_gram84_checked

def box30493_2_gram78 : Tree 12 := .split 0 0x0 2 3 (98503444083134) box30493_2_gram79 box30493_2_gram82
private theorem box30493_2_gram78_checked : box30493_2_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram78_run box30493_2_gram78_left_eq box30493_2_gram78_right_eq box30493_2_gram79_checked box30493_2_gram82_checked

def box30493_2_gram64 : Tree 12 := .split 6 0x3120215387929832b3613120 3 5 (-86682027774671) box30493_2_gram65 box30493_2_gram78
theorem box30493_2_gram64_checked : box30493_2_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram42_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram64_run box30493_2_gram64_left_eq box30493_2_gram64_right_eq box30493_2_gram65_checked box30493_2_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
