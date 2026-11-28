module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram46_right.bind (run row30493Orientation.signs 8 0xb36087203120b0752153b07270325032))).map Grid.toRows)
private def box30493_0_gram66_run0 : Option (Grid 12) := box30493_0_gram66_run0Rows.map Grid.ofRows
private theorem box30493_0_gram66_run0_eq : (box30493_0_gram46_right.bind (run row30493Orientation.signs 8 0xb36087203120b0752153b07270325032)) = box30493_0_gram66_run0 := by decide +kernel

private theorem box30493_0_gram66_run : box30493_0_gram46_right.bind (run row30493Orientation.signs 8 0xb36087203120b0752153b07270325032) = box30493_0_gram66_run0 :=
  box30493_0_gram66_run0_eq

private def box30493_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram66_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30493_0_gram66_left : Option (Grid 12) := box30493_0_gram66_leftRows.map Grid.ofRows
private theorem box30493_0_gram66_left_eq : splitChild? row30493Orientation.signs box30493_0_gram66_run0 0 0 3 5 (-85065168438236) false = box30493_0_gram66_left := by decide +kernel

private def box30493_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram66_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30493_0_gram66_right : Option (Grid 12) := box30493_0_gram66_rightRows.map Grid.ofRows
private theorem box30493_0_gram66_right_eq : splitChild? row30493Orientation.signs box30493_0_gram66_run0 0 0 3 5 (-85065168438236) true = box30493_0_gram66_right := by decide +kernel

private def box30493_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram66_left.bind (run row30493Orientation.signs 3 0x312021539532))).map Grid.toRows)
private def box30493_0_gram67_run0 : Option (Grid 12) := box30493_0_gram67_run0Rows.map Grid.ofRows
private theorem box30493_0_gram67_run0_eq : (box30493_0_gram66_left.bind (run row30493Orientation.signs 3 0x312021539532)) = box30493_0_gram67_run0 := by decide +kernel

private theorem box30493_0_gram67_run : box30493_0_gram66_left.bind (run row30493Orientation.signs 3 0x312021539532) = box30493_0_gram67_run0 :=
  box30493_0_gram67_run0_eq

private def box30493_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram67_run0 0 0 2 3 (96974383498957) false).map Grid.toRows)
private def box30493_0_gram67_left : Option (Grid 12) := box30493_0_gram67_leftRows.map Grid.ofRows
private theorem box30493_0_gram67_left_eq : splitChild? row30493Orientation.signs box30493_0_gram67_run0 0 0 2 3 (96974383498957) false = box30493_0_gram67_left := by decide +kernel

private def box30493_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram67_run0 0 0 2 3 (96974383498957) true).map Grid.toRows)
private def box30493_0_gram67_right : Option (Grid 12) := box30493_0_gram67_rightRows.map Grid.ofRows
private theorem box30493_0_gram67_right_eq : splitChild? row30493Orientation.signs box30493_0_gram67_run0 0 0 2 3 (96974383498957) true = box30493_0_gram67_right := by decide +kernel

private def box30493_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram67_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_0_gram68_run0 : Option (Grid 12) := box30493_0_gram68_run0Rows.map Grid.ofRows
private theorem box30493_0_gram68_run0_eq : (box30493_0_gram67_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_0_gram68_run0 := by decide +kernel

private theorem box30493_0_gram68_run : box30493_0_gram67_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_0_gram68_run0 :=
  box30493_0_gram68_run0_eq

private def box30493_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram68_run0 0 0 3 5 (-96974383498957) false).map Grid.toRows)
private def box30493_0_gram68_left : Option (Grid 12) := box30493_0_gram68_leftRows.map Grid.ofRows
private theorem box30493_0_gram68_left_eq : splitChild? row30493Orientation.signs box30493_0_gram68_run0 0 0 3 5 (-96974383498957) false = box30493_0_gram68_left := by decide +kernel

private def box30493_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram68_run0 0 0 3 5 (-96974383498957) true).map Grid.toRows)
private def box30493_0_gram68_right : Option (Grid 12) := box30493_0_gram68_rightRows.map Grid.ofRows
private theorem box30493_0_gram68_right_eq : splitChild? row30493Orientation.signs box30493_0_gram68_run0 0 0 3 5 (-96974383498957) true = box30493_0_gram68_right := by decide +kernel

private def box30493_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram68_left.bind (run row30493Orientation.signs 4 0xb8537650b3755032))).map Grid.toRows)
private def box30493_0_gram69_run0 : Option (Grid 12) := box30493_0_gram69_run0Rows.map Grid.ofRows
private theorem box30493_0_gram69_run0_eq : (box30493_0_gram68_left.bind (run row30493Orientation.signs 4 0xb8537650b3755032)) = box30493_0_gram69_run0 := by decide +kernel

private theorem box30493_0_gram69_run : box30493_0_gram68_left.bind (run row30493Orientation.signs 4 0xb8537650b3755032) = box30493_0_gram69_run0 :=
  box30493_0_gram69_run0_eq

private def box30493_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram69_run0 0 0 2 3 (91019775968596) false).map Grid.toRows)
private def box30493_0_gram69_left : Option (Grid 12) := box30493_0_gram69_leftRows.map Grid.ofRows
private theorem box30493_0_gram69_left_eq : splitChild? row30493Orientation.signs box30493_0_gram69_run0 0 0 2 3 (91019775968596) false = box30493_0_gram69_left := by decide +kernel

private def box30493_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram69_run0 0 0 2 3 (91019775968596) true).map Grid.toRows)
private def box30493_0_gram69_right : Option (Grid 12) := box30493_0_gram69_rightRows.map Grid.ofRows
private theorem box30493_0_gram69_right_eq : splitChild? row30493Orientation.signs box30493_0_gram69_run0 0 0 2 3 (91019775968596) true = box30493_0_gram69_right := by decide +kernel

private def box30493_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram69_left.bind (run row30493Orientation.signs 26 0x853181baa185a5b3b860b560b160a3b8b1a8a185b375b075a5b3b860b56081608650a3b8b375b075807387536052753270325032))).map Grid.toRows)
private def box30493_0_gram70_run0 : Option (Grid 12) := box30493_0_gram70_run0Rows.map Grid.ofRows
private theorem box30493_0_gram70_run0_eq : (box30493_0_gram69_left.bind (run row30493Orientation.signs 26 0x853181baa185a5b3b860b560b160a3b8b1a8a185b375b075a5b3b860b56081608650a3b8b375b075807387536052753270325032)) = box30493_0_gram70_run0 := by decide +kernel

private theorem box30493_0_gram70_run : box30493_0_gram69_left.bind (run row30493Orientation.signs 26 0x853181baa185a5b3b860b560b160a3b8b1a8a185b375b075a5b3b860b56081608650a3b8b375b075807387536052753270325032) = box30493_0_gram70_run0 :=
  box30493_0_gram70_run0_eq

def box30493_0_gram70 : Tree 12 := .close 26 0x853181baa185a5b3b860b560b160a3b8b1a8a185b375b075a5b3b860b56081608650a3b8b375b075807387536052753270325032
private theorem box30493_0_gram70_checked : box30493_0_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram70_run (by decide +kernel)

private def box30493_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram69_right.bind (run row30493Orientation.signs 32 0xb0a8a085a5b3a073a3b1a581a041b560b160a3b8b1a8a185b075a5b3b860b5608160a3b86072763250324031b86086503120b375b0758073507387532153607263527632753270325032))).map Grid.toRows)
private def box30493_0_gram71_run0 : Option (Grid 12) := box30493_0_gram71_run0Rows.map Grid.ofRows
private theorem box30493_0_gram71_run0_eq : (box30493_0_gram69_right.bind (run row30493Orientation.signs 32 0xb0a8a085a5b3a073a3b1a581a041b560b160a3b8b1a8a185b075a5b3b860b5608160a3b86072763250324031b86086503120b375b0758073507387532153607263527632753270325032)) = box30493_0_gram71_run0 := by decide +kernel

private def box30493_0_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram71_run0.bind (run row30493Orientation.signs 5 0xb0a8a085a5b3a073a3b1))).map Grid.toRows)
private def box30493_0_gram71_run32 : Option (Grid 12) := box30493_0_gram71_run32Rows.map Grid.ofRows
private theorem box30493_0_gram71_run32_eq : (box30493_0_gram71_run0.bind (run row30493Orientation.signs 5 0xb0a8a085a5b3a073a3b1)) = box30493_0_gram71_run32 := by decide +kernel

private theorem box30493_0_gram71_run : box30493_0_gram69_right.bind (run row30493Orientation.signs 37 0xb0a8a085a5b3a073a3b1a581a041b560b160a3b8b1a8a185b075a5b3b860b5608160a3b86072763250324031b86086503120b375b0758073507387532153607263527632753270325032) = box30493_0_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xb0a8a085a5b3a073a3b1a581a041b560b160a3b8b1a8a185b075a5b3b860b5608160a3b86072763250324031b86086503120b375b0758073507387532153607263527632753270325032 box30493_0_gram71_run0_eq (box30493_0_gram71_run32_eq)

def box30493_0_gram71 : Tree 12 := .close 37 0xb0a8a085a5b3a073a3b1a581a041b560b160a3b8b1a8a185b075a5b3b860b5608160a3b86072763250324031b86086503120b375b0758073507387532153607263527632753270325032
private theorem box30493_0_gram71_checked : box30493_0_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram71_run (by decide +kernel)

def box30493_0_gram69 : Tree 12 := .split 4 0xb8537650b3755032 2 3 (91019775968596) box30493_0_gram70 box30493_0_gram71
private theorem box30493_0_gram69_checked : box30493_0_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram69_run box30493_0_gram69_left_eq box30493_0_gram69_right_eq box30493_0_gram70_checked box30493_0_gram71_checked

private def box30493_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram68_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b48084bab496a061a6b06410a0414031a68071203120a185a5b3a08321533120a3b8b953b853215381603120b375b075807395638753865321536352605275325032))).map Grid.toRows)
private def box30493_0_gram72_run0 : Option (Grid 12) := box30493_0_gram72_run0Rows.map Grid.ofRows
private theorem box30493_0_gram72_run0_eq : (box30493_0_gram68_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b48084bab496a061a6b06410a0414031a68071203120a185a5b3a08321533120a3b8b953b853215381603120b375b075807395638753865321536352605275325032)) = box30493_0_gram72_run0 := by decide +kernel

private def box30493_0_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram72_run0.bind (run row30493Orientation.signs 11 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b480))).map Grid.toRows)
private def box30493_0_gram72_run32 : Option (Grid 12) := box30493_0_gram72_run32Rows.map Grid.ofRows
private theorem box30493_0_gram72_run32_eq : (box30493_0_gram72_run0.bind (run row30493Orientation.signs 11 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b480)) = box30493_0_gram72_run32 := by decide +kernel

private theorem box30493_0_gram72_run : box30493_0_gram68_right.bind (run row30493Orientation.signs 43 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b48084bab496a061a6b06410a0414031a68071203120a185a5b3a08321533120a3b8b953b853215381603120b375b075807395638753865321536352605275325032) = box30493_0_gram72_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b48084bab496a061a6b06410a0414031a68071203120a185a5b3a08321533120a3b8b953b853215381603120b375b075807395638753865321536352605275325032 box30493_0_gram72_run0_eq (box30493_0_gram72_run32_eq)

def box30493_0_gram72 : Tree 12 := .close 43 0x821081baa185a5b3b1a381baa3b8b175b1a4b8a0b48084bab496a061a6b06410a0414031a68071203120a185a5b3a08321533120a3b8b953b853215381603120b375b075807395638753865321536352605275325032
private theorem box30493_0_gram72_checked : box30493_0_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram72_run (by decide +kernel)

def box30493_0_gram68 : Tree 12 := .split 1 0x7032 3 5 (-96974383498957) box30493_0_gram69 box30493_0_gram72
private theorem box30493_0_gram68_checked : box30493_0_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram68_run box30493_0_gram68_left_eq box30493_0_gram68_right_eq box30493_0_gram69_checked box30493_0_gram72_checked

private def box30493_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram67_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130))).map Grid.toRows)
private def box30493_0_gram73_run0 : Option (Grid 12) := box30493_0_gram73_run0Rows.map Grid.ofRows
private theorem box30493_0_gram73_run0_eq : (box30493_0_gram67_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130)) = box30493_0_gram73_run0 := by decide +kernel

private theorem box30493_0_gram73_run : box30493_0_gram67_right.bind (run row30493Orientation.signs 13 0x6410607240317650712031202153983276329532703250322130) = box30493_0_gram73_run0 :=
  box30493_0_gram73_run0_eq

private def box30493_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram73_run0 0 0 3 5 (-96974383498957) false).map Grid.toRows)
private def box30493_0_gram73_left : Option (Grid 12) := box30493_0_gram73_leftRows.map Grid.ofRows
private theorem box30493_0_gram73_left_eq : splitChild? row30493Orientation.signs box30493_0_gram73_run0 0 0 3 5 (-96974383498957) false = box30493_0_gram73_left := by decide +kernel

private def box30493_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram73_run0 0 0 3 5 (-96974383498957) true).map Grid.toRows)
private def box30493_0_gram73_right : Option (Grid 12) := box30493_0_gram73_rightRows.map Grid.ofRows
private theorem box30493_0_gram73_right_eq : splitChild? row30493Orientation.signs box30493_0_gram73_run0 0 0 3 5 (-96974383498957) true = box30493_0_gram73_right := by decide +kernel

private def box30493_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram73_left.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a1b3b480b16084baa3b8b496b1a4a184b953b8608160b450641084bab375b07560727562763295714031b8608650b45031205496b0758073875371532153635295325032))).map Grid.toRows)
private def box30493_0_gram74_run0 : Option (Grid 12) := box30493_0_gram74_run0Rows.map Grid.ofRows
private theorem box30493_0_gram74_run0_eq : (box30493_0_gram73_left.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a1b3b480b16084baa3b8b496b1a4a184b953b8608160b450641084bab375b07560727562763295714031b8608650b45031205496b0758073875371532153635295325032)) = box30493_0_gram74_run0 := by decide +kernel

private def box30493_0_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram74_run0.bind (run row30493Orientation.signs 8 0xb073b371b361b06171b6b1a4a1b3b480))).map Grid.toRows)
private def box30493_0_gram74_run32 : Option (Grid 12) := box30493_0_gram74_run32Rows.map Grid.ofRows
private theorem box30493_0_gram74_run32_eq : (box30493_0_gram74_run0.bind (run row30493Orientation.signs 8 0xb073b371b361b06171b6b1a4a1b3b480)) = box30493_0_gram74_run32 := by decide +kernel

private theorem box30493_0_gram74_run : box30493_0_gram73_left.bind (run row30493Orientation.signs 40 0xb073b371b361b06171b6b1a4a1b3b480b16084baa3b8b496b1a4a184b953b8608160b450641084bab375b07560727562763295714031b8608650b45031205496b0758073875371532153635295325032) = box30493_0_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xb073b371b361b06171b6b1a4a1b3b480b16084baa3b8b496b1a4a184b953b8608160b450641084bab375b07560727562763295714031b8608650b45031205496b0758073875371532153635295325032 box30493_0_gram74_run0_eq (box30493_0_gram74_run32_eq)

def box30493_0_gram74 : Tree 12 := .close 40 0xb073b371b361b06171b6b1a4a1b3b480b16084baa3b8b496b1a4a184b953b8608160b450641084bab375b07560727562763295714031b8608650b45031205496b0758073875371532153635295325032
private theorem box30493_0_gram74_checked : box30493_0_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram74_run (by decide +kernel)

private def box30493_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram73_right.bind (run row30493Orientation.signs 7 0x6410b85360727650b37550737532))).map Grid.toRows)
private def box30493_0_gram75_run0 : Option (Grid 12) := box30493_0_gram75_run0Rows.map Grid.ofRows
private theorem box30493_0_gram75_run0_eq : (box30493_0_gram73_right.bind (run row30493Orientation.signs 7 0x6410b85360727650b37550737532)) = box30493_0_gram75_run0 := by decide +kernel

private theorem box30493_0_gram75_run : box30493_0_gram73_right.bind (run row30493Orientation.signs 7 0x6410b85360727650b37550737532) = box30493_0_gram75_run0 :=
  box30493_0_gram75_run0_eq

private def box30493_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram75_run0 0 0 2 3 (102928991029317) false).map Grid.toRows)
private def box30493_0_gram75_left : Option (Grid 12) := box30493_0_gram75_leftRows.map Grid.ofRows
private theorem box30493_0_gram75_left_eq : splitChild? row30493Orientation.signs box30493_0_gram75_run0 0 0 2 3 (102928991029317) false = box30493_0_gram75_left := by decide +kernel

private def box30493_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram75_run0 0 0 2 3 (102928991029317) true).map Grid.toRows)
private def box30493_0_gram75_right : Option (Grid 12) := box30493_0_gram75_rightRows.map Grid.ofRows
private theorem box30493_0_gram75_right_eq : splitChild? row30493Orientation.signs box30493_0_gram75_run0 0 0 2 3 (102928991029317) true = box30493_0_gram75_right := by decide +kernel

private def box30493_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram75_left.bind (run row30493Orientation.signs 32 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81baa185b1a4a184a5b3b85321537632b480b860b560b16081608650312084baa3b8b496b975b375b075978380739863956387538653215363526052753270325032))).map Grid.toRows)
private def box30493_0_gram76_run0 : Option (Grid 12) := box30493_0_gram76_run0Rows.map Grid.ofRows
private theorem box30493_0_gram76_run0_eq : (box30493_0_gram75_left.bind (run row30493Orientation.signs 32 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81baa185b1a4a184a5b3b85321537632b480b860b560b16081608650312084baa3b8b496b975b375b075978380739863956387538653215363526052753270325032)) = box30493_0_gram76_run0 := by decide +kernel

private def box30493_0_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram76_run0.bind (run row30493Orientation.signs 17 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81ba))).map Grid.toRows)
private def box30493_0_gram76_run32 : Option (Grid 12) := box30493_0_gram76_run32Rows.map Grid.ofRows
private theorem box30493_0_gram76_run32_eq : (box30493_0_gram76_run0.bind (run row30493Orientation.signs 17 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81ba)) = box30493_0_gram76_run32 := by decide +kernel

private theorem box30493_0_gram76_run : box30493_0_gram75_left.bind (run row30493Orientation.signs 49 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81baa185b1a4a184a5b3b85321537632b480b860b560b16081608650312084baa3b8b496b975b375b075978380739863956387538653215363526052753270325032) = box30493_0_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81baa185b1a4a184a5b3b85321537632b480b860b560b16081608650312084baa3b8b496b975b375b075978380739863956387538653215363526052753270325032 box30493_0_gram76_run0_eq (box30493_0_gram76_run32_eq)

def box30493_0_gram76 : Tree 12 := .close 49 0x8094908498639063865363729072607276b140b14081b06184517120b41084ba81baa185b1a4a184a5b3b85321537632b480b860b560b16081608650312084baa3b8b496b975b375b075978380739863956387538653215363526052753270325032
private theorem box30493_0_gram76_checked : box30493_0_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram76_run (by decide +kernel)

private def box30493_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram75_right.bind (run row30493Orientation.signs 32 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084bab1a8b496a185b075a5b38073b9536072756276329571b86081608650872071206410a3b8b375b075807387532153635260529532753270325032403121303120))).map Grid.toRows)
private def box30493_0_gram77_run0 : Option (Grid 12) := box30493_0_gram77_run0Rows.map Grid.ofRows
private theorem box30493_0_gram77_run0_eq : (box30493_0_gram75_right.bind (run row30493Orientation.signs 32 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084bab1a8b496a185b075a5b38073b9536072756276329571b86081608650872071206410a3b8b375b075807387532153635260529532753270325032403121303120)) = box30493_0_gram77_run0 := by decide +kernel

private def box30493_0_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram77_run0.bind (run row30493Orientation.signs 12 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084ba))).map Grid.toRows)
private def box30493_0_gram77_run32 : Option (Grid 12) := box30493_0_gram77_run32Rows.map Grid.ofRows
private theorem box30493_0_gram77_run32_eq : (box30493_0_gram77_run0.bind (run row30493Orientation.signs 12 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084ba)) = box30493_0_gram77_run32 := by decide +kernel

private theorem box30493_0_gram77_run : box30493_0_gram75_right.bind (run row30493Orientation.signs 44 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084bab1a8b496a185b075a5b38073b9536072756276329571b86081608650872071206410a3b8b375b075807387532153635260529532753270325032403121303120) = box30493_0_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084bab1a8b496a185b075a5b38073b9536072756276329571b86081608650872071206410a3b8b375b075807387532153635260529532753270325032403121303120 box30493_0_gram77_run0_eq (box30493_0_gram77_run32_eq)

def box30493_0_gram77 : Tree 12 := .close 44 0xb06161b771b5b075b1a4a1b3b480b860b560b160865084bab1a8b496a185b075a5b38073b9536072756276329571b86081608650872071206410a3b8b375b075807387532153635260529532753270325032403121303120
private theorem box30493_0_gram77_checked : box30493_0_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram77_run (by decide +kernel)

def box30493_0_gram75 : Tree 12 := .split 7 0x6410b85360727650b37550737532 2 3 (102928991029317) box30493_0_gram76 box30493_0_gram77
private theorem box30493_0_gram75_checked : box30493_0_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram75_run box30493_0_gram75_left_eq box30493_0_gram75_right_eq box30493_0_gram76_checked box30493_0_gram77_checked

def box30493_0_gram73 : Tree 12 := .split 13 0x6410607240317650712031202153983276329532703250322130 3 5 (-96974383498957) box30493_0_gram74 box30493_0_gram75
private theorem box30493_0_gram73_checked : box30493_0_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram73_run box30493_0_gram73_left_eq box30493_0_gram73_right_eq box30493_0_gram74_checked box30493_0_gram75_checked

def box30493_0_gram67 : Tree 12 := .split 3 0x312021539532 2 3 (96974383498957) box30493_0_gram68 box30493_0_gram73
private theorem box30493_0_gram67_checked : box30493_0_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram67_run box30493_0_gram67_left_eq box30493_0_gram67_right_eq box30493_0_gram68_checked box30493_0_gram73_checked

private def box30493_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram66_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
private def box30493_0_gram78_run0 : Option (Grid 12) := box30493_0_gram78_run0Rows.map Grid.ofRows
private theorem box30493_0_gram78_run0_eq : (box30493_0_gram66_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_0_gram78_run0 := by decide +kernel

private theorem box30493_0_gram78_run : box30493_0_gram66_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_0_gram78_run0 :=
  box30493_0_gram78_run0_eq

private def box30493_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram78_run0 0 0 2 3 (96974383498957) false).map Grid.toRows)
private def box30493_0_gram78_left : Option (Grid 12) := box30493_0_gram78_leftRows.map Grid.ofRows
private theorem box30493_0_gram78_left_eq : splitChild? row30493Orientation.signs box30493_0_gram78_run0 0 0 2 3 (96974383498957) false = box30493_0_gram78_left := by decide +kernel

private def box30493_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram78_run0 0 0 2 3 (96974383498957) true).map Grid.toRows)
private def box30493_0_gram78_right : Option (Grid 12) := box30493_0_gram78_rightRows.map Grid.ofRows
private theorem box30493_0_gram78_right_eq : splitChild? row30493Orientation.signs box30493_0_gram78_run0 0 0 2 3 (96974383498957) true = box30493_0_gram78_right := by decide +kernel

private def box30493_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram78_left.bind (run row30493Orientation.signs 7 0xa2b7a7b3b253b375983275327032))).map Grid.toRows)
private def box30493_0_gram79_run0 : Option (Grid 12) := box30493_0_gram79_run0Rows.map Grid.ofRows
private theorem box30493_0_gram79_run0_eq : (box30493_0_gram78_left.bind (run row30493Orientation.signs 7 0xa2b7a7b3b253b375983275327032)) = box30493_0_gram79_run0 := by decide +kernel

private theorem box30493_0_gram79_run : box30493_0_gram78_left.bind (run row30493Orientation.signs 7 0xa2b7a7b3b253b375983275327032) = box30493_0_gram79_run0 :=
  box30493_0_gram79_run0_eq

private def box30493_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram79_run0 0 0 3 5 (-73155953377515) false).map Grid.toRows)
private def box30493_0_gram79_left : Option (Grid 12) := box30493_0_gram79_leftRows.map Grid.ofRows
private theorem box30493_0_gram79_left_eq : splitChild? row30493Orientation.signs box30493_0_gram79_run0 0 0 3 5 (-73155953377515) false = box30493_0_gram79_left := by decide +kernel

private def box30493_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram79_run0 0 0 3 5 (-73155953377515) true).map Grid.toRows)
private def box30493_0_gram79_right : Option (Grid 12) := box30493_0_gram79_rightRows.map Grid.ofRows
private theorem box30493_0_gram79_right_eq : splitChild? row30493Orientation.signs box30493_0_gram79_run0 0 0 3 5 (-73155953377515) true = box30493_0_gram79_right := by decide +kernel

private def box30493_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram79_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b8a081bab1a8a185a5b3b072a051812081baa3b8a185a5b3b853b153816021503120a3b8b3758073b85387538653825321536352605275325032))).map Grid.toRows)
private def box30493_0_gram80_run0 : Option (Grid 12) := box30493_0_gram80_run0Rows.map Grid.ofRows
private theorem box30493_0_gram80_run0_eq : (box30493_0_gram79_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b8a081bab1a8a185a5b3b072a051812081baa3b8a185a5b3b853b153816021503120a3b8b3758073b85387538653825321536352605275325032)) = box30493_0_gram80_run0 := by decide +kernel

private theorem box30493_0_gram80_run : box30493_0_gram79_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b8a081bab1a8a185a5b3b072a051812081baa3b8a185a5b3b853b153816021503120a3b8b3758073b85387538653825321536352605275325032) = box30493_0_gram80_run0 :=
  box30493_0_gram80_run0_eq

def box30493_0_gram80 : Tree 12 := .close 32 0x81bab1a8a185b8a081bab1a8a185a5b3b072a051812081baa3b8a185a5b3b853b153816021503120a3b8b3758073b85387538653825321536352605275325032
private theorem box30493_0_gram80_checked : box30493_0_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram80_run (by decide +kernel)

private def box30493_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram79_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b1532153a05181603120a3b8a18561859175a5b3b85398539753b2538160716021608120a3b8b375b07580739563b853875386537653825321536352605275325032))).map Grid.toRows)
private def box30493_0_gram81_run0 : Option (Grid 12) := box30493_0_gram81_run0Rows.map Grid.ofRows
private theorem box30493_0_gram81_run0_eq : (box30493_0_gram79_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b1532153a05181603120a3b8a18561859175a5b3b85398539753b2538160716021608120a3b8b375b07580739563b853875386537653825321536352605275325032)) = box30493_0_gram81_run0 := by decide +kernel

private def box30493_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram81_run0.bind (run row30493Orientation.signs 15 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b153))).map Grid.toRows)
private def box30493_0_gram81_run32 : Option (Grid 12) := box30493_0_gram81_run32Rows.map Grid.ofRows
private theorem box30493_0_gram81_run32_eq : (box30493_0_gram81_run0.bind (run row30493Orientation.signs 15 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b153)) = box30493_0_gram81_run32 := by decide +kernel

private theorem box30493_0_gram81_run : box30493_0_gram79_right.bind (run row30493Orientation.signs 47 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b1532153a05181603120a3b8a18561859175a5b3b85398539753b2538160716021608120a3b8b375b07580739563b853875386537653825321536352605275325032) = box30493_0_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b1532153a05181603120a3b8a18561859175a5b3b85398539753b2538160716021608120a3b8b375b07580739563b853875386537653825321536352605275325032 box30493_0_gram81_run0_eq (box30493_0_gram81_run32_eq)

def box30493_0_gram81 : Tree 12 := .close 47 0x81bab1a8a185a194a982a581b8a081608120a1856185a5b3a2b3a083b1532153a05181603120a3b8a18561859175a5b3b85398539753b2538160716021608120a3b8b375b07580739563b853875386537653825321536352605275325032
private theorem box30493_0_gram81_checked : box30493_0_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram81_run (by decide +kernel)

def box30493_0_gram79 : Tree 12 := .split 7 0xa2b7a7b3b253b375983275327032 3 5 (-73155953377515) box30493_0_gram80 box30493_0_gram81
private theorem box30493_0_gram79_checked : box30493_0_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram78_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram79_run box30493_0_gram79_left_eq box30493_0_gram79_right_eq box30493_0_gram80_checked box30493_0_gram81_checked

private def box30493_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram78_right.bind (run row30493Orientation.signs 12 0x6410403171203120b3752153605298329532753270325032))).map Grid.toRows)
private def box30493_0_gram82_run0 : Option (Grid 12) := box30493_0_gram82_run0Rows.map Grid.ofRows
private theorem box30493_0_gram82_run0_eq : (box30493_0_gram78_right.bind (run row30493Orientation.signs 12 0x6410403171203120b3752153605298329532753270325032)) = box30493_0_gram82_run0 := by decide +kernel

private theorem box30493_0_gram82_run : box30493_0_gram78_right.bind (run row30493Orientation.signs 12 0x6410403171203120b3752153605298329532753270325032) = box30493_0_gram82_run0 :=
  box30493_0_gram82_run0_eq

private def box30493_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram82_run0 0 0 3 5 (-73155953377515) false).map Grid.toRows)
private def box30493_0_gram82_left : Option (Grid 12) := box30493_0_gram82_leftRows.map Grid.ofRows
private theorem box30493_0_gram82_left_eq : splitChild? row30493Orientation.signs box30493_0_gram82_run0 0 0 3 5 (-73155953377515) false = box30493_0_gram82_left := by decide +kernel

private def box30493_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram82_run0 0 0 3 5 (-73155953377515) true).map Grid.toRows)
private def box30493_0_gram82_right : Option (Grid 12) := box30493_0_gram82_rightRows.map Grid.ofRows
private theorem box30493_0_gram82_right_eq : splitChild? row30493Orientation.signs box30493_0_gram82_run0 0 0 3 5 (-73155953377515) true = box30493_0_gram82_right := by decide +kernel

private def box30493_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram82_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a581b8a0812081bab1a8a185a5b3a083b15381532153a04140313120a3b8a185a5b3b853815321538160a3b8b375b0758073b853875382537532))).map Grid.toRows)
private def box30493_0_gram83_run0 : Option (Grid 12) := box30493_0_gram83_run0Rows.map Grid.ofRows
private theorem box30493_0_gram83_run0_eq : (box30493_0_gram82_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a581b8a0812081bab1a8a185a5b3a083b15381532153a04140313120a3b8a185a5b3b853815321538160a3b8b375b0758073b853875382537532)) = box30493_0_gram83_run0 := by decide +kernel

private theorem box30493_0_gram83_run : box30493_0_gram82_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a581b8a0812081bab1a8a185a5b3a083b15381532153a04140313120a3b8a185a5b3b853815321538160a3b8b375b0758073b853875382537532) = box30493_0_gram83_run0 :=
  box30493_0_gram83_run0_eq

def box30493_0_gram83 : Tree 12 := .close 32 0x81bab1a8a185a581b8a0812081bab1a8a185a5b3a083b15381532153a04140313120a3b8a185a5b3b853815321538160a3b8b375b0758073b853875382537532
private theorem box30493_0_gram83_checked : box30493_0_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram83_run (by decide +kernel)

private def box30493_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram82_right.bind (run row30493Orientation.signs 32 0x41baa185a5b3a3b1a581b48084ba81baa3b8b496a185b194a5b3b953b853b1539153816081206410a3b8b496b975b3759175b0759783807398639563b8538753865382537153615321536352605275325032))).map Grid.toRows)
private def box30493_0_gram84_run0 : Option (Grid 12) := box30493_0_gram84_run0Rows.map Grid.ofRows
private theorem box30493_0_gram84_run0_eq : (box30493_0_gram82_right.bind (run row30493Orientation.signs 32 0x41baa185a5b3a3b1a581b48084ba81baa3b8b496a185b194a5b3b953b853b1539153816081206410a3b8b496b975b3759175b0759783807398639563b8538753865382537153615321536352605275325032)) = box30493_0_gram84_run0 := by decide +kernel

private def box30493_0_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram84_run0.bind (run row30493Orientation.signs 9 0x41baa185a5b3a3b1a581b48084ba81baa3b8))).map Grid.toRows)
private def box30493_0_gram84_run32 : Option (Grid 12) := box30493_0_gram84_run32Rows.map Grid.ofRows
private theorem box30493_0_gram84_run32_eq : (box30493_0_gram84_run0.bind (run row30493Orientation.signs 9 0x41baa185a5b3a3b1a581b48084ba81baa3b8)) = box30493_0_gram84_run32 := by decide +kernel

private theorem box30493_0_gram84_run : box30493_0_gram82_right.bind (run row30493Orientation.signs 41 0x41baa185a5b3a3b1a581b48084ba81baa3b8b496a185b194a5b3b953b853b1539153816081206410a3b8b496b975b3759175b0759783807398639563b8538753865382537153615321536352605275325032) = box30493_0_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x41baa185a5b3a3b1a581b48084ba81baa3b8b496a185b194a5b3b953b853b1539153816081206410a3b8b496b975b3759175b0759783807398639563b8538753865382537153615321536352605275325032 box30493_0_gram84_run0_eq (box30493_0_gram84_run32_eq)

def box30493_0_gram84 : Tree 12 := .close 41 0x41baa185a5b3a3b1a581b48084ba81baa3b8b496a185b194a5b3b953b853b1539153816081206410a3b8b496b975b3759175b0759783807398639563b8538753865382537153615321536352605275325032
private theorem box30493_0_gram84_checked : box30493_0_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram84_run (by decide +kernel)

def box30493_0_gram82 : Tree 12 := .split 12 0x6410403171203120b3752153605298329532753270325032 3 5 (-73155953377515) box30493_0_gram83 box30493_0_gram84
private theorem box30493_0_gram82_checked : box30493_0_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram82_run box30493_0_gram82_left_eq box30493_0_gram82_right_eq box30493_0_gram83_checked box30493_0_gram84_checked

def box30493_0_gram78 : Tree 12 := .split 1 0x5073 2 3 (96974383498957) box30493_0_gram79 box30493_0_gram82
private theorem box30493_0_gram78_checked : box30493_0_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram78_run box30493_0_gram78_left_eq box30493_0_gram78_right_eq box30493_0_gram79_checked box30493_0_gram82_checked

def box30493_0_gram66 : Tree 12 := .split 8 0xb36087203120b0752153b07270325032 3 5 (-85065168438236) box30493_0_gram67 box30493_0_gram78
theorem box30493_0_gram66_checked : box30493_0_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram66_run box30493_0_gram66_left_eq box30493_0_gram66_right_eq box30493_0_gram67_checked box30493_0_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
