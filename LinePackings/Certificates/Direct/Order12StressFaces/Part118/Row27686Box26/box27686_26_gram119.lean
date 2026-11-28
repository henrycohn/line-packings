module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram118_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_26_gram119_run0 : Option (Grid 12) := box27686_26_gram119_run0Rows.map Grid.ofRows
private theorem box27686_26_gram119_run0_eq : (box27686_26_gram118_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_26_gram119_run0 := by decide +kernel

private theorem box27686_26_gram119_run : box27686_26_gram118_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_26_gram119_run0 :=
  box27686_26_gram119_run0_eq

private def box27686_26_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram119_run0 0 0 1 7 (-163502023937162) false).map Grid.toRows)
private def box27686_26_gram119_left : Option (Grid 12) := box27686_26_gram119_leftRows.map Grid.ofRows
private theorem box27686_26_gram119_left_eq : splitChild? row27686Orientation.signs box27686_26_gram119_run0 0 0 1 7 (-163502023937162) false = box27686_26_gram119_left := by decide +kernel

private def box27686_26_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram119_run0 0 0 1 7 (-163502023937162) true).map Grid.toRows)
private def box27686_26_gram119_right : Option (Grid 12) := box27686_26_gram119_rightRows.map Grid.ofRows
private theorem box27686_26_gram119_right_eq : splitChild? row27686Orientation.signs box27686_26_gram119_run0 0 0 1 7 (-163502023937162) true = box27686_26_gram119_right := by decide +kernel

private def box27686_26_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram119_left.bind (run row27686Orientation.signs 5 0x32107031217071307031))).map Grid.toRows)
private def box27686_26_gram120_run0 : Option (Grid 12) := box27686_26_gram120_run0Rows.map Grid.ofRows
private theorem box27686_26_gram120_run0_eq : (box27686_26_gram119_left.bind (run row27686Orientation.signs 5 0x32107031217071307031)) = box27686_26_gram120_run0 := by decide +kernel

private theorem box27686_26_gram120_run : box27686_26_gram119_left.bind (run row27686Orientation.signs 5 0x32107031217071307031) = box27686_26_gram120_run0 :=
  box27686_26_gram120_run0_eq

private def box27686_26_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram120_run0 0 0 1 10 (163502023937161) false).map Grid.toRows)
private def box27686_26_gram120_left : Option (Grid 12) := box27686_26_gram120_leftRows.map Grid.ofRows
private theorem box27686_26_gram120_left_eq : splitChild? row27686Orientation.signs box27686_26_gram120_run0 0 0 1 10 (163502023937161) false = box27686_26_gram120_left := by decide +kernel

private def box27686_26_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram120_run0 0 0 1 10 (163502023937161) true).map Grid.toRows)
private def box27686_26_gram120_right : Option (Grid 12) := box27686_26_gram120_rightRows.map Grid.ofRows
private theorem box27686_26_gram120_right_eq : splitChild? row27686Orientation.signs box27686_26_gram120_run0 0 0 1 10 (163502023937161) true = box27686_26_gram120_right := by decide +kernel

private def box27686_26_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471))).map Grid.toRows)
private def box27686_26_gram121_run0 : Option (Grid 12) := box27686_26_gram121_run0Rows.map Grid.ofRows
private theorem box27686_26_gram121_run0_eq : (box27686_26_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471)) = box27686_26_gram121_run0 := by decide +kernel

private theorem box27686_26_gram121_run : box27686_26_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471) = box27686_26_gram121_run0 :=
  box27686_26_gram121_run0_eq

private def box27686_26_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram121_run0 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram121_left : Option (Grid 12) := box27686_26_gram121_leftRows.map Grid.ofRows
private theorem box27686_26_gram121_left_eq : splitChild? row27686Orientation.signs box27686_26_gram121_run0 0 0 3 7 (-50643487233730) false = box27686_26_gram121_left := by decide +kernel

private def box27686_26_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram121_run0 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram121_right : Option (Grid 12) := box27686_26_gram121_rightRows.map Grid.ofRows
private theorem box27686_26_gram121_right_eq : splitChild? row27686Orientation.signs box27686_26_gram121_run0 0 0 3 7 (-50643487233730) true = box27686_26_gram121_right := by decide +kernel

private def box27686_26_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130))).map Grid.toRows)
private def box27686_26_gram122_run0 : Option (Grid 12) := box27686_26_gram122_run0Rows.map Grid.ofRows
private theorem box27686_26_gram122_run0_eq : (box27686_26_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130)) = box27686_26_gram122_run0 := by decide +kernel

private theorem box27686_26_gram122_run : box27686_26_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130) = box27686_26_gram122_run0 :=
  box27686_26_gram122_run0_eq

def box27686_26_gram122 : Tree 12 := .close 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130
private theorem box27686_26_gram122_checked : box27686_26_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram122_run (by decide +kernel)

private def box27686_26_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram121_right.bind (run row27686Orientation.signs 15 0x974032109073703140314371974071302130703192307130327170317130))).map Grid.toRows)
private def box27686_26_gram123_run0 : Option (Grid 12) := box27686_26_gram123_run0Rows.map Grid.ofRows
private theorem box27686_26_gram123_run0_eq : (box27686_26_gram121_right.bind (run row27686Orientation.signs 15 0x974032109073703140314371974071302130703192307130327170317130)) = box27686_26_gram123_run0 := by decide +kernel

private theorem box27686_26_gram123_run : box27686_26_gram121_right.bind (run row27686Orientation.signs 15 0x974032109073703140314371974071302130703192307130327170317130) = box27686_26_gram123_run0 :=
  box27686_26_gram123_run0_eq

private def box27686_26_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram123_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram123_left : Option (Grid 12) := box27686_26_gram123_leftRows.map Grid.ofRows
private theorem box27686_26_gram123_left_eq : splitChild? row27686Orientation.signs box27686_26_gram123_run0 0 0 1 10 (140865401964689) false = box27686_26_gram123_left := by decide +kernel

private def box27686_26_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram123_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram123_right : Option (Grid 12) := box27686_26_gram123_rightRows.map Grid.ofRows
private theorem box27686_26_gram123_right_eq : splitChild? row27686Orientation.signs box27686_26_gram123_run0 0 0 1 10 (140865401964689) true = box27686_26_gram123_right := by decide +kernel

private def box27686_26_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_26_gram124_run0 : Option (Grid 12) := box27686_26_gram124_run0Rows.map Grid.ofRows
private theorem box27686_26_gram124_run0_eq : (box27686_26_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471)) = box27686_26_gram124_run0 := by decide +kernel

private theorem box27686_26_gram124_run : box27686_26_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471) = box27686_26_gram124_run0 :=
  box27686_26_gram124_run0_eq

private def box27686_26_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram124_run0 0 0 3 7 (-38851725637556) false).map Grid.toRows)
private def box27686_26_gram124_left : Option (Grid 12) := box27686_26_gram124_leftRows.map Grid.ofRows
private theorem box27686_26_gram124_left_eq : splitChild? row27686Orientation.signs box27686_26_gram124_run0 0 0 3 7 (-38851725637556) false = box27686_26_gram124_left := by decide +kernel

private def box27686_26_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram124_run0 0 0 3 7 (-38851725637556) true).map Grid.toRows)
private def box27686_26_gram124_right : Option (Grid 12) := box27686_26_gram124_rightRows.map Grid.ofRows
private theorem box27686_26_gram124_right_eq : splitChild? row27686Orientation.signs box27686_26_gram124_run0 0 0 3 7 (-38851725637556) true = box27686_26_gram124_right := by decide +kernel

private def box27686_26_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram124_left.bind (run row27686Orientation.signs 15 0xa097a094a983a08390738073a471a37170319740713073a8879370317130))).map Grid.toRows)
private def box27686_26_gram125_run0 : Option (Grid 12) := box27686_26_gram125_run0Rows.map Grid.ofRows
private theorem box27686_26_gram125_run0_eq : (box27686_26_gram124_left.bind (run row27686Orientation.signs 15 0xa097a094a983a08390738073a471a37170319740713073a8879370317130)) = box27686_26_gram125_run0 := by decide +kernel

private theorem box27686_26_gram125_run : box27686_26_gram124_left.bind (run row27686Orientation.signs 15 0xa097a094a983a08390738073a471a37170319740713073a8879370317130) = box27686_26_gram125_run0 :=
  box27686_26_gram125_run0_eq

def box27686_26_gram125 : Tree 12 := .close 15 0xa097a094a983a08390738073a471a37170319740713073a8879370317130
private theorem box27686_26_gram125_checked : box27686_26_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram125_run (by decide +kernel)

private def box27686_26_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130))).map Grid.toRows)
private def box27686_26_gram126_run0 : Option (Grid 12) := box27686_26_gram126_run0Rows.map Grid.ofRows
private theorem box27686_26_gram126_run0_eq : (box27686_26_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130)) = box27686_26_gram126_run0 := by decide +kernel

private theorem box27686_26_gram126_run : box27686_26_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130) = box27686_26_gram126_run0 :=
  box27686_26_gram126_run0_eq

def box27686_26_gram126 : Tree 12 := .close 4 0x73a88793a3717130
private theorem box27686_26_gram126_checked : box27686_26_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram126_run (by decide +kernel)

def box27686_26_gram124 : Tree 12 := .split 8 0x98708793987087a380a3a341a041a471 3 7 (-38851725637556) box27686_26_gram125 box27686_26_gram126
private theorem box27686_26_gram124_checked : box27686_26_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram124_run box27686_26_gram124_left_eq box27686_26_gram124_right_eq box27686_26_gram125_checked box27686_26_gram126_checked

private def box27686_26_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram123_right.bind (run row27686Orientation.signs 13 0xb398987080a380738793a041987087a380a3a471a341a0416021))).map Grid.toRows)
private def box27686_26_gram127_run0 : Option (Grid 12) := box27686_26_gram127_run0Rows.map Grid.ofRows
private theorem box27686_26_gram127_run0_eq : (box27686_26_gram123_right.bind (run row27686Orientation.signs 13 0xb398987080a380738793a041987087a380a3a471a341a0416021)) = box27686_26_gram127_run0 := by decide +kernel

private theorem box27686_26_gram127_run : box27686_26_gram123_right.bind (run row27686Orientation.signs 13 0xb398987080a380738793a041987087a380a3a471a341a0416021) = box27686_26_gram127_run0 :=
  box27686_26_gram127_run0_eq

private def box27686_26_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram127_run0 0 0 3 7 (-38851725637556) false).map Grid.toRows)
private def box27686_26_gram127_left : Option (Grid 12) := box27686_26_gram127_leftRows.map Grid.ofRows
private theorem box27686_26_gram127_left_eq : splitChild? row27686Orientation.signs box27686_26_gram127_run0 0 0 3 7 (-38851725637556) false = box27686_26_gram127_left := by decide +kernel

private def box27686_26_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram127_run0 0 0 3 7 (-38851725637556) true).map Grid.toRows)
private def box27686_26_gram127_right : Option (Grid 12) := box27686_26_gram127_rightRows.map Grid.ofRows
private theorem box27686_26_gram127_right_eq : splitChild? row27686Orientation.signs box27686_26_gram127_run0 0 0 3 7 (-38851725637556) true = box27686_26_gram127_right := by decide +kernel

private def box27686_26_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram127_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130))).map Grid.toRows)
private def box27686_26_gram128_run0 : Option (Grid 12) := box27686_26_gram128_run0Rows.map Grid.ofRows
private theorem box27686_26_gram128_run0_eq : (box27686_26_gram127_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130)) = box27686_26_gram128_run0 := by decide +kernel

private theorem box27686_26_gram128_run : box27686_26_gram127_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130) = box27686_26_gram128_run0 :=
  box27686_26_gram128_run0_eq

def box27686_26_gram128 : Tree 12 := .close 7 0x73a88793974073a8879370317130
private theorem box27686_26_gram128_checked : box27686_26_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram128_run (by decide +kernel)

private def box27686_26_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram127_right.bind (run row27686Orientation.signs 32 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273527381737653b792b192613275a1b281437182717031632160219740713021306320b398a387b18487a387938493b193987392739173a3713271753170317130))).map Grid.toRows)
private def box27686_26_gram129_run0 : Option (Grid 12) := box27686_26_gram129_run0Rows.map Grid.ofRows
private theorem box27686_26_gram129_run0_eq : (box27686_26_gram127_right.bind (run row27686Orientation.signs 32 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273527381737653b792b192613275a1b281437182717031632160219740713021306320b398a387b18487a387938493b193987392739173a3713271753170317130)) = box27686_26_gram129_run0 := by decide +kernel

private def box27686_26_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram129_run0.bind (run row27686Orientation.signs 32 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273))).map Grid.toRows)
private def box27686_26_gram129_run32 : Option (Grid 12) := box27686_26_gram129_run32Rows.map Grid.ofRows
private theorem box27686_26_gram129_run32_eq : (box27686_26_gram129_run0.bind (run row27686Orientation.signs 32 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273)) = box27686_26_gram129_run32 := by decide +kernel

private def box27686_26_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram129_run32.bind (run row27686Orientation.signs 2 0xb2959283))).map Grid.toRows)
private def box27686_26_gram129_run64 : Option (Grid 12) := box27686_26_gram129_run64Rows.map Grid.ofRows
private theorem box27686_26_gram129_run64_eq : (box27686_26_gram129_run32.bind (run row27686Orientation.signs 2 0xb2959283)) = box27686_26_gram129_run64 := by decide +kernel

private theorem box27686_26_gram129_run : box27686_26_gram127_right.bind (run row27686Orientation.signs 66 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273527381737653b792b192613275a1b281437182717031632160219740713021306320b398a387b18487a387938493b193987392739173a3713271753170317130) = box27686_26_gram129_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273527381737653b792b192613275a1b281437182717031632160219740713021306320b398a387b18487a387938493b193987392739173a3713271753170317130 box27686_26_gram129_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273 box27686_26_gram129_run32_eq (box27686_26_gram129_run64_eq))

def box27686_26_gram129 : Tree 12 := .close 66 0xb29592839573927382735273b56395b2b39275a1b28153718271327175315231b52163219740713021306320321073a8b39895b6b18487a38793849398739673b5739273527381737653b792b192613275a1b281437182717031632160219740713021306320b398a387b18487a387938493b193987392739173a3713271753170317130
private theorem box27686_26_gram129_checked : box27686_26_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram129_run (by decide +kernel)

def box27686_26_gram127 : Tree 12 := .split 13 0xb398987080a380738793a041987087a380a3a471a341a0416021 3 7 (-38851725637556) box27686_26_gram128 box27686_26_gram129
private theorem box27686_26_gram127_checked : box27686_26_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram127_run box27686_26_gram127_left_eq box27686_26_gram127_right_eq box27686_26_gram128_checked box27686_26_gram129_checked

def box27686_26_gram123 : Tree 12 := .split 15 0x974032109073703140314371974071302130703192307130327170317130 1 10 (140865401964689) box27686_26_gram124 box27686_26_gram127
private theorem box27686_26_gram123_checked : box27686_26_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram123_run box27686_26_gram123_left_eq box27686_26_gram123_right_eq box27686_26_gram124_checked box27686_26_gram127_checked

def box27686_26_gram121 : Tree 12 := .split 4 0x4351a04154a1a471 3 7 (-50643487233730) box27686_26_gram122 box27686_26_gram123
private theorem box27686_26_gram121_checked : box27686_26_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram121_run box27686_26_gram121_left_eq box27686_26_gram121_right_eq box27686_26_gram122_checked box27686_26_gram123_checked

private def box27686_26_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram120_right.bind (run row27686Orientation.signs 8 0x9740437575a3a98354a1a451a351a031))).map Grid.toRows)
private def box27686_26_gram130_run0 : Option (Grid 12) := box27686_26_gram130_run0Rows.map Grid.ofRows
private theorem box27686_26_gram130_run0_eq : (box27686_26_gram120_right.bind (run row27686Orientation.signs 8 0x9740437575a3a98354a1a451a351a031)) = box27686_26_gram130_run0 := by decide +kernel

private theorem box27686_26_gram130_run : box27686_26_gram120_right.bind (run row27686Orientation.signs 8 0x9740437575a3a98354a1a451a351a031) = box27686_26_gram130_run0 :=
  box27686_26_gram130_run0_eq

private def box27686_26_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram130_run0 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram130_left : Option (Grid 12) := box27686_26_gram130_leftRows.map Grid.ofRows
private theorem box27686_26_gram130_left_eq : splitChild? row27686Orientation.signs box27686_26_gram130_run0 0 0 3 7 (-50643487233730) false = box27686_26_gram130_left := by decide +kernel

private def box27686_26_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram130_run0 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram130_right : Option (Grid 12) := box27686_26_gram130_rightRows.map Grid.ofRows
private theorem box27686_26_gram130_right_eq : splitChild? row27686Orientation.signs box27686_26_gram130_run0 0 0 3 7 (-50643487233730) true = box27686_26_gram130_right := by decide +kernel

private def box27686_26_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram130_left.bind (run row27686Orientation.signs 28 0xa793a983974073a8a37487939873a4734371a4517341703140319870a4709740a130713087a380a3a0739073437173417031403143707130))).map Grid.toRows)
private def box27686_26_gram131_run0 : Option (Grid 12) := box27686_26_gram131_run0Rows.map Grid.ofRows
private theorem box27686_26_gram131_run0_eq : (box27686_26_gram130_left.bind (run row27686Orientation.signs 28 0xa793a983974073a8a37487939873a4734371a4517341703140319870a4709740a130713087a380a3a0739073437173417031403143707130)) = box27686_26_gram131_run0 := by decide +kernel

private theorem box27686_26_gram131_run : box27686_26_gram130_left.bind (run row27686Orientation.signs 28 0xa793a983974073a8a37487939873a4734371a4517341703140319870a4709740a130713087a380a3a0739073437173417031403143707130) = box27686_26_gram131_run0 :=
  box27686_26_gram131_run0_eq

def box27686_26_gram131 : Tree 12 := .close 28 0xa793a983974073a8a37487939873a4734371a4517341703140319870a4709740a130713087a380a3a0739073437173417031403143707130
private theorem box27686_26_gram131_checked : box27686_26_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram131_run (by decide +kernel)

private def box27686_26_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram130_right.bind (run row27686Orientation.signs 32 0x73a9a9b8ba80b0a9a9b8b097b093ba83b78390738073a041b721a4709740b3a9b1a8b3988793a9739873a17370314031a970987097407130213087a380a3a973a07390734371327170317130))).map Grid.toRows)
private def box27686_26_gram132_run0 : Option (Grid 12) := box27686_26_gram132_run0Rows.map Grid.ofRows
private theorem box27686_26_gram132_run0_eq : (box27686_26_gram130_right.bind (run row27686Orientation.signs 32 0x73a9a9b8ba80b0a9a9b8b097b093ba83b78390738073a041b721a4709740b3a9b1a8b3988793a9739873a17370314031a970987097407130213087a380a3a973a07390734371327170317130)) = box27686_26_gram132_run0 := by decide +kernel

private def box27686_26_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram132_run0.bind (run row27686Orientation.signs 6 0x73a9a9b8ba80b0a9a9b8b097))).map Grid.toRows)
private def box27686_26_gram132_run32 : Option (Grid 12) := box27686_26_gram132_run32Rows.map Grid.ofRows
private theorem box27686_26_gram132_run32_eq : (box27686_26_gram132_run0.bind (run row27686Orientation.signs 6 0x73a9a9b8ba80b0a9a9b8b097)) = box27686_26_gram132_run32 := by decide +kernel

private theorem box27686_26_gram132_run : box27686_26_gram130_right.bind (run row27686Orientation.signs 38 0x73a9a9b8ba80b0a9a9b8b097b093ba83b78390738073a041b721a4709740b3a9b1a8b3988793a9739873a17370314031a970987097407130213087a380a3a973a07390734371327170317130) = box27686_26_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a9a9b8ba80b0a9a9b8b097b093ba83b78390738073a041b721a4709740b3a9b1a8b3988793a9739873a17370314031a970987097407130213087a380a3a973a07390734371327170317130 box27686_26_gram132_run0_eq (box27686_26_gram132_run32_eq)

def box27686_26_gram132 : Tree 12 := .close 38 0x73a9a9b8ba80b0a9a9b8b097b093ba83b78390738073a041b721a4709740b3a9b1a8b3988793a9739873a17370314031a970987097407130213087a380a3a973a07390734371327170317130
private theorem box27686_26_gram132_checked : box27686_26_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram132_run (by decide +kernel)

def box27686_26_gram130 : Tree 12 := .split 8 0x9740437575a3a98354a1a451a351a031 3 7 (-50643487233730) box27686_26_gram131 box27686_26_gram132
private theorem box27686_26_gram130_checked : box27686_26_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram130_run box27686_26_gram130_left_eq box27686_26_gram130_right_eq box27686_26_gram131_checked box27686_26_gram132_checked

def box27686_26_gram120 : Tree 12 := .split 5 0x32107031217071307031 1 10 (163502023937161) box27686_26_gram121 box27686_26_gram130
private theorem box27686_26_gram120_checked : box27686_26_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram120_run box27686_26_gram120_left_eq box27686_26_gram120_right_eq box27686_26_gram121_checked box27686_26_gram130_checked

private theorem box27686_26_gram133_run : box27686_26_gram119_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram119_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram119_right

private def box27686_26_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram119_right 0 0 1 10 (163502023937161) false).map Grid.toRows)
private def box27686_26_gram133_left : Option (Grid 12) := box27686_26_gram133_leftRows.map Grid.ofRows
private theorem box27686_26_gram133_left_eq : splitChild? row27686Orientation.signs box27686_26_gram119_right 0 0 1 10 (163502023937161) false = box27686_26_gram133_left := by decide +kernel

private def box27686_26_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram119_right 0 0 1 10 (163502023937161) true).map Grid.toRows)
private def box27686_26_gram133_right : Option (Grid 12) := box27686_26_gram133_rightRows.map Grid.ofRows
private theorem box27686_26_gram133_right_eq : splitChild? row27686Orientation.signs box27686_26_gram119_right 0 0 1 10 (163502023937161) true = box27686_26_gram133_right := by decide +kernel

private def box27686_26_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram133_left.bind (run row27686Orientation.signs 4 0x957475a154a1a471))).map Grid.toRows)
private def box27686_26_gram134_run0 : Option (Grid 12) := box27686_26_gram134_run0Rows.map Grid.ofRows
private theorem box27686_26_gram134_run0_eq : (box27686_26_gram133_left.bind (run row27686Orientation.signs 4 0x957475a154a1a471)) = box27686_26_gram134_run0 := by decide +kernel

private theorem box27686_26_gram134_run : box27686_26_gram133_left.bind (run row27686Orientation.signs 4 0x957475a154a1a471) = box27686_26_gram134_run0 :=
  box27686_26_gram134_run0_eq

private def box27686_26_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram134_run0 0 0 3 7 (-49874276741687) false).map Grid.toRows)
private def box27686_26_gram134_left : Option (Grid 12) := box27686_26_gram134_leftRows.map Grid.ofRows
private theorem box27686_26_gram134_left_eq : splitChild? row27686Orientation.signs box27686_26_gram134_run0 0 0 3 7 (-49874276741687) false = box27686_26_gram134_left := by decide +kernel

private def box27686_26_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram134_run0 0 0 3 7 (-49874276741687) true).map Grid.toRows)
private def box27686_26_gram134_right : Option (Grid 12) := box27686_26_gram134_rightRows.map Grid.ofRows
private theorem box27686_26_gram134_right_eq : splitChild? row27686Orientation.signs box27686_26_gram134_run0 0 0 3 7 (-49874276741687) true = box27686_26_gram134_right := by decide +kernel

private def box27686_26_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram134_left.bind (run row27686Orientation.signs 6 0x417373417143437173414375))).map Grid.toRows)
private def box27686_26_gram135_run0 : Option (Grid 12) := box27686_26_gram135_run0Rows.map Grid.ofRows
private theorem box27686_26_gram135_run0_eq : (box27686_26_gram134_left.bind (run row27686Orientation.signs 6 0x417373417143437173414375)) = box27686_26_gram135_run0 := by decide +kernel

private theorem box27686_26_gram135_run : box27686_26_gram134_left.bind (run row27686Orientation.signs 6 0x417373417143437173414375) = box27686_26_gram135_run0 :=
  box27686_26_gram135_run0_eq

def box27686_26_gram135 : Tree 12 := .close 6 0x417373417143437173414375
private theorem box27686_26_gram135_checked : box27686_26_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram135_run (by decide +kernel)

private def box27686_26_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram134_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_26_gram136_run0 : Option (Grid 12) := box27686_26_gram136_run0Rows.map Grid.ofRows
private theorem box27686_26_gram136_run0_eq : (box27686_26_gram134_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_26_gram136_run0 := by decide +kernel

private theorem box27686_26_gram136_run : box27686_26_gram134_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_26_gram136_run0 :=
  box27686_26_gram136_run0_eq

private def box27686_26_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram136_run0 0 0 1 7 (-140865401964690) false).map Grid.toRows)
private def box27686_26_gram136_left : Option (Grid 12) := box27686_26_gram136_leftRows.map Grid.ofRows
private theorem box27686_26_gram136_left_eq : splitChild? row27686Orientation.signs box27686_26_gram136_run0 0 0 1 7 (-140865401964690) false = box27686_26_gram136_left := by decide +kernel

private def box27686_26_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram136_run0 0 0 1 7 (-140865401964690) true).map Grid.toRows)
private def box27686_26_gram136_right : Option (Grid 12) := box27686_26_gram136_rightRows.map Grid.ofRows
private theorem box27686_26_gram136_right_eq : splitChild? row27686Orientation.signs box27686_26_gram136_run0 0 0 1 7 (-140865401964690) true = box27686_26_gram136_right := by decide +kernel

private def box27686_26_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram136_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031))).map Grid.toRows)
private def box27686_26_gram137_run0 : Option (Grid 12) := box27686_26_gram137_run0Rows.map Grid.ofRows
private theorem box27686_26_gram137_run0_eq : (box27686_26_gram136_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031)) = box27686_26_gram137_run0 := by decide +kernel

private theorem box27686_26_gram137_run : box27686_26_gram136_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031) = box27686_26_gram137_run0 :=
  box27686_26_gram137_run0_eq

private def box27686_26_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram137_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram137_left : Option (Grid 12) := box27686_26_gram137_leftRows.map Grid.ofRows
private theorem box27686_26_gram137_left_eq : splitChild? row27686Orientation.signs box27686_26_gram137_run0 0 0 1 10 (140865401964689) false = box27686_26_gram137_left := by decide +kernel

private def box27686_26_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram137_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram137_right : Option (Grid 12) := box27686_26_gram137_rightRows.map Grid.ofRows
private theorem box27686_26_gram137_right_eq : splitChild? row27686Orientation.signs box27686_26_gram137_run0 0 0 1 10 (140865401964689) true = box27686_26_gram137_right := by decide +kernel

private def box27686_26_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram137_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_26_gram138_run0 : Option (Grid 12) := box27686_26_gram138_run0Rows.map Grid.ofRows
private theorem box27686_26_gram138_run0_eq : (box27686_26_gram137_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_26_gram138_run0 := by decide +kernel

private theorem box27686_26_gram138_run : box27686_26_gram137_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_26_gram138_run0 :=
  box27686_26_gram138_run0_eq

private def box27686_26_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram138_run0 0 0 3 7 (-38467120391534) false).map Grid.toRows)
private def box27686_26_gram138_left : Option (Grid 12) := box27686_26_gram138_leftRows.map Grid.ofRows
private theorem box27686_26_gram138_left_eq : splitChild? row27686Orientation.signs box27686_26_gram138_run0 0 0 3 7 (-38467120391534) false = box27686_26_gram138_left := by decide +kernel

private def box27686_26_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram138_run0 0 0 3 7 (-38467120391534) true).map Grid.toRows)
private def box27686_26_gram138_right : Option (Grid 12) := box27686_26_gram138_rightRows.map Grid.ofRows
private theorem box27686_26_gram138_right_eq : splitChild? row27686Orientation.signs box27686_26_gram138_run0 0 0 3 7 (-38467120391534) true = box27686_26_gram138_right := by decide +kernel

private def box27686_26_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram138_left.bind (run row27686Orientation.signs 9 0x98708091974087a380a391739073a3717031))).map Grid.toRows)
private def box27686_26_gram139_run0 : Option (Grid 12) := box27686_26_gram139_run0Rows.map Grid.ofRows
private theorem box27686_26_gram139_run0_eq : (box27686_26_gram138_left.bind (run row27686Orientation.signs 9 0x98708091974087a380a391739073a3717031)) = box27686_26_gram139_run0 := by decide +kernel

private theorem box27686_26_gram139_run : box27686_26_gram138_left.bind (run row27686Orientation.signs 9 0x98708091974087a380a391739073a3717031) = box27686_26_gram139_run0 :=
  box27686_26_gram139_run0_eq

private def box27686_26_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram139_run0 0 0 1 7 (-152183712950926) false).map Grid.toRows)
private def box27686_26_gram139_left : Option (Grid 12) := box27686_26_gram139_leftRows.map Grid.ofRows
private theorem box27686_26_gram139_left_eq : splitChild? row27686Orientation.signs box27686_26_gram139_run0 0 0 1 7 (-152183712950926) false = box27686_26_gram139_left := by decide +kernel

private def box27686_26_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram139_run0 0 0 1 7 (-152183712950926) true).map Grid.toRows)
private def box27686_26_gram139_right : Option (Grid 12) := box27686_26_gram139_rightRows.map Grid.ofRows
private theorem box27686_26_gram139_right_eq : splitChild? row27686Orientation.signs box27686_26_gram139_run0 0 0 1 7 (-152183712950926) true = box27686_26_gram139_right := by decide +kernel

private def box27686_26_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram139_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_26_gram140_run0 : Option (Grid 12) := box27686_26_gram140_run0Rows.map Grid.ofRows
private theorem box27686_26_gram140_run0_eq : (box27686_26_gram139_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_26_gram140_run0 := by decide +kernel

private theorem box27686_26_gram140_run : box27686_26_gram139_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_26_gram140_run0 :=
  box27686_26_gram140_run0_eq

def box27686_26_gram140 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_26_gram140_checked : box27686_26_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram140_run (by decide +kernel)

private def box27686_26_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram139_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_26_gram141_run0 : Option (Grid 12) := box27686_26_gram141_run0Rows.map Grid.ofRows
private theorem box27686_26_gram141_run0_eq : (box27686_26_gram139_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_26_gram141_run0 := by decide +kernel

private theorem box27686_26_gram141_run : box27686_26_gram139_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_26_gram141_run0 :=
  box27686_26_gram141_run0_eq

def box27686_26_gram141 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_26_gram141_checked : box27686_26_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram141_run (by decide +kernel)

def box27686_26_gram139 : Tree 12 := .split 9 0x98708091974087a380a391739073a3717031 1 7 (-152183712950926) box27686_26_gram140 box27686_26_gram141
private theorem box27686_26_gram139_checked : box27686_26_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram139_run box27686_26_gram139_left_eq box27686_26_gram139_right_eq box27686_26_gram140_checked box27686_26_gram141_checked

private theorem box27686_26_gram142_run : box27686_26_gram138_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram138_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram138_right

private def box27686_26_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram138_right 0 0 1 7 (-152183712950926) false).map Grid.toRows)
private def box27686_26_gram142_left : Option (Grid 12) := box27686_26_gram142_leftRows.map Grid.ofRows
private theorem box27686_26_gram142_left_eq : splitChild? row27686Orientation.signs box27686_26_gram138_right 0 0 1 7 (-152183712950926) false = box27686_26_gram142_left := by decide +kernel

private def box27686_26_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram138_right 0 0 1 7 (-152183712950926) true).map Grid.toRows)
private def box27686_26_gram142_right : Option (Grid 12) := box27686_26_gram142_rightRows.map Grid.ofRows
private theorem box27686_26_gram142_right_eq : splitChild? row27686Orientation.signs box27686_26_gram138_right 0 0 1 7 (-152183712950926) true = box27686_26_gram142_right := by decide +kernel

private def box27686_26_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram142_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_26_gram143_run0 : Option (Grid 12) := box27686_26_gram143_run0Rows.map Grid.ofRows
private theorem box27686_26_gram143_run0_eq : (box27686_26_gram142_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_26_gram143_run0 := by decide +kernel

private theorem box27686_26_gram143_run : box27686_26_gram142_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_26_gram143_run0 :=
  box27686_26_gram143_run0_eq

def box27686_26_gram143 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_26_gram143_checked : box27686_26_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram142_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram143_run (by decide +kernel)

private def box27686_26_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram142_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_26_gram144_run0 : Option (Grid 12) := box27686_26_gram144_run0Rows.map Grid.ofRows
private theorem box27686_26_gram144_run0_eq : (box27686_26_gram142_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_26_gram144_run0 := by decide +kernel

private theorem box27686_26_gram144_run : box27686_26_gram142_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_26_gram144_run0 :=
  box27686_26_gram144_run0_eq

def box27686_26_gram144 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_26_gram144_checked : box27686_26_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram144_run (by decide +kernel)

def box27686_26_gram142 : Tree 12 := .split 0 0x0 1 7 (-152183712950926) box27686_26_gram143 box27686_26_gram144
private theorem box27686_26_gram142_checked : box27686_26_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram142_run box27686_26_gram142_left_eq box27686_26_gram142_right_eq box27686_26_gram143_checked box27686_26_gram144_checked

def box27686_26_gram138 : Tree 12 := .split 2 0xa041a471 3 7 (-38467120391534) box27686_26_gram139 box27686_26_gram142
private theorem box27686_26_gram138_checked : box27686_26_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram138_run box27686_26_gram138_left_eq box27686_26_gram138_right_eq box27686_26_gram139_checked box27686_26_gram142_checked

private def box27686_26_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram137_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471))).map Grid.toRows)
private def box27686_26_gram145_run0 : Option (Grid 12) := box27686_26_gram145_run0Rows.map Grid.ofRows
private theorem box27686_26_gram145_run0_eq : (box27686_26_gram137_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471)) = box27686_26_gram145_run0 := by decide +kernel

private theorem box27686_26_gram145_run : box27686_26_gram137_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471) = box27686_26_gram145_run0 :=
  box27686_26_gram145_run0_eq

private def box27686_26_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram145_run0 0 0 3 7 (-38467120391534) false).map Grid.toRows)
private def box27686_26_gram145_left : Option (Grid 12) := box27686_26_gram145_leftRows.map Grid.ofRows
private theorem box27686_26_gram145_left_eq : splitChild? row27686Orientation.signs box27686_26_gram145_run0 0 0 3 7 (-38467120391534) false = box27686_26_gram145_left := by decide +kernel

private def box27686_26_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram145_run0 0 0 3 7 (-38467120391534) true).map Grid.toRows)
private def box27686_26_gram145_right : Option (Grid 12) := box27686_26_gram145_rightRows.map Grid.ofRows
private theorem box27686_26_gram145_right_eq : splitChild? row27686Orientation.signs box27686_26_gram145_run0 0 0 3 7 (-38467120391534) true = box27686_26_gram145_right := by decide +kernel

private def box27686_26_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram145_left.bind (run row27686Orientation.signs 8 0x9870974087a375a390738073a3717031))).map Grid.toRows)
private def box27686_26_gram146_run0 : Option (Grid 12) := box27686_26_gram146_run0Rows.map Grid.ofRows
private theorem box27686_26_gram146_run0_eq : (box27686_26_gram145_left.bind (run row27686Orientation.signs 8 0x9870974087a375a390738073a3717031)) = box27686_26_gram146_run0 := by decide +kernel

private theorem box27686_26_gram146_run : box27686_26_gram145_left.bind (run row27686Orientation.signs 8 0x9870974087a375a390738073a3717031) = box27686_26_gram146_run0 :=
  box27686_26_gram146_run0_eq

private def box27686_26_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram146_run0 0 0 1 7 (-152183712950926) false).map Grid.toRows)
private def box27686_26_gram146_left : Option (Grid 12) := box27686_26_gram146_leftRows.map Grid.ofRows
private theorem box27686_26_gram146_left_eq : splitChild? row27686Orientation.signs box27686_26_gram146_run0 0 0 1 7 (-152183712950926) false = box27686_26_gram146_left := by decide +kernel

private def box27686_26_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram146_run0 0 0 1 7 (-152183712950926) true).map Grid.toRows)
private def box27686_26_gram146_right : Option (Grid 12) := box27686_26_gram146_rightRows.map Grid.ofRows
private theorem box27686_26_gram146_right_eq : splitChild? row27686Orientation.signs box27686_26_gram146_run0 0 0 1 7 (-152183712950926) true = box27686_26_gram146_right := by decide +kernel

private def box27686_26_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram146_left.bind (run row27686Orientation.signs 16 0xa9b8a973ba81b198a3878793b193987391738173974087a38793a37173417031))).map Grid.toRows)
private def box27686_26_gram147_run0 : Option (Grid 12) := box27686_26_gram147_run0Rows.map Grid.ofRows
private theorem box27686_26_gram147_run0_eq : (box27686_26_gram146_left.bind (run row27686Orientation.signs 16 0xa9b8a973ba81b198a3878793b193987391738173974087a38793a37173417031)) = box27686_26_gram147_run0 := by decide +kernel

private theorem box27686_26_gram147_run : box27686_26_gram146_left.bind (run row27686Orientation.signs 16 0xa9b8a973ba81b198a3878793b193987391738173974087a38793a37173417031) = box27686_26_gram147_run0 :=
  box27686_26_gram147_run0_eq

def box27686_26_gram147 : Tree 12 := .close 16 0xa9b8a973ba81b198a3878793b193987391738173974087a38793a37173417031
private theorem box27686_26_gram147_checked : box27686_26_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram146_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram147_run (by decide +kernel)

private def box27686_26_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram146_right.bind (run row27686Orientation.signs 32 0xb781b751875185b975b995b8b7a8b598b19885a4b584b18487a387938493ba83b7839783b483b1839873b57395738573a47381735471b3a9b7a8b398a38787a387938493a983a97398739173974375a1a37143717341))).map Grid.toRows)
private def box27686_26_gram148_run0 : Option (Grid 12) := box27686_26_gram148_run0Rows.map Grid.ofRows
private theorem box27686_26_gram148_run0_eq : (box27686_26_gram146_right.bind (run row27686Orientation.signs 32 0xb781b751875185b975b995b8b7a8b598b19885a4b584b18487a387938493ba83b7839783b483b1839873b57395738573a47381735471b3a9b7a8b398a38787a387938493a983a97398739173974375a1a37143717341)) = box27686_26_gram148_run0 := by decide +kernel

private def box27686_26_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram148_run0.bind (run row27686Orientation.signs 11 0xb781b751875185b975b995b8b7a8b598b19885a4b584))).map Grid.toRows)
private def box27686_26_gram148_run32 : Option (Grid 12) := box27686_26_gram148_run32Rows.map Grid.ofRows
private theorem box27686_26_gram148_run32_eq : (box27686_26_gram148_run0.bind (run row27686Orientation.signs 11 0xb781b751875185b975b995b8b7a8b598b19885a4b584)) = box27686_26_gram148_run32 := by decide +kernel

private theorem box27686_26_gram148_run : box27686_26_gram146_right.bind (run row27686Orientation.signs 43 0xb781b751875185b975b995b8b7a8b598b19885a4b584b18487a387938493ba83b7839783b483b1839873b57395738573a47381735471b3a9b7a8b398a38787a387938493a983a97398739173974375a1a37143717341) = box27686_26_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb781b751875185b975b995b8b7a8b598b19885a4b584b18487a387938493ba83b7839783b483b1839873b57395738573a47381735471b3a9b7a8b398a38787a387938493a983a97398739173974375a1a37143717341 box27686_26_gram148_run0_eq (box27686_26_gram148_run32_eq)

def box27686_26_gram148 : Tree 12 := .close 43 0xb781b751875185b975b995b8b7a8b598b19885a4b584b18487a387938493ba83b7839783b483b1839873b57395738573a47381735471b3a9b7a8b398a38787a387938493a983a97398739173974375a1a37143717341
private theorem box27686_26_gram148_checked : box27686_26_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram146_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram148_run (by decide +kernel)

def box27686_26_gram146 : Tree 12 := .split 8 0x9870974087a375a390738073a3717031 1 7 (-152183712950926) box27686_26_gram147 box27686_26_gram148
private theorem box27686_26_gram146_checked : box27686_26_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram146_run box27686_26_gram146_left_eq box27686_26_gram146_right_eq box27686_26_gram147_checked box27686_26_gram148_checked

private def box27686_26_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram145_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031))).map Grid.toRows)
private def box27686_26_gram149_run0 : Option (Grid 12) := box27686_26_gram149_run0Rows.map Grid.ofRows
private theorem box27686_26_gram149_run0_eq : (box27686_26_gram145_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031)) = box27686_26_gram149_run0 := by decide +kernel

private theorem box27686_26_gram149_run : box27686_26_gram145_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031) = box27686_26_gram149_run0 :=
  box27686_26_gram149_run0_eq

private def box27686_26_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram149_run0 0 0 1 7 (-152183712950926) false).map Grid.toRows)
private def box27686_26_gram149_left : Option (Grid 12) := box27686_26_gram149_leftRows.map Grid.ofRows
private theorem box27686_26_gram149_left_eq : splitChild? row27686Orientation.signs box27686_26_gram149_run0 0 0 1 7 (-152183712950926) false = box27686_26_gram149_left := by decide +kernel

private def box27686_26_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram149_run0 0 0 1 7 (-152183712950926) true).map Grid.toRows)
private def box27686_26_gram149_right : Option (Grid 12) := box27686_26_gram149_rightRows.map Grid.ofRows
private theorem box27686_26_gram149_right_eq : splitChild? row27686Orientation.signs box27686_26_gram149_run0 0 0 1 7 (-152183712950926) true = box27686_26_gram149_right := by decide +kernel

private def box27686_26_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram149_left.bind (run row27686Orientation.signs 16 0x40a9a9b898739073ba81a9409740b198b19398739173a04187a3a471a3717031))).map Grid.toRows)
private def box27686_26_gram150_run0 : Option (Grid 12) := box27686_26_gram150_run0Rows.map Grid.ofRows
private theorem box27686_26_gram150_run0_eq : (box27686_26_gram149_left.bind (run row27686Orientation.signs 16 0x40a9a9b898739073ba81a9409740b198b19398739173a04187a3a471a3717031)) = box27686_26_gram150_run0 := by decide +kernel

private theorem box27686_26_gram150_run : box27686_26_gram149_left.bind (run row27686Orientation.signs 16 0x40a9a9b898739073ba81a9409740b198b19398739173a04187a3a471a3717031) = box27686_26_gram150_run0 :=
  box27686_26_gram150_run0_eq

def box27686_26_gram150 : Tree 12 := .close 16 0x40a9a9b898739073ba81a9409740b198b19398739173a04187a3a471a3717031
private theorem box27686_26_gram150_checked : box27686_26_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram150_run (by decide +kernel)

private def box27686_26_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram149_right.bind (run row27686Orientation.signs 23 0x40a9a9b8a09797a3a97398739073ba819740a9b8b1989873ba8140319740b19887a3b1939173a471a37143717031))).map Grid.toRows)
private def box27686_26_gram151_run0 : Option (Grid 12) := box27686_26_gram151_run0Rows.map Grid.ofRows
private theorem box27686_26_gram151_run0_eq : (box27686_26_gram149_right.bind (run row27686Orientation.signs 23 0x40a9a9b8a09797a3a97398739073ba819740a9b8b1989873ba8140319740b19887a3b1939173a471a37143717031)) = box27686_26_gram151_run0 := by decide +kernel

private theorem box27686_26_gram151_run : box27686_26_gram149_right.bind (run row27686Orientation.signs 23 0x40a9a9b8a09797a3a97398739073ba819740a9b8b1989873ba8140319740b19887a3b1939173a471a37143717031) = box27686_26_gram151_run0 :=
  box27686_26_gram151_run0_eq

def box27686_26_gram151 : Tree 12 := .close 23 0x40a9a9b8a09797a3a97398739073ba819740a9b8b1989873ba8140319740b19887a3b1939173a471a37143717031
private theorem box27686_26_gram151_checked : box27686_26_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram151_run (by decide +kernel)

def box27686_26_gram149 : Tree 12 := .split 11 0xb398987398708073879390739870974087a390737031 1 7 (-152183712950926) box27686_26_gram150 box27686_26_gram151
private theorem box27686_26_gram149_checked : box27686_26_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram145_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram149_run box27686_26_gram149_left_eq box27686_26_gram149_right_eq box27686_26_gram150_checked box27686_26_gram151_checked

def box27686_26_gram145 : Tree 12 := .split 7 0xa94080a3a051a341a0415041a471 3 7 (-38467120391534) box27686_26_gram146 box27686_26_gram149
private theorem box27686_26_gram145_checked : box27686_26_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram145_run box27686_26_gram145_left_eq box27686_26_gram145_right_eq box27686_26_gram146_checked box27686_26_gram149_checked

def box27686_26_gram137 : Tree 12 := .split 7 0x40319740a974a471437197417031 1 10 (140865401964689) box27686_26_gram138 box27686_26_gram145
private theorem box27686_26_gram137_checked : box27686_26_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram137_run box27686_26_gram137_left_eq box27686_26_gram137_right_eq box27686_26_gram138_checked box27686_26_gram145_checked

private def box27686_26_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram136_right.bind (run row27686Orientation.signs 5 0xa9419741403191434371))).map Grid.toRows)
private def box27686_26_gram152_run0 : Option (Grid 12) := box27686_26_gram152_run0Rows.map Grid.ofRows
private theorem box27686_26_gram152_run0_eq : (box27686_26_gram136_right.bind (run row27686Orientation.signs 5 0xa9419741403191434371)) = box27686_26_gram152_run0 := by decide +kernel

private theorem box27686_26_gram152_run : box27686_26_gram136_right.bind (run row27686Orientation.signs 5 0xa9419741403191434371) = box27686_26_gram152_run0 :=
  box27686_26_gram152_run0_eq

private def box27686_26_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram152_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram152_left : Option (Grid 12) := box27686_26_gram152_leftRows.map Grid.ofRows
private theorem box27686_26_gram152_left_eq : splitChild? row27686Orientation.signs box27686_26_gram152_run0 0 0 1 10 (140865401964689) false = box27686_26_gram152_left := by decide +kernel

private def box27686_26_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram152_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram152_right : Option (Grid 12) := box27686_26_gram152_rightRows.map Grid.ofRows
private theorem box27686_26_gram152_right_eq : splitChild? row27686Orientation.signs box27686_26_gram152_run0 0 0 1 10 (140865401964689) true = box27686_26_gram152_right := by decide +kernel

private theorem box27686_26_gram153_run : box27686_26_gram152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram152_left

private def box27686_26_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram152_left 0 0 1 7 (-129547090978454) false).map Grid.toRows)
private def box27686_26_gram153_left : Option (Grid 12) := box27686_26_gram153_leftRows.map Grid.ofRows
private theorem box27686_26_gram153_left_eq : splitChild? row27686Orientation.signs box27686_26_gram152_left 0 0 1 7 (-129547090978454) false = box27686_26_gram153_left := by decide +kernel

private def box27686_26_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram152_left 0 0 1 7 (-129547090978454) true).map Grid.toRows)
private def box27686_26_gram153_right : Option (Grid 12) := box27686_26_gram153_rightRows.map Grid.ofRows
private theorem box27686_26_gram153_right_eq : splitChild? row27686Orientation.signs box27686_26_gram152_left 0 0 1 7 (-129547090978454) true = box27686_26_gram153_right := by decide +kernel

private def box27686_26_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram153_left.bind (run row27686Orientation.signs 22 0x73a8a37173a887939840974080a3849380919871a041703140319740914087a39143a471a371437173417031))).map Grid.toRows)
private def box27686_26_gram154_run0 : Option (Grid 12) := box27686_26_gram154_run0Rows.map Grid.ofRows
private theorem box27686_26_gram154_run0_eq : (box27686_26_gram153_left.bind (run row27686Orientation.signs 22 0x73a8a37173a887939840974080a3849380919871a041703140319740914087a39143a471a371437173417031)) = box27686_26_gram154_run0 := by decide +kernel

private theorem box27686_26_gram154_run : box27686_26_gram153_left.bind (run row27686Orientation.signs 22 0x73a8a37173a887939840974080a3849380919871a041703140319740914087a39143a471a371437173417031) = box27686_26_gram154_run0 :=
  box27686_26_gram154_run0_eq

def box27686_26_gram154 : Tree 12 := .close 22 0x73a8a37173a887939840974080a3849380919871a041703140319740914087a39143a471a371437173417031
private theorem box27686_26_gram154_checked : box27686_26_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram154_run (by decide +kernel)

private def box27686_26_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram153_right.bind (run row27686Orientation.signs 29 0xb198b193b7839031b3989873917398409740914080a387938493a073809198718471a041703140319740914087a38493a471a371437173417031))).map Grid.toRows)
private def box27686_26_gram155_run0 : Option (Grid 12) := box27686_26_gram155_run0Rows.map Grid.ofRows
private theorem box27686_26_gram155_run0_eq : (box27686_26_gram153_right.bind (run row27686Orientation.signs 29 0xb198b193b7839031b3989873917398409740914080a387938493a073809198718471a041703140319740914087a38493a471a371437173417031)) = box27686_26_gram155_run0 := by decide +kernel

private theorem box27686_26_gram155_run : box27686_26_gram153_right.bind (run row27686Orientation.signs 29 0xb198b193b7839031b3989873917398409740914080a387938493a073809198718471a041703140319740914087a38493a471a371437173417031) = box27686_26_gram155_run0 :=
  box27686_26_gram155_run0_eq

private def box27686_26_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram155_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram155_left : Option (Grid 12) := box27686_26_gram155_leftRows.map Grid.ofRows
private theorem box27686_26_gram155_left_eq : splitChild? row27686Orientation.signs box27686_26_gram155_run0 0 0 1 10 (129547090978453) false = box27686_26_gram155_left := by decide +kernel

private def box27686_26_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram155_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram155_right : Option (Grid 12) := box27686_26_gram155_rightRows.map Grid.ofRows
private theorem box27686_26_gram155_right_eq : splitChild? row27686Orientation.signs box27686_26_gram155_run0 0 0 1 10 (129547090978453) true = box27686_26_gram155_right := by decide +kernel

private def box27686_26_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram155_left.bind (run row27686Orientation.signs 11 0xa09790a4a094a08497a380a3a983a971a471a341a041))).map Grid.toRows)
private def box27686_26_gram156_run0 : Option (Grid 12) := box27686_26_gram156_run0Rows.map Grid.ofRows
private theorem box27686_26_gram156_run0_eq : (box27686_26_gram155_left.bind (run row27686Orientation.signs 11 0xa09790a4a094a08497a380a3a983a971a471a341a041)) = box27686_26_gram156_run0 := by decide +kernel

private theorem box27686_26_gram156_run : box27686_26_gram155_left.bind (run row27686Orientation.signs 11 0xa09790a4a094a08497a380a3a983a971a471a341a041) = box27686_26_gram156_run0 :=
  box27686_26_gram156_run0_eq

def box27686_26_gram156 : Tree 12 := .close 11 0xa09790a4a094a08497a380a3a983a971a471a341a041
private theorem box27686_26_gram156_checked : box27686_26_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram156_run (by decide +kernel)

private def box27686_26_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram155_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7533270b3a9b7a887a3a983b5735371a341a940b7a8a07375a1ba81a471a371a341a041))).map Grid.toRows)
private def box27686_26_gram157_run0 : Option (Grid 12) := box27686_26_gram157_run0Rows.map Grid.ofRows
private theorem box27686_26_gram157_run0_eq : (box27686_26_gram155_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7533270b3a9b7a887a3a983b5735371a341a940b7a8a07375a1ba81a471a371a341a041)) = box27686_26_gram157_run0 := by decide +kernel

private theorem box27686_26_gram157_run : box27686_26_gram155_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7533270b3a9b7a887a3a983b5735371a341a940b7a8a07375a1ba81a471a371a341a041) = box27686_26_gram157_run0 :=
  box27686_26_gram157_run0_eq

def box27686_26_gram157 : Tree 12 := .close 23 0x52b6b265b573b2735273b7533270b3a9b7a887a3a983b5735371a341a940b7a8a07375a1ba81a471a371a341a041
private theorem box27686_26_gram157_checked : box27686_26_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram157_run (by decide +kernel)

def box27686_26_gram155 : Tree 12 := .split 29 0xb198b193b7839031b3989873917398409740914080a387938493a073809198718471a041703140319740914087a38493a471a371437173417031 1 10 (129547090978453) box27686_26_gram156 box27686_26_gram157
private theorem box27686_26_gram155_checked : box27686_26_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram155_run box27686_26_gram155_left_eq box27686_26_gram155_right_eq box27686_26_gram156_checked box27686_26_gram157_checked

def box27686_26_gram153 : Tree 12 := .split 0 0x0 1 7 (-129547090978454) box27686_26_gram154 box27686_26_gram155
private theorem box27686_26_gram153_checked : box27686_26_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram153_run box27686_26_gram153_left_eq box27686_26_gram153_right_eq box27686_26_gram154_checked box27686_26_gram155_checked

private def box27686_26_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram152_right.bind (run row27686Orientation.signs 10 0x8493981087a380a38091a341a04175a1a971a471))).map Grid.toRows)
private def box27686_26_gram158_run0 : Option (Grid 12) := box27686_26_gram158_run0Rows.map Grid.ofRows
private theorem box27686_26_gram158_run0_eq : (box27686_26_gram152_right.bind (run row27686Orientation.signs 10 0x8493981087a380a38091a341a04175a1a971a471)) = box27686_26_gram158_run0 := by decide +kernel

private theorem box27686_26_gram158_run : box27686_26_gram152_right.bind (run row27686Orientation.signs 10 0x8493981087a380a38091a341a04175a1a971a471) = box27686_26_gram158_run0 :=
  box27686_26_gram158_run0_eq

private def box27686_26_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram158_run0 0 0 1 7 (-129547090978454) false).map Grid.toRows)
private def box27686_26_gram158_left : Option (Grid 12) := box27686_26_gram158_leftRows.map Grid.ofRows
private theorem box27686_26_gram158_left_eq : splitChild? row27686Orientation.signs box27686_26_gram158_run0 0 0 1 7 (-129547090978454) false = box27686_26_gram158_left := by decide +kernel

private def box27686_26_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram158_run0 0 0 1 7 (-129547090978454) true).map Grid.toRows)
private def box27686_26_gram158_right : Option (Grid 12) := box27686_26_gram158_rightRows.map Grid.ofRows
private theorem box27686_26_gram158_right_eq : splitChild? row27686Orientation.signs box27686_26_gram158_run0 0 0 1 7 (-129547090978454) true = box27686_26_gram158_right := by decide +kernel

private def box27686_26_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram158_left.bind (run row27686Orientation.signs 32 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b1988793b193b0939083a97398739173817380919740b39880a3879398739173a0739073a04170314031a9409840974087a3a07375a1a4718471a371437173417031))).map Grid.toRows)
private def box27686_26_gram159_run0 : Option (Grid 12) := box27686_26_gram159_run0Rows.map Grid.ofRows
private theorem box27686_26_gram159_run0_eq : (box27686_26_gram158_left.bind (run row27686Orientation.signs 32 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b1988793b193b0939083a97398739173817380919740b39880a3879398739173a0739073a04170314031a9409840974087a3a07375a1a4718471a371437173417031)) = box27686_26_gram159_run0 := by decide +kernel

private def box27686_26_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram159_run0.bind (run row27686Orientation.signs 23 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b198))).map Grid.toRows)
private def box27686_26_gram159_run32 : Option (Grid 12) := box27686_26_gram159_run32Rows.map Grid.ofRows
private theorem box27686_26_gram159_run32_eq : (box27686_26_gram159_run0.bind (run row27686Orientation.signs 23 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b198)) = box27686_26_gram159_run32 := by decide +kernel

private theorem box27686_26_gram159_run : box27686_26_gram158_left.bind (run row27686Orientation.signs 55 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b1988793b193b0939083a97398739173817380919740b39880a3879398739173a0739073a04170314031a9409840974087a3a07375a1a4718471a371437173417031) = box27686_26_gram159_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b1988793b193b0939083a97398739173817380919740b39880a3879398739173a0739073a04170314031a9409840974087a3a07375a1a4718471a371437173417031 box27686_26_gram159_run0_eq (box27686_26_gram159_run32_eq)

def box27686_26_gram159 : Tree 12 := .close 55 0xb091b081803181b9b197b097b1a5917497a3b7839083b5738091b781a341a4909140b3a9a9b8b7a88173ba81b1988793b193b0939083a97398739173817380919740b39880a3879398739173a0739073a04170314031a9409840974087a3a07375a1a4718471a371437173417031
private theorem box27686_26_gram159_checked : box27686_26_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram159_run (by decide +kernel)

private def box27686_26_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram158_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b573ba81b781b3a9a9b8b7a8b1988173ba81b1988793b193a9739873917397409140b3989873703140319840974087a375a18471a3715371437173417031))).map Grid.toRows)
private def box27686_26_gram160_run0 : Option (Grid 12) := box27686_26_gram160_run0Rows.map Grid.ofRows
private theorem box27686_26_gram160_run0_eq : (box27686_26_gram158_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b573ba81b781b3a9a9b8b7a8b1988173ba81b1988793b193a9739873917397409140b3989873703140319840974087a375a18471a3715371437173417031)) = box27686_26_gram160_run0 := by decide +kernel

private def box27686_26_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram160_run0.bind (run row27686Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box27686_26_gram160_run32 : Option (Grid 12) := box27686_26_gram160_run32Rows.map Grid.ofRows
private theorem box27686_26_gram160_run32_eq : (box27686_26_gram160_run0.bind (run row27686Orientation.signs 1 0x98b1)) = box27686_26_gram160_run32 := by decide +kernel

private theorem box27686_26_gram160_run : box27686_26_gram158_right.bind (run row27686Orientation.signs 33 0x98b1b1a5b573ba81b781b3a9a9b8b7a8b1988173ba81b1988793b193a9739873917397409140b3989873703140319840974087a375a18471a3715371437173417031) = box27686_26_gram160_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b1b1a5b573ba81b781b3a9a9b8b7a8b1988173ba81b1988793b193a9739873917397409140b3989873703140319840974087a375a18471a3715371437173417031 box27686_26_gram160_run0_eq (box27686_26_gram160_run32_eq)

def box27686_26_gram160 : Tree 12 := .close 33 0x98b1b1a5b573ba81b781b3a9a9b8b7a8b1988173ba81b1988793b193a9739873917397409140b3989873703140319840974087a375a18471a3715371437173417031
private theorem box27686_26_gram160_checked : box27686_26_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram160_run (by decide +kernel)

def box27686_26_gram158 : Tree 12 := .split 10 0x8493981087a380a38091a341a04175a1a971a471 1 7 (-129547090978454) box27686_26_gram159 box27686_26_gram160
private theorem box27686_26_gram158_checked : box27686_26_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram158_run box27686_26_gram158_left_eq box27686_26_gram158_right_eq box27686_26_gram159_checked box27686_26_gram160_checked

def box27686_26_gram152 : Tree 12 := .split 5 0xa9419741403191434371 1 10 (140865401964689) box27686_26_gram153 box27686_26_gram158
private theorem box27686_26_gram152_checked : box27686_26_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram152_run box27686_26_gram152_left_eq box27686_26_gram152_right_eq box27686_26_gram153_checked box27686_26_gram158_checked

def box27686_26_gram136 : Tree 12 := .split 1 0x4375 1 7 (-140865401964690) box27686_26_gram137 box27686_26_gram152
private theorem box27686_26_gram136_checked : box27686_26_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram136_run box27686_26_gram136_left_eq box27686_26_gram136_right_eq box27686_26_gram137_checked box27686_26_gram152_checked

def box27686_26_gram134 : Tree 12 := .split 4 0x957475a154a1a471 3 7 (-49874276741687) box27686_26_gram135 box27686_26_gram136
private theorem box27686_26_gram134_checked : box27686_26_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram134_run box27686_26_gram134_left_eq box27686_26_gram134_right_eq box27686_26_gram135_checked box27686_26_gram136_checked

private def box27686_26_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram133_right.bind (run row27686Orientation.signs 19 0x87938493734140319870974087a380a343719741a03170314375917471a375a154a1a451a351))).map Grid.toRows)
private def box27686_26_gram161_run0 : Option (Grid 12) := box27686_26_gram161_run0Rows.map Grid.ofRows
private theorem box27686_26_gram161_run0_eq : (box27686_26_gram133_right.bind (run row27686Orientation.signs 19 0x87938493734140319870974087a380a343719741a03170314375917471a375a154a1a451a351)) = box27686_26_gram161_run0 := by decide +kernel

private theorem box27686_26_gram161_run : box27686_26_gram133_right.bind (run row27686Orientation.signs 19 0x87938493734140319870974087a380a343719741a03170314375917471a375a154a1a451a351) = box27686_26_gram161_run0 :=
  box27686_26_gram161_run0_eq

private def box27686_26_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram161_run0 0 0 1 10 (185176527632467) false).map Grid.toRows)
private def box27686_26_gram161_left : Option (Grid 12) := box27686_26_gram161_leftRows.map Grid.ofRows
private theorem box27686_26_gram161_left_eq : splitChild? row27686Orientation.signs box27686_26_gram161_run0 0 0 1 10 (185176527632467) false = box27686_26_gram161_left := by decide +kernel

private def box27686_26_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram161_run0 0 0 1 10 (185176527632467) true).map Grid.toRows)
private def box27686_26_gram161_right : Option (Grid 12) := box27686_26_gram161_rightRows.map Grid.ofRows
private theorem box27686_26_gram161_right_eq : splitChild? row27686Orientation.signs box27686_26_gram161_run0 0 0 1 10 (185176527632467) true = box27686_26_gram161_right := by decide +kernel

private def box27686_26_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram161_left.bind (run row27686Orientation.signs 8 0x984080a3847187a381a3a341a031a451))).map Grid.toRows)
private def box27686_26_gram162_run0 : Option (Grid 12) := box27686_26_gram162_run0Rows.map Grid.ofRows
private theorem box27686_26_gram162_run0_eq : (box27686_26_gram161_left.bind (run row27686Orientation.signs 8 0x984080a3847187a381a3a341a031a451)) = box27686_26_gram162_run0 := by decide +kernel

private theorem box27686_26_gram162_run : box27686_26_gram161_left.bind (run row27686Orientation.signs 8 0x984080a3847187a381a3a341a031a451) = box27686_26_gram162_run0 :=
  box27686_26_gram162_run0_eq

private def box27686_26_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram162_run0 0 0 1 7 (-148820134313137) false).map Grid.toRows)
private def box27686_26_gram162_left : Option (Grid 12) := box27686_26_gram162_leftRows.map Grid.ofRows
private theorem box27686_26_gram162_left_eq : splitChild? row27686Orientation.signs box27686_26_gram162_run0 0 0 1 7 (-148820134313137) false = box27686_26_gram162_left := by decide +kernel

private def box27686_26_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram162_run0 0 0 1 7 (-148820134313137) true).map Grid.toRows)
private def box27686_26_gram162_right : Option (Grid 12) := box27686_26_gram162_rightRows.map Grid.ofRows
private theorem box27686_26_gram162_right_eq : splitChild? row27686Orientation.signs box27686_26_gram162_run0 0 0 1 7 (-148820134313137) true = box27686_26_gram162_right := by decide +kernel

private def box27686_26_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram162_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b19397409140b39898737031a940974087a3a9739173a0739073a47173417031))).map Grid.toRows)
private def box27686_26_gram163_run0 : Option (Grid 12) := box27686_26_gram163_run0Rows.map Grid.ofRows
private theorem box27686_26_gram163_run0_eq : (box27686_26_gram162_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b19397409140b39898737031a940974087a3a9739173a0739073a47173417031)) = box27686_26_gram163_run0 := by decide +kernel

private theorem box27686_26_gram163_run : box27686_26_gram162_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b19397409140b39898737031a940974087a3a9739173a0739073a47173417031) = box27686_26_gram163_run0 :=
  box27686_26_gram163_run0_eq

def box27686_26_gram163 : Tree 12 := .close 20 0x73a9a9b8ba81b198b19397409140b39898737031a940974087a3a9739173a0739073a47173417031
private theorem box27686_26_gram163_checked : box27686_26_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram162_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram163_run (by decide +kernel)

private def box27686_26_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram162_right.bind (run row27686Orientation.signs 32 0x917497a391a3a973a341a490a9b8908398738091ba8197409140b198b19398739173a0739073a0317031403197409140b39887a381a39873a371437173417031))).map Grid.toRows)
private def box27686_26_gram164_run0 : Option (Grid 12) := box27686_26_gram164_run0Rows.map Grid.ofRows
private theorem box27686_26_gram164_run0_eq : (box27686_26_gram162_right.bind (run row27686Orientation.signs 32 0x917497a391a3a973a341a490a9b8908398738091ba8197409140b198b19398739173a0739073a0317031403197409140b39887a381a39873a371437173417031)) = box27686_26_gram164_run0 := by decide +kernel

private theorem box27686_26_gram164_run : box27686_26_gram162_right.bind (run row27686Orientation.signs 32 0x917497a391a3a973a341a490a9b8908398738091ba8197409140b198b19398739173a0739073a0317031403197409140b39887a381a39873a371437173417031) = box27686_26_gram164_run0 :=
  box27686_26_gram164_run0_eq

def box27686_26_gram164 : Tree 12 := .close 32 0x917497a391a3a973a341a490a9b8908398738091ba8197409140b198b19398739173a0739073a0317031403197409140b39887a381a39873a371437173417031
private theorem box27686_26_gram164_checked : box27686_26_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram162_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram164_run (by decide +kernel)

def box27686_26_gram162 : Tree 12 := .split 8 0x984080a3847187a381a3a341a031a451 1 7 (-148820134313137) box27686_26_gram163 box27686_26_gram164
private theorem box27686_26_gram162_checked : box27686_26_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram162_run box27686_26_gram162_left_eq box27686_26_gram162_right_eq box27686_26_gram163_checked box27686_26_gram164_checked

private def box27686_26_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram161_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram165_run0 : Option (Grid 12) := box27686_26_gram165_run0Rows.map Grid.ofRows
private theorem box27686_26_gram165_run0_eq : (box27686_26_gram161_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram165_run0 := by decide +kernel

private theorem box27686_26_gram165_run : box27686_26_gram161_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram165_run0 :=
  box27686_26_gram165_run0_eq

def box27686_26_gram165 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram165_checked : box27686_26_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram165_run (by decide +kernel)

def box27686_26_gram161 : Tree 12 := .split 19 0x87938493734140319870974087a380a343719741a03170314375917471a375a154a1a451a351 1 10 (185176527632467) box27686_26_gram162 box27686_26_gram165
private theorem box27686_26_gram161_checked : box27686_26_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram161_run box27686_26_gram161_left_eq box27686_26_gram161_right_eq box27686_26_gram162_checked box27686_26_gram165_checked

def box27686_26_gram133 : Tree 12 := .split 0 0x0 1 10 (163502023937161) box27686_26_gram134 box27686_26_gram161
private theorem box27686_26_gram133_checked : box27686_26_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram133_run box27686_26_gram133_left_eq box27686_26_gram133_right_eq box27686_26_gram134_checked box27686_26_gram161_checked

def box27686_26_gram119 : Tree 12 := .split 1 0x75a3 1 7 (-163502023937162) box27686_26_gram120 box27686_26_gram133
theorem box27686_26_gram119_checked : box27686_26_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram118_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram119_run box27686_26_gram119_left_eq box27686_26_gram119_right_eq box27686_26_gram120_checked box27686_26_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
