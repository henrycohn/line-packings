module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram723_right.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_12_gram733_run0 : Option (Grid 12) := box27686_12_gram733_run0Rows.map Grid.ofRows
private theorem box27686_12_gram733_run0_eq : (box27686_12_gram723_right.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_12_gram733_run0 := by decide +kernel

private theorem box27686_12_gram733_run : box27686_12_gram723_right.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_12_gram733_run0 :=
  box27686_12_gram733_run0_eq

private def box27686_12_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram733_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram733_left : Option (Grid 12) := box27686_12_gram733_leftRows.map Grid.ofRows
private theorem box27686_12_gram733_left_eq : splitChild? row27686Orientation.signs box27686_12_gram733_run0 0 0 3 7 (74256626509560) false = box27686_12_gram733_left := by decide +kernel

private def box27686_12_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram733_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram733_right : Option (Grid 12) := box27686_12_gram733_rightRows.map Grid.ofRows
private theorem box27686_12_gram733_right_eq : splitChild? row27686Orientation.signs box27686_12_gram733_run0 0 0 3 7 (74256626509560) true = box27686_12_gram733_right := by decide +kernel

private def box27686_12_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram733_left.bind (run row27686Orientation.signs 8 0x21303210817387a121308173217387a1))).map Grid.toRows)
private def box27686_12_gram734_run0 : Option (Grid 12) := box27686_12_gram734_run0Rows.map Grid.ofRows
private theorem box27686_12_gram734_run0_eq : (box27686_12_gram733_left.bind (run row27686Orientation.signs 8 0x21303210817387a121308173217387a1)) = box27686_12_gram734_run0 := by decide +kernel

private theorem box27686_12_gram734_run : box27686_12_gram733_left.bind (run row27686Orientation.signs 8 0x21303210817387a121308173217387a1) = box27686_12_gram734_run0 :=
  box27686_12_gram734_run0_eq

private def box27686_12_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram734_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram734_left : Option (Grid 12) := box27686_12_gram734_leftRows.map Grid.ofRows
private theorem box27686_12_gram734_left_eq : splitChild? row27686Orientation.signs box27686_12_gram734_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram734_left := by decide +kernel

private def box27686_12_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram734_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram734_right : Option (Grid 12) := box27686_12_gram734_rightRows.map Grid.ofRows
private theorem box27686_12_gram734_right_eq : splitChild? row27686Orientation.signs box27686_12_gram734_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram734_right := by decide +kernel

private def box27686_12_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram734_left.bind (run row27686Orientation.signs 26 0x849381732173607287a140319840321084738173217353714371403184909830321084a743a72173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram735_run0 : Option (Grid 12) := box27686_12_gram735_run0Rows.map Grid.ofRows
private theorem box27686_12_gram735_run0_eq : (box27686_12_gram734_left.bind (run row27686Orientation.signs 26 0x849381732173607287a140319840321084738173217353714371403184909830321084a743a72173807387a175a1a471a3717031)) = box27686_12_gram735_run0 := by decide +kernel

private theorem box27686_12_gram735_run : box27686_12_gram734_left.bind (run row27686Orientation.signs 26 0x849381732173607287a140319840321084738173217353714371403184909830321084a743a72173807387a175a1a471a3717031) = box27686_12_gram735_run0 :=
  box27686_12_gram735_run0_eq

private def box27686_12_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram735_run0 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram735_left : Option (Grid 12) := box27686_12_gram735_leftRows.map Grid.ofRows
private theorem box27686_12_gram735_left_eq : splitChild? row27686Orientation.signs box27686_12_gram735_run0 0 0 1 10 (101493843031802) false = box27686_12_gram735_left := by decide +kernel

private def box27686_12_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram735_run0 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram735_right : Option (Grid 12) := box27686_12_gram735_rightRows.map Grid.ofRows
private theorem box27686_12_gram735_right_eq : splitChild? row27686Orientation.signs box27686_12_gram735_run0 0 0 1 10 (101493843031802) true = box27686_12_gram735_right := by decide +kernel

private def box27686_12_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram735_left.bind (run row27686Orientation.signs 32 0x98b686758573763287a1967197317621984063b996b8b39886a561a591748193978385739173a6537653635287a184715371984091749783527381732173807387a175a184a1a471a37163203210))).map Grid.toRows)
private def box27686_12_gram736_run0 : Option (Grid 12) := box27686_12_gram736_run0Rows.map Grid.ofRows
private theorem box27686_12_gram736_run0_eq : (box27686_12_gram735_left.bind (run row27686Orientation.signs 32 0x98b686758573763287a1967197317621984063b996b8b39886a561a591748193978385739173a6537653635287a184715371984091749783527381732173807387a175a184a1a471a37163203210)) = box27686_12_gram736_run0 := by decide +kernel

private def box27686_12_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram736_run0.bind (run row27686Orientation.signs 7 0x98b686758573763287a196719731))).map Grid.toRows)
private def box27686_12_gram736_run32 : Option (Grid 12) := box27686_12_gram736_run32Rows.map Grid.ofRows
private theorem box27686_12_gram736_run32_eq : (box27686_12_gram736_run0.bind (run row27686Orientation.signs 7 0x98b686758573763287a196719731)) = box27686_12_gram736_run32 := by decide +kernel

private theorem box27686_12_gram736_run : box27686_12_gram735_left.bind (run row27686Orientation.signs 39 0x98b686758573763287a1967197317621984063b996b8b39886a561a591748193978385739173a6537653635287a184715371984091749783527381732173807387a175a184a1a471a37163203210) = box27686_12_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b686758573763287a1967197317621984063b996b8b39886a561a591748193978385739173a6537653635287a184715371984091749783527381732173807387a175a184a1a471a37163203210 box27686_12_gram736_run0_eq (box27686_12_gram736_run32_eq)

def box27686_12_gram736 : Tree 12 := .close 39 0x98b686758573763287a1967197317621984063b996b8b39886a561a591748193978385739173a6537653635287a184715371984091749783527381732173807387a175a184a1a471a37163203210
private theorem box27686_12_gram736_checked : box27686_12_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram736_run (by decide +kernel)

private def box27686_12_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram735_right.bind (run row27686Orientation.signs 32 0x826186b996b8867561758573827381739671867185717621984061a59174978380739753a653765395439143635287a15371954152738173217387a175a184a154a1a47163203210))).map Grid.toRows)
private def box27686_12_gram737_run0 : Option (Grid 12) := box27686_12_gram737_run0Rows.map Grid.ofRows
private theorem box27686_12_gram737_run0_eq : (box27686_12_gram735_right.bind (run row27686Orientation.signs 32 0x826186b996b8867561758573827381739671867185717621984061a59174978380739753a653765395439143635287a15371954152738173217387a175a184a154a1a47163203210)) = box27686_12_gram737_run0 := by decide +kernel

private def box27686_12_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram737_run0.bind (run row27686Orientation.signs 4 0x826186b996b88675))).map Grid.toRows)
private def box27686_12_gram737_run32 : Option (Grid 12) := box27686_12_gram737_run32Rows.map Grid.ofRows
private theorem box27686_12_gram737_run32_eq : (box27686_12_gram737_run0.bind (run row27686Orientation.signs 4 0x826186b996b88675)) = box27686_12_gram737_run32 := by decide +kernel

private theorem box27686_12_gram737_run : box27686_12_gram735_right.bind (run row27686Orientation.signs 36 0x826186b996b8867561758573827381739671867185717621984061a59174978380739753a653765395439143635287a15371954152738173217387a175a184a154a1a47163203210) = box27686_12_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b8867561758573827381739671867185717621984061a59174978380739753a653765395439143635287a15371954152738173217387a175a184a154a1a47163203210 box27686_12_gram737_run0_eq (box27686_12_gram737_run32_eq)

def box27686_12_gram737 : Tree 12 := .close 36 0x826186b996b8867561758573827381739671867185717621984061a59174978380739753a653765395439143635287a15371954152738173217387a175a184a154a1a47163203210
private theorem box27686_12_gram737_checked : box27686_12_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram737_run (by decide +kernel)

def box27686_12_gram735 : Tree 12 := .split 26 0x849381732173607287a140319840321084738173217353714371403184909830321084a743a72173807387a175a1a471a3717031 1 10 (101493843031802) box27686_12_gram736 box27686_12_gram737
private theorem box27686_12_gram735_checked : box27686_12_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram735_run box27686_12_gram735_left_eq box27686_12_gram735_right_eq box27686_12_gram736_checked box27686_12_gram737_checked

private def box27686_12_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram734_right.bind (run row27686Orientation.signs 32 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a7617581738073975387a1954176212130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_12_gram738_run0 : Option (Grid 12) := box27686_12_gram738_run0Rows.map Grid.ofRows
private theorem box27686_12_gram738_run0_eq : (box27686_12_gram734_right.bind (run row27686Orientation.signs 32 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a7617581738073975387a1954176212130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031)) = box27686_12_gram738_run0 := by decide +kernel

private def box27686_12_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram738_run0.bind (run row27686Orientation.signs 32 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a761758173))).map Grid.toRows)
private def box27686_12_gram738_run32 : Option (Grid 12) := box27686_12_gram738_run32Rows.map Grid.ofRows
private theorem box27686_12_gram738_run32_eq : (box27686_12_gram738_run0.bind (run row27686Orientation.signs 32 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a761758173)) = box27686_12_gram738_run32 := by decide +kernel

private def box27686_12_gram738_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram738_run32.bind (run row27686Orientation.signs 9 0x643164904360643096b863b898b6b3a6ba86))).map Grid.toRows)
private def box27686_12_gram738_run64 : Option (Grid 12) := box27686_12_gram738_run64Rows.map Grid.ofRows
private theorem box27686_12_gram738_run64_eq : (box27686_12_gram738_run32.bind (run row27686Orientation.signs 9 0x643164904360643096b863b898b6b3a6ba86)) = box27686_12_gram738_run64 := by decide +kernel

private theorem box27686_12_gram738_run : box27686_12_gram734_right.bind (run row27686Orientation.signs 73 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a7617581738073975387a1954176212130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031) = box27686_12_gram738_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a7617581738073975387a1954176212130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031 box27686_12_gram738_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a761758173 box27686_12_gram738_run32_eq (box27686_12_gram738_run64_eq))

def box27686_12_gram738 : Tree 12 := .close 73 0x643164904360643096b863b898b6b3a6ba8664a56175607360727632a6817681967186716471637176212130321096b863a8a685617597838573817387a1a67186718571762198402130321084a7617581738073975387a1954176212130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031
private theorem box27686_12_gram738_checked : box27686_12_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram734_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram738_run (by decide +kernel)

def box27686_12_gram734 : Tree 12 := .split 8 0x21303210817387a121308173217387a1 1 7 (-31696927363953) box27686_12_gram735 box27686_12_gram738
private theorem box27686_12_gram734_checked : box27686_12_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram734_run box27686_12_gram734_left_eq box27686_12_gram734_right_eq box27686_12_gram735_checked box27686_12_gram738_checked

private def box27686_12_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram733_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_12_gram739_run0 : Option (Grid 12) := box27686_12_gram739_run0Rows.map Grid.ofRows
private theorem box27686_12_gram739_run0_eq : (box27686_12_gram733_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_12_gram739_run0 := by decide +kernel

private theorem box27686_12_gram739_run : box27686_12_gram733_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_12_gram739_run0 :=
  box27686_12_gram739_run0_eq

private def box27686_12_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram739_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram739_left : Option (Grid 12) := box27686_12_gram739_leftRows.map Grid.ofRows
private theorem box27686_12_gram739_left_eq : splitChild? row27686Orientation.signs box27686_12_gram739_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram739_left := by decide +kernel

private def box27686_12_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram739_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram739_right : Option (Grid 12) := box27686_12_gram739_rightRows.map Grid.ofRows
private theorem box27686_12_gram739_right_eq : splitChild? row27686Orientation.signs box27686_12_gram739_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram739_right := by decide +kernel

private def box27686_12_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram739_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a1819391749783607287a1819376539840632084936072403184a098402173765391435371437140313270632084a743a7a0738073a072607287a175a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram740_run0 : Option (Grid 12) := box27686_12_gram740_run0Rows.map Grid.ofRows
private theorem box27686_12_gram740_run0_eq : (box27686_12_gram739_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a1819391749783607287a1819376539840632084936072403184a098402173765391435371437140313270632084a743a7a0738073a072607287a175a1a471a3717031)) = box27686_12_gram740_run0 := by decide +kernel

private def box27686_12_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram740_run0.bind (run row27686Orientation.signs 13 0x81939174978387a181939174978387a181939174978387a18193))).map Grid.toRows)
private def box27686_12_gram740_run32 : Option (Grid 12) := box27686_12_gram740_run32Rows.map Grid.ofRows
private theorem box27686_12_gram740_run32_eq : (box27686_12_gram740_run0.bind (run row27686Orientation.signs 13 0x81939174978387a181939174978387a181939174978387a18193)) = box27686_12_gram740_run32 := by decide +kernel

private theorem box27686_12_gram740_run : box27686_12_gram739_left.bind (run row27686Orientation.signs 45 0x81939174978387a181939174978387a181939174978387a1819391749783607287a1819376539840632084936072403184a098402173765391435371437140313270632084a743a7a0738073a072607287a175a1a471a3717031) = box27686_12_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81939174978387a181939174978387a181939174978387a1819391749783607287a1819376539840632084936072403184a098402173765391435371437140313270632084a743a7a0738073a072607287a175a1a471a3717031 box27686_12_gram740_run0_eq (box27686_12_gram740_run32_eq)

private def box27686_12_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram740_run32 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram740_left : Option (Grid 12) := box27686_12_gram740_leftRows.map Grid.ofRows
private theorem box27686_12_gram740_left_eq : splitChild? row27686Orientation.signs box27686_12_gram740_run32 0 0 1 10 (101493843031802) false = box27686_12_gram740_left := by decide +kernel

private def box27686_12_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram740_run32 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram740_right : Option (Grid 12) := box27686_12_gram740_rightRows.map Grid.ofRows
private theorem box27686_12_gram740_right_eq : splitChild? row27686Orientation.signs box27686_12_gram740_run32 0 0 1 10 (101493843031802) true = box27686_12_gram740_right := by decide +kernel

private def box27686_12_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram740_left.bind (run row27686Orientation.signs 32 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a974917497838573a6538653635287a18571534190319840819352739173847154715371534197319031849098409174a9839783a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram741_run0 : Option (Grid 12) := box27686_12_gram741_run0Rows.map Grid.ofRows
private theorem box27686_12_gram741_run0_eq : (box27686_12_gram740_left.bind (run row27686Orientation.signs 32 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a974917497838573a6538653635287a18571534190319840819352739173847154715371534197319031849098409174a9839783a073807387a175a184a154a1a471a371)) = box27686_12_gram741_run0 := by decide +kernel

private def box27686_12_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram741_run0.bind (run row27686Orientation.signs 21 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a9749174))).map Grid.toRows)
private def box27686_12_gram741_run32 : Option (Grid 12) := box27686_12_gram741_run32Rows.map Grid.ofRows
private theorem box27686_12_gram741_run32_eq : (box27686_12_gram741_run0.bind (run row27686Orientation.signs 21 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a9749174)) = box27686_12_gram741_run32 := by decide +kernel

private theorem box27686_12_gram741_run : box27686_12_gram740_left.bind (run row27686Orientation.signs 53 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a974917497838573a6538653635287a18571534190319840819352739173847154715371534197319031849098409174a9839783a073807387a175a184a154a1a471a371) = box27686_12_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a974917497838573a6538653635287a18571534190319840819352739173847154715371534197319031849098409174a9839783a073807387a175a184a154a1a471a371 box27686_12_gram741_run0_eq (box27686_12_gram741_run32_eq)

def box27686_12_gram741 : Tree 12 := .close 53 0x719661a5a69576959675617576329671957197317621762063b960a996b8b39886a561a5a685a974917497838573a6538653635287a18571534190319840819352739173847154715371534197319031849098409174a9839783a073807387a175a184a154a1a471a371
private theorem box27686_12_gram741_checked : box27686_12_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram741_run (by decide +kernel)

private def box27686_12_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram740_right.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a62161a5819376536352a62161a5917497835273a653635287a15341a940849381935273914354715371403143a79174a9839783a273a07387a175a184a1a471a371))).map Grid.toRows)
private def box27686_12_gram742_run0 : Option (Grid 12) := box27686_12_gram742_run0Rows.map Grid.ofRows
private theorem box27686_12_gram742_run0_eq : (box27686_12_gram740_right.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a62161a5819376536352a62161a5917497835273a653635287a15341a940849381935273914354715371403143a79174a9839783a273a07387a175a184a1a471a371)) = box27686_12_gram742_run0 := by decide +kernel

private def box27686_12_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram742_run0.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a621))).map Grid.toRows)
private def box27686_12_gram742_run32 : Option (Grid 12) := box27686_12_gram742_run32Rows.map Grid.ofRows
private theorem box27686_12_gram742_run32_eq : (box27686_12_gram742_run0.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a621)) = box27686_12_gram742_run32 := by decide +kernel

private def box27686_12_gram742_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram742_run32.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a6909840))).map Grid.toRows)
private def box27686_12_gram742_run64 : Option (Grid 12) := box27686_12_gram742_run64Rows.map Grid.ofRows
private theorem box27686_12_gram742_run64_eq : (box27686_12_gram742_run32.bind (run row27686Orientation.signs 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a6909840)) = box27686_12_gram742_run64 := by decide +kernel

private theorem box27686_12_gram742_run : box27686_12_gram740_right.bind (run row27686Orientation.signs 96 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a62161a5819376536352a62161a5917497835273a653635287a15341a940849381935273914354715371403143a79174a9839783a273a07387a175a184a1a471a371) = box27686_12_gram742_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a62161a5819376536352a62161a5917497835273a653635287a15341a940849381935273914354715371403143a79174a9839783a273a07387a175a184a1a471a371 box27686_12_gram742_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a621 box27686_12_gram742_run32_eq (box27686_12_gram742_run64_eq))

def box27686_12_gram742 : Tree 12 := .close 96 0x8064649396836372607276327681648196716471762186b963b996b8b39861a5819396718621a690984096b861a5917497838273807387a184718621a690984096b864a561a581939753847195418621a690984096b861a5917497838273807387a18471a6218621984061a581938471a62161a5917497838273807387a1a62161a5819376536352a62161a5917497835273a653635287a15341a940849381935273914354715371403143a79174a9839783a273a07387a175a184a1a471a371
private theorem box27686_12_gram742_checked : box27686_12_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram742_run (by decide +kernel)

def box27686_12_gram740 : Tree 12 := .split 45 0x81939174978387a181939174978387a181939174978387a1819391749783607287a1819376539840632084936072403184a098402173765391435371437140313270632084a743a7a0738073a072607287a175a1a471a3717031 1 10 (101493843031802) box27686_12_gram741 box27686_12_gram742
private theorem box27686_12_gram740_checked : box27686_12_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram740_run box27686_12_gram740_left_eq box27686_12_gram740_right_eq box27686_12_gram741_checked box27686_12_gram742_checked

private def box27686_12_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram739_right.bind (run row27686Orientation.signs 13 0x321021303210213032105371213032108173217387a175a17031))).map Grid.toRows)
private def box27686_12_gram743_run0 : Option (Grid 12) := box27686_12_gram743_run0Rows.map Grid.ofRows
private theorem box27686_12_gram743_run0_eq : (box27686_12_gram739_right.bind (run row27686Orientation.signs 13 0x321021303210213032105371213032108173217387a175a17031)) = box27686_12_gram743_run0 := by decide +kernel

private theorem box27686_12_gram743_run : box27686_12_gram739_right.bind (run row27686Orientation.signs 13 0x321021303210213032105371213032108173217387a175a17031) = box27686_12_gram743_run0 :=
  box27686_12_gram743_run0_eq

private def box27686_12_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram743_run0 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram743_left : Option (Grid 12) := box27686_12_gram743_leftRows.map Grid.ofRows
private theorem box27686_12_gram743_left_eq : splitChild? row27686Orientation.signs box27686_12_gram743_run0 0 0 1 10 (101493843031802) false = box27686_12_gram743_left := by decide +kernel

private def box27686_12_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram743_run0 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram743_right : Option (Grid 12) := box27686_12_gram743_rightRows.map Grid.ofRows
private theorem box27686_12_gram743_right_eq : splitChild? row27686Orientation.signs box27686_12_gram743_run0 0 0 1 10 (101493843031802) true = box27686_12_gram743_right := by decide +kernel

private def box27686_12_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram743_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663727681967186717621984096b86175978387a184a186717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram744_run0 : Option (Grid 12) := box27686_12_gram744_run0Rows.map Grid.ofRows
private theorem box27686_12_gram744_run0_eq : (box27686_12_gram743_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663727681967186717621984096b86175978387a184a186717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a1a471a371)) = box27686_12_gram744_run0 := by decide +kernel

private def box27686_12_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram744_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b663727681))).map Grid.toRows)
private def box27686_12_gram744_run32 : Option (Grid 12) := box27686_12_gram744_run32Rows.map Grid.ofRows
private theorem box27686_12_gram744_run32_eq : (box27686_12_gram744_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b663727681)) = box27686_12_gram744_run32 := by decide +kernel

private theorem box27686_12_gram744_run : box27686_12_gram743_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b663727681967186717621984096b86175978387a184a186717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a1a471a371) = box27686_12_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b663727681967186717621984096b86175978387a184a186717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a1a471a371 box27686_12_gram744_run0_eq (box27686_12_gram744_run32_eq)

def box27686_12_gram744 : Tree 12 := .close 38 0x63b996b8b39898b663727681967186717621984096b86175978387a184a186717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a1a471a371
private theorem box27686_12_gram744_checked : box27686_12_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram744_run (by decide +kernel)

private def box27686_12_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram743_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621984096b88675617597838573975387a184a1867195417621984061a581738073a65376539143635287a184a153714031632084a743a752738173607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram745_run0 : Option (Grid 12) := box27686_12_gram745_run0Rows.map Grid.ofRows
private theorem box27686_12_gram745_run0_eq : (box27686_12_gram743_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621984096b88675617597838573975387a184a1867195417621984061a581738073a65376539143635287a184a153714031632084a743a752738173607287a175a154a1a471a371)) = box27686_12_gram745_run0 := by decide +kernel

private def box27686_12_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram745_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375967186717621984096b88675))).map Grid.toRows)
private def box27686_12_gram745_run32 : Option (Grid 12) := box27686_12_gram745_run32Rows.map Grid.ofRows
private theorem box27686_12_gram745_run32_eq : (box27686_12_gram745_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375967186717621984096b88675)) = box27686_12_gram745_run32 := by decide +kernel

private theorem box27686_12_gram745_run : box27686_12_gram743_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b66375967186717621984096b88675617597838573975387a184a1867195417621984061a581738073a65376539143635287a184a153714031632084a743a752738173607287a175a154a1a471a371) = box27686_12_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b66375967186717621984096b88675617597838573975387a184a1867195417621984061a581738073a65376539143635287a184a153714031632084a743a752738173607287a175a154a1a471a371 box27686_12_gram745_run0_eq (box27686_12_gram745_run32_eq)

def box27686_12_gram745 : Tree 12 := .close 43 0x63b996b8b39898b66375967186717621984096b88675617597838573975387a184a1867195417621984061a581738073a65376539143635287a184a153714031632084a743a752738173607287a175a154a1a471a371
private theorem box27686_12_gram745_checked : box27686_12_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram745_run (by decide +kernel)

def box27686_12_gram743 : Tree 12 := .split 13 0x321021303210213032105371213032108173217387a175a17031 1 10 (101493843031802) box27686_12_gram744 box27686_12_gram745
private theorem box27686_12_gram743_checked : box27686_12_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram743_run box27686_12_gram743_left_eq box27686_12_gram743_right_eq box27686_12_gram744_checked box27686_12_gram745_checked

def box27686_12_gram739 : Tree 12 := .split 1 0x3270 1 7 (-31696927363953) box27686_12_gram740 box27686_12_gram743
private theorem box27686_12_gram739_checked : box27686_12_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram739_run box27686_12_gram739_left_eq box27686_12_gram739_right_eq box27686_12_gram740_checked box27686_12_gram743_checked

def box27686_12_gram733 : Tree 12 := .split 2 0x75a154a1 3 7 (74256626509560) box27686_12_gram734 box27686_12_gram739
theorem box27686_12_gram733_checked : box27686_12_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram733_run box27686_12_gram733_left_eq box27686_12_gram733_right_eq box27686_12_gram734_checked box27686_12_gram739_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
