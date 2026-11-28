module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1494_right.bind (run row27686Orientation.signs 10 0x70a2a273327073a1a0317031a17575a371a3a351))).map Grid.toRows)
private def box27686_22_gram1698_run0 : Option (Grid 12) := box27686_22_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1698_run0_eq : (box27686_22_gram1494_right.bind (run row27686Orientation.signs 10 0x70a2a273327073a1a0317031a17575a371a3a351)) = box27686_22_gram1698_run0 := by decide +kernel

private theorem box27686_22_gram1698_run : box27686_22_gram1494_right.bind (run row27686Orientation.signs 10 0x70a2a273327073a1a0317031a17575a371a3a351) = box27686_22_gram1698_run0 :=
  box27686_22_gram1698_run0_eq

private def box27686_22_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1698_run0 0 0 3 7 (45266118211762) false).map Grid.toRows)
private def box27686_22_gram1698_left : Option (Grid 12) := box27686_22_gram1698_leftRows.map Grid.ofRows
private theorem box27686_22_gram1698_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1698_run0 0 0 3 7 (45266118211762) false = box27686_22_gram1698_left := by decide +kernel

private def box27686_22_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1698_run0 0 0 3 7 (45266118211762) true).map Grid.toRows)
private def box27686_22_gram1698_right : Option (Grid 12) := box27686_22_gram1698_rightRows.map Grid.ofRows
private theorem box27686_22_gram1698_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1698_run0 0 0 3 7 (45266118211762) true = box27686_22_gram1698_right := by decide +kernel

private def box27686_22_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1698_left.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372a07287a173a1a471a37153714371a0317031403132a043a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a381a371a3a173a3717031))).map Grid.toRows)
private def box27686_22_gram1699_run0 : Option (Grid 12) := box27686_22_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1699_run0_eq : (box27686_22_gram1698_left.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372a07287a173a1a471a37153714371a0317031403132a043a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a381a371a3a173a3717031)) = box27686_22_gram1699_run0 := by decide +kernel

private def box27686_22_gram1699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1699_run0.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372))).map Grid.toRows)
private def box27686_22_gram1699_run32 : Option (Grid 12) := box27686_22_gram1699_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1699_run32_eq : (box27686_22_gram1699_run0.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372)) = box27686_22_gram1699_run32 := by decide +kernel

private def box27686_22_gram1699_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1699_run32.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375))).map Grid.toRows)
private def box27686_22_gram1699_run64 : Option (Grid 12) := box27686_22_gram1699_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1699_run64_eq : (box27686_22_gram1699_run32.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375)) = box27686_22_gram1699_run64 := by decide +kernel

private def box27686_22_gram1699_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1699_run64.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a940))).map Grid.toRows)
private def box27686_22_gram1699_run96 : Option (Grid 12) := box27686_22_gram1699_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1699_run96_eq : (box27686_22_gram1699_run64.bind (run row27686Orientation.signs 32 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a940)) = box27686_22_gram1699_run96 := by decide +kernel

private def box27686_22_gram1699_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1699_run96.bind (run row27686Orientation.signs 20 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a3715371437186217621))).map Grid.toRows)
private def box27686_22_gram1699_run128 : Option (Grid 12) := box27686_22_gram1699_run128Rows.map Grid.ofRows
private theorem box27686_22_gram1699_run128_eq : (box27686_22_gram1699_run96.bind (run row27686Orientation.signs 20 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a3715371437186217621)) = box27686_22_gram1699_run128 := by decide +kernel

private theorem box27686_22_gram1699_run : box27686_22_gram1698_left.bind (run row27686Orientation.signs 148 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372a07287a173a1a471a37153714371a0317031403132a043a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a381a371a3a173a3717031) = box27686_22_gram1699_run128 :=
  run_from_eq row27686Orientation.signs 32 116 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372a07287a173a1a471a37153714371a0317031403132a043a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a381a371a3a173a3717031 box27686_22_gram1699_run0_eq (run_from_eq row27686Orientation.signs 32 84 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372 box27686_22_gram1699_run32_eq (run_from_eq row27686Orientation.signs 32 52 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375 box27686_22_gram1699_run64_eq (run_from_eq row27686Orientation.signs 32 20 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a940 box27686_22_gram1699_run96_eq (box27686_22_gram1699_run128_eq))))

def box27686_22_gram1699 : Tree 12 := .close 148 0x7632769196719761762163b996b898b6b375617597a375a321a391439671a371537143718621762132a0a94098409740914086b9617597a375a371a321a390a380a3a273827321738073914370a287a173a1b7819671a471847153719741a0314031762132a0a9409840914043a781a7617521a390a380a3b193a273a173217380739143a07287a1a4718471a3714371a03170314031762132a0a94084a743a781a761a5a675b375b79497a387a375a371a321a390a3a273a1732173a6537653a072635287a173a1a471a37153714371a0317031403132a0a94075a371a3b783a2735273a1736372a07287a173a1a471a37153714371a0317031403132a043a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a381a371a3a173a3717031
private theorem box27686_22_gram1699_checked : box27686_22_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1698_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1699_run (by decide +kernel)

private def box27686_22_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1698_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_22_gram1700_run0 : Option (Grid 12) := box27686_22_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1700_run0_eq : (box27686_22_gram1698_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_22_gram1700_run0 := by decide +kernel

private theorem box27686_22_gram1700_run : box27686_22_gram1698_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_22_gram1700_run0 :=
  box27686_22_gram1700_run0_eq

private def box27686_22_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1700_run0 0 0 1 7 (-54023555786446) false).map Grid.toRows)
private def box27686_22_gram1700_left : Option (Grid 12) := box27686_22_gram1700_leftRows.map Grid.ofRows
private theorem box27686_22_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1700_run0 0 0 1 7 (-54023555786446) false = box27686_22_gram1700_left := by decide +kernel

private def box27686_22_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1700_run0 0 0 1 7 (-54023555786446) true).map Grid.toRows)
private def box27686_22_gram1700_right : Option (Grid 12) := box27686_22_gram1700_rightRows.map Grid.ofRows
private theorem box27686_22_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1700_run0 0 0 1 7 (-54023555786446) true = box27686_22_gram1700_right := by decide +kernel

private def box27686_22_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1700_left.bind (run row27686Orientation.signs 3 0xa273a3717031))).map Grid.toRows)
private def box27686_22_gram1701_run0 : Option (Grid 12) := box27686_22_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1701_run0_eq : (box27686_22_gram1700_left.bind (run row27686Orientation.signs 3 0xa273a3717031)) = box27686_22_gram1701_run0 := by decide +kernel

private theorem box27686_22_gram1701_run : box27686_22_gram1700_left.bind (run row27686Orientation.signs 3 0xa273a3717031) = box27686_22_gram1701_run0 :=
  box27686_22_gram1701_run0_eq

private def box27686_22_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1701_run0 0 0 1 10 (175497725290703) false).map Grid.toRows)
private def box27686_22_gram1701_left : Option (Grid 12) := box27686_22_gram1701_leftRows.map Grid.ofRows
private theorem box27686_22_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1701_run0 0 0 1 10 (175497725290703) false = box27686_22_gram1701_left := by decide +kernel

private def box27686_22_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1701_run0 0 0 1 10 (175497725290703) true).map Grid.toRows)
private def box27686_22_gram1701_right : Option (Grid 12) := box27686_22_gram1701_rightRows.map Grid.ofRows
private theorem box27686_22_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1701_run0 0 0 1 10 (175497725290703) true = box27686_22_gram1701_right := by decide +kernel

private def box27686_22_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1701_left.bind (run row27686Orientation.signs 6 0x43a770a287a175a1a471a031))).map Grid.toRows)
private def box27686_22_gram1702_run0 : Option (Grid 12) := box27686_22_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1702_run0_eq : (box27686_22_gram1701_left.bind (run row27686Orientation.signs 6 0x43a770a287a175a1a471a031)) = box27686_22_gram1702_run0 := by decide +kernel

private theorem box27686_22_gram1702_run : box27686_22_gram1701_left.bind (run row27686Orientation.signs 6 0x43a770a287a175a1a471a031) = box27686_22_gram1702_run0 :=
  box27686_22_gram1702_run0_eq

private def box27686_22_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1702_run0 0 0 3 7 (55546175919162) false).map Grid.toRows)
private def box27686_22_gram1702_left : Option (Grid 12) := box27686_22_gram1702_leftRows.map Grid.ofRows
private theorem box27686_22_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1702_run0 0 0 3 7 (55546175919162) false = box27686_22_gram1702_left := by decide +kernel

private def box27686_22_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1702_run0 0 0 3 7 (55546175919162) true).map Grid.toRows)
private def box27686_22_gram1702_right : Option (Grid 12) := box27686_22_gram1702_rightRows.map Grid.ofRows
private theorem box27686_22_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1702_run0 0 0 3 7 (55546175919162) true = box27686_22_gram1702_right := by decide +kernel

private def box27686_22_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1702_left.bind (run row27686Orientation.signs 32 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a27332a0a94075a380a3a273a65376539143635280a1847153719731a031403132a084a743a7a67587a375a381a3a273527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1703_run0 : Option (Grid 12) := box27686_22_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1703_run0_eq : (box27686_22_gram1702_left.bind (run row27686Orientation.signs 32 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a27332a0a94075a380a3a273a65376539143635280a1847153719731a031403132a084a743a7a67587a375a381a3a273527391436372a072a3715371437170313270)) = box27686_22_gram1703_run0 := by decide +kernel

private def box27686_22_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1703_run0.bind (run row27686Orientation.signs 32 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a273))).map Grid.toRows)
private def box27686_22_gram1703_run32 : Option (Grid 12) := box27686_22_gram1703_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1703_run32_eq : (box27686_22_gram1703_run0.bind (run row27686Orientation.signs 32 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a273)) = box27686_22_gram1703_run32 := by decide +kernel

private theorem box27686_22_gram1703_run : box27686_22_gram1702_left.bind (run row27686Orientation.signs 64 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a27332a0a94075a380a3a273a65376539143635280a1847153719731a031403132a084a743a7a67587a375a381a3a273527391436372a072a3715371437170313270) = box27686_22_gram1703_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a27332a0a94075a380a3a273a65376539143635280a1847153719731a031403132a084a743a7a67587a375a381a3a273527391436372a072a3715371437170313270 box27686_22_gram1703_run0_eq (box27686_22_gram1703_run32_eq)

private def box27686_22_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1703_run32 0 0 1 7 (-62577316303665) false).map Grid.toRows)
private def box27686_22_gram1703_left : Option (Grid 12) := box27686_22_gram1703_leftRows.map Grid.ofRows
private theorem box27686_22_gram1703_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1703_run32 0 0 1 7 (-62577316303665) false = box27686_22_gram1703_left := by decide +kernel

private def box27686_22_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1703_run32 0 0 1 7 (-62577316303665) true).map Grid.toRows)
private def box27686_22_gram1703_right : Option (Grid 12) := box27686_22_gram1703_rightRows.map Grid.ofRows
private theorem box27686_22_gram1703_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1703_run32 0 0 1 7 (-62577316303665) true = box27686_22_gram1703_right := by decide +kernel

private def box27686_22_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1703_left.bind (run row27686Orientation.signs 30 0x96b898b696718621762198409740914086b921a798b6617597a375a381a390a380a3a27321739143a07296718471a371537143719741703186217621))).map Grid.toRows)
private def box27686_22_gram1704_run0 : Option (Grid 12) := box27686_22_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1704_run0_eq : (box27686_22_gram1703_left.bind (run row27686Orientation.signs 30 0x96b898b696718621762198409740914086b921a798b6617597a375a381a390a380a3a27321739143a07296718471a371537143719741703186217621)) = box27686_22_gram1704_run0 := by decide +kernel

private theorem box27686_22_gram1704_run : box27686_22_gram1703_left.bind (run row27686Orientation.signs 30 0x96b898b696718621762198409740914086b921a798b6617597a375a381a390a380a3a27321739143a07296718471a371537143719741703186217621) = box27686_22_gram1704_run0 :=
  box27686_22_gram1704_run0_eq

def box27686_22_gram1704 : Tree 12 := .close 30 0x96b898b696718621762198409740914086b921a798b6617597a375a381a390a380a3a27321739143a07296718471a371537143719741703186217621
private theorem box27686_22_gram1704_checked : box27686_22_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1703_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1704_run (by decide +kernel)

private def box27686_22_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1703_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b175617575a3b193b573b162b781967153719741862176219840974021308210321086b932a721a798b66175b794b38497a375a381a321a3b1939143904387a196718471a371537143719731703186217621))).map Grid.toRows)
private def box27686_22_gram1705_run0 : Option (Grid 12) := box27686_22_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1705_run0_eq : (box27686_22_gram1703_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b175617575a3b193b573b162b781967153719741862176219840974021308210321086b932a721a798b66175b794b38497a375a381a321a3b1939143904387a196718471a371537143719731703186217621)) = box27686_22_gram1705_run0 := by decide +kernel

private def box27686_22_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1705_run0.bind (run row27686Orientation.signs 12 0x61b8b19898b6b175617575a3b193b573b162b78196715371))).map Grid.toRows)
private def box27686_22_gram1705_run32 : Option (Grid 12) := box27686_22_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1705_run32_eq : (box27686_22_gram1705_run0.bind (run row27686Orientation.signs 12 0x61b8b19898b6b175617575a3b193b573b162b78196715371)) = box27686_22_gram1705_run32 := by decide +kernel

private theorem box27686_22_gram1705_run : box27686_22_gram1703_right.bind (run row27686Orientation.signs 44 0x61b8b19898b6b175617575a3b193b573b162b781967153719741862176219840974021308210321086b932a721a798b66175b794b38497a375a381a321a3b1939143904387a196718471a371537143719731703186217621) = box27686_22_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61b8b19898b6b175617575a3b193b573b162b781967153719741862176219840974021308210321086b932a721a798b66175b794b38497a375a381a321a3b1939143904387a196718471a371537143719731703186217621 box27686_22_gram1705_run0_eq (box27686_22_gram1705_run32_eq)

def box27686_22_gram1705 : Tree 12 := .close 44 0x61b8b19898b6b175617575a3b193b573b162b781967153719741862176219840974021308210321086b932a721a798b66175b794b38497a375a381a321a3b1939143904387a196718471a371537143719731703186217621
private theorem box27686_22_gram1705_checked : box27686_22_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1703_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1705_run (by decide +kernel)

def box27686_22_gram1703 : Tree 12 := .split 64 0x86b961a59671a62161a5a621762161a597a38273a62161a521a3a273a62132a0a9409840914021a761a521a390a3a273a62132a0a94021a761a521a390a3a27332a0a94075a380a3a273a65376539143635280a1847153719731a031403132a084a743a7a67587a375a381a3a273527391436372a072a3715371437170313270 1 7 (-62577316303665) box27686_22_gram1704 box27686_22_gram1705
private theorem box27686_22_gram1703_checked : box27686_22_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1702_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1703_run box27686_22_gram1703_left_eq box27686_22_gram1703_right_eq box27686_22_gram1704_checked box27686_22_gram1705_checked

private def box27686_22_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1702_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621213061a58273a62132a021a761a5a273a62132a061a5a273a62132a02130a27361a5a65376a2635232a084a721a7a2735273637280a1403132a043a732a787a381a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1706_run0 : Option (Grid 12) := box27686_22_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1706_run0_eq : (box27686_22_gram1702_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621213061a58273a62132a021a761a5a273a62132a061a5a273a62132a02130a27361a5a65376a2635232a084a721a7a2735273637280a1403132a043a732a787a381a3a273a072a371537143717031)) = box27686_22_gram1706_run0 := by decide +kernel

private def box27686_22_gram1706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1706_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a621213061a58273a62132a021a761a5))).map Grid.toRows)
private def box27686_22_gram1706_run32 : Option (Grid 12) := box27686_22_gram1706_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1706_run32_eq : (box27686_22_gram1706_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a621213061a58273a62132a021a761a5)) = box27686_22_gram1706_run32 := by decide +kernel

private theorem box27686_22_gram1706_run : box27686_22_gram1702_right.bind (run row27686Orientation.signs 43 0x61a5a62161a5a621213061a58273a62132a021a761a5a273a62132a061a5a273a62132a02130a27361a5a65376a2635232a084a721a7a2735273637280a1403132a043a732a787a381a3a273a072a371537143717031) = box27686_22_gram1706_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a62161a5a621213061a58273a62132a021a761a5a273a62132a061a5a273a62132a02130a27361a5a65376a2635232a084a721a7a2735273637280a1403132a043a732a787a381a3a273a072a371537143717031 box27686_22_gram1706_run0_eq (box27686_22_gram1706_run32_eq)

private def box27686_22_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1706_run32 0 0 1 7 (-62577316303665) false).map Grid.toRows)
private def box27686_22_gram1706_left : Option (Grid 12) := box27686_22_gram1706_leftRows.map Grid.ofRows
private theorem box27686_22_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1706_run32 0 0 1 7 (-62577316303665) false = box27686_22_gram1706_left := by decide +kernel

private def box27686_22_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1706_run32 0 0 1 7 (-62577316303665) true).map Grid.toRows)
private def box27686_22_gram1706_right : Option (Grid 12) := box27686_22_gram1706_rightRows.map Grid.ofRows
private theorem box27686_22_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1706_run32 0 0 1 7 (-62577316303665) true = box27686_22_gram1706_right := by decide +kernel

private def box27686_22_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1706_left.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b661a5a2738273967197419731a6218621762132a098402130321032a721a7617587a381a380a3a2732173a07391439043a07275a18471a371437170317621))).map Grid.toRows)
private def box27686_22_gram1707_run0 : Option (Grid 12) := box27686_22_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1707_run0_eq : (box27686_22_gram1706_left.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b661a5a2738273967197419731a6218621762132a098402130321032a721a7617587a381a380a3a2732173a07391439043a07275a18471a371437170317621)) = box27686_22_gram1707_run0 := by decide +kernel

private def box27686_22_gram1707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1707_run0.bind (run row27686Orientation.signs 8 0x8162813282612130321086b996b821a7))).map Grid.toRows)
private def box27686_22_gram1707_run32 : Option (Grid 12) := box27686_22_gram1707_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1707_run32_eq : (box27686_22_gram1707_run0.bind (run row27686Orientation.signs 8 0x8162813282612130321086b996b821a7)) = box27686_22_gram1707_run32 := by decide +kernel

private theorem box27686_22_gram1707_run : box27686_22_gram1706_left.bind (run row27686Orientation.signs 40 0x8162813282612130321086b996b821a798b661a5a2738273967197419731a6218621762132a098402130321032a721a7617587a381a380a3a2732173a07391439043a07275a18471a371437170317621) = box27686_22_gram1707_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8162813282612130321086b996b821a798b661a5a2738273967197419731a6218621762132a098402130321032a721a7617587a381a380a3a2732173a07391439043a07275a18471a371437170317621 box27686_22_gram1707_run0_eq (box27686_22_gram1707_run32_eq)

def box27686_22_gram1707 : Tree 12 := .close 40 0x8162813282612130321086b996b821a798b661a5a2738273967197419731a6218621762132a098402130321032a721a7617587a381a380a3a2732173a07391439043a07275a18471a371437170317621
private theorem box27686_22_gram1707_checked : box27686_22_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1706_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1707_run (by decide +kernel)

private def box27686_22_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1706_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_22_gram1708_run0 : Option (Grid 12) := box27686_22_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1708_run0_eq : (box27686_22_gram1706_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_22_gram1708_run0 := by decide +kernel

private theorem box27686_22_gram1708_run : box27686_22_gram1706_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_22_gram1708_run0 :=
  box27686_22_gram1708_run0_eq

def box27686_22_gram1708 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_22_gram1708_checked : box27686_22_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1706_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1708_run (by decide +kernel)

def box27686_22_gram1706 : Tree 12 := .split 43 0x61a5a62161a5a621213061a58273a62132a021a761a5a273a62132a061a5a273a62132a02130a27361a5a65376a2635232a084a721a7a2735273637280a1403132a043a732a787a381a3a273a072a371537143717031 1 7 (-62577316303665) box27686_22_gram1707 box27686_22_gram1708
private theorem box27686_22_gram1706_checked : box27686_22_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1702_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1706_run box27686_22_gram1706_left_eq box27686_22_gram1706_right_eq box27686_22_gram1707_checked box27686_22_gram1708_checked

def box27686_22_gram1702 : Tree 12 := .split 6 0x43a770a287a175a1a471a031 3 7 (55546175919162) box27686_22_gram1703 box27686_22_gram1706
private theorem box27686_22_gram1702_checked : box27686_22_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1701_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1702_run box27686_22_gram1702_left_eq box27686_22_gram1702_right_eq box27686_22_gram1703_checked box27686_22_gram1706_checked

private def box27686_22_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1701_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1709_run0 : Option (Grid 12) := box27686_22_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1709_run0_eq : (box27686_22_gram1701_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1709_run0 := by decide +kernel

private theorem box27686_22_gram1709_run : box27686_22_gram1701_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1709_run0 :=
  box27686_22_gram1709_run0_eq

def box27686_22_gram1709 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1709_checked : box27686_22_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1701_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1709_run (by decide +kernel)

def box27686_22_gram1701 : Tree 12 := .split 3 0xa273a3717031 1 10 (175497725290703) box27686_22_gram1702 box27686_22_gram1709
private theorem box27686_22_gram1701_checked : box27686_22_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1700_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1701_run box27686_22_gram1701_left_eq box27686_22_gram1701_right_eq box27686_22_gram1702_checked box27686_22_gram1709_checked

private def box27686_22_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1700_right.bind (run row27686Orientation.signs 22 0x103232a1a1302130321032a721a721a3a273a07273a1a371a031703132a0a17571a3a273a07273a1a3717031))).map Grid.toRows)
private def box27686_22_gram1710_run0 : Option (Grid 12) := box27686_22_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1710_run0_eq : (box27686_22_gram1700_right.bind (run row27686Orientation.signs 22 0x103232a1a1302130321032a721a721a3a273a07273a1a371a031703132a0a17571a3a273a07273a1a3717031)) = box27686_22_gram1710_run0 := by decide +kernel

private theorem box27686_22_gram1710_run : box27686_22_gram1700_right.bind (run row27686Orientation.signs 22 0x103232a1a1302130321032a721a721a3a273a07273a1a371a031703132a0a17571a3a273a07273a1a3717031) = box27686_22_gram1710_run0 :=
  box27686_22_gram1710_run0_eq

def box27686_22_gram1710 : Tree 12 := .close 22 0x103232a1a1302130321032a721a721a3a273a07273a1a371a031703132a0a17571a3a273a07273a1a3717031
private theorem box27686_22_gram1710_checked : box27686_22_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1700_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1710_run (by decide +kernel)

def box27686_22_gram1700 : Tree 12 := .split 2 0x32707031 1 7 (-54023555786446) box27686_22_gram1701 box27686_22_gram1710
private theorem box27686_22_gram1700_checked : box27686_22_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1698_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1700_run box27686_22_gram1700_left_eq box27686_22_gram1700_right_eq box27686_22_gram1701_checked box27686_22_gram1710_checked

def box27686_22_gram1698 : Tree 12 := .split 10 0x70a2a273327073a1a0317031a17575a371a3a351 3 7 (45266118211762) box27686_22_gram1699 box27686_22_gram1700
theorem box27686_22_gram1698_checked : box27686_22_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1494_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1698_run box27686_22_gram1698_left_eq box27686_22_gram1698_right_eq box27686_22_gram1699_checked box27686_22_gram1700_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
