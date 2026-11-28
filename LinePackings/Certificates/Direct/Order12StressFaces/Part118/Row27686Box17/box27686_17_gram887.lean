module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram877_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270))).map Grid.toRows)
private def box27686_17_gram887_run0 : Option (Grid 12) := box27686_17_gram887_run0Rows.map Grid.ofRows
private theorem box27686_17_gram887_run0_eq : (box27686_17_gram877_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270)) = box27686_17_gram887_run0 := by decide +kernel

private theorem box27686_17_gram887_run : box27686_17_gram877_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270) = box27686_17_gram887_run0 :=
  box27686_17_gram887_run0_eq

private def box27686_17_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram887_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram887_left : Option (Grid 12) := box27686_17_gram887_leftRows.map Grid.ofRows
private theorem box27686_17_gram887_left_eq : splitChild? row27686Orientation.signs box27686_17_gram887_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram887_left := by decide +kernel

private def box27686_17_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram887_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram887_right : Option (Grid 12) := box27686_17_gram887_rightRows.map Grid.ofRows
private theorem box27686_17_gram887_right_eq : splitChild? row27686Orientation.signs box27686_17_gram887_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram887_right := by decide +kernel

private def box27686_17_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram887_left.bind (run row27686Orientation.signs 22 0x849381939840403184a0217391434371403184903270983084a743a7a0738073a072607287a1a47143717031))).map Grid.toRows)
private def box27686_17_gram888_run0 : Option (Grid 12) := box27686_17_gram888_run0Rows.map Grid.ofRows
private theorem box27686_17_gram888_run0_eq : (box27686_17_gram887_left.bind (run row27686Orientation.signs 22 0x849381939840403184a0217391434371403184903270983084a743a7a0738073a072607287a1a47143717031)) = box27686_17_gram888_run0 := by decide +kernel

private theorem box27686_17_gram888_run : box27686_17_gram887_left.bind (run row27686Orientation.signs 22 0x849381939840403184a0217391434371403184903270983084a743a7a0738073a072607287a1a47143717031) = box27686_17_gram888_run0 :=
  box27686_17_gram888_run0_eq

private def box27686_17_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram888_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram888_left : Option (Grid 12) := box27686_17_gram888_leftRows.map Grid.ofRows
private theorem box27686_17_gram888_left_eq : splitChild? row27686Orientation.signs box27686_17_gram888_run0 0 0 1 10 (103422215487222) false = box27686_17_gram888_left := by decide +kernel

private def box27686_17_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram888_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram888_right : Option (Grid 12) := box27686_17_gram888_rightRows.map Grid.ofRows
private theorem box27686_17_gram888_right_eq : splitChild? row27686Orientation.signs box27686_17_gram888_run0 0 0 1 10 (103422215487222) true = box27686_17_gram888_right := by decide +kernel

private def box27686_17_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram888_left.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b18391737653637297315031b3989174978352737653637287a153419840819391738471547153719174a9839783a273a07380735073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_17_gram889_run0 : Option (Grid 12) := box27686_17_gram889_run0Rows.map Grid.ofRows
private theorem box27686_17_gram889_run0_eq : (box27686_17_gram888_left.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b18391737653637297315031b3989174978352737653637287a153419840819391738471547153719174a9839783a273a07380735073984387a175a184a1a471a371)) = box27686_17_gram889_run0 := by decide +kernel

private def box27686_17_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram889_run0.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b183))).map Grid.toRows)
private def box27686_17_gram889_run32 : Option (Grid 12) := box27686_17_gram889_run32Rows.map Grid.ofRows
private theorem box27686_17_gram889_run32_eq : (box27686_17_gram889_run0.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b183)) = box27686_17_gram889_run32 := by decide +kernel

private def box27686_17_gram889_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram889_run32.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783))).map Grid.toRows)
private def box27686_17_gram889_run64 : Option (Grid 12) := box27686_17_gram889_run64Rows.map Grid.ofRows
private theorem box27686_17_gram889_run64_eq : (box27686_17_gram889_run32.bind (run row27686Orientation.signs 32 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783)) = box27686_17_gram889_run64 := by decide +kernel

private def box27686_17_gram889_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram889_run64.bind (run row27686Orientation.signs 17 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1))).map Grid.toRows)
private def box27686_17_gram889_run96 : Option (Grid 12) := box27686_17_gram889_run96Rows.map Grid.ofRows
private theorem box27686_17_gram889_run96_eq : (box27686_17_gram889_run64.bind (run row27686Orientation.signs 17 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1)) = box27686_17_gram889_run96 := by decide +kernel

private theorem box27686_17_gram889_run : box27686_17_gram888_left.bind (run row27686Orientation.signs 113 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b18391737653637297315031b3989174978352737653637287a153419840819391738471547153719174a9839783a273a07380735073984387a175a184a1a471a371) = box27686_17_gram889_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b18391737653637297315031b3989174978352737653637287a153419840819391738471547153719174a9839783a273a07380735073984387a175a184a1a471a371 box27686_17_gram889_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b183 box27686_17_gram889_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783 box27686_17_gram889_run64_eq (box27686_17_gram889_run96_eq)))

def box27686_17_gram889 : Tree 12 := .close 113 0x719661a5a6957695967561757632965063b960a996b8b398a685a9749174978387a1957185719541854186218490984086a561a5a65376536352903152b6b597b297819391736372b7819571857184719541973192a08490b198b184a97491749783827380737653637287a1a081847190318490984081939173765363728471903184909840b1979174978380737653637287a1b78184719031b184b7938193b18391737653637297315031b3989174978352737653637287a153419840819391738471547153719174a9839783a273a07380735073984387a175a184a1a471a371
private theorem box27686_17_gram889_checked : box27686_17_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram889_run (by decide +kernel)

private def box27686_17_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram888_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_17_gram890_run0 : Option (Grid 12) := box27686_17_gram890_run0Rows.map Grid.ofRows
private theorem box27686_17_gram890_run0_eq : (box27686_17_gram888_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_17_gram890_run0 := by decide +kernel

private theorem box27686_17_gram890_run : box27686_17_gram888_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_17_gram890_run0 :=
  box27686_17_gram890_run0_eq

private def box27686_17_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram890_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram890_left : Option (Grid 12) := box27686_17_gram890_leftRows.map Grid.ofRows
private theorem box27686_17_gram890_left_eq : splitChild? row27686Orientation.signs box27686_17_gram890_run0 0 0 3 7 (81919266222924) false = box27686_17_gram890_left := by decide +kernel

private def box27686_17_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram890_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram890_right : Option (Grid 12) := box27686_17_gram890_rightRows.map Grid.ofRows
private theorem box27686_17_gram890_right_eq : splitChild? row27686Orientation.signs box27686_17_gram890_run0 0 0 3 7 (81919266222924) true = box27686_17_gram890_right := by decide +kernel

private def box27686_17_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram890_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857396718671957195417621984061a59783217380739753a65376539143635287a184719541854184a03270632043a7849381935273a07380739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram891_run0 : Option (Grid 12) := box27686_17_gram891_run0Rows.map Grid.ofRows
private theorem box27686_17_gram891_run0_eq : (box27686_17_gram890_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857396718671957195417621984061a59783217380739753a65376539143635287a184719541854184a03270632043a7849381935273a07380739143a072a3715371437170313270)) = box27686_17_gram891_run0 := by decide +kernel

private def box27686_17_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram891_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597838573967186719571))).map Grid.toRows)
private def box27686_17_gram891_run32 : Option (Grid 12) := box27686_17_gram891_run32Rows.map Grid.ofRows
private theorem box27686_17_gram891_run32_eq : (box27686_17_gram891_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597838573967186719571)) = box27686_17_gram891_run32 := by decide +kernel

private theorem box27686_17_gram891_run : box27686_17_gram890_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967586759783857396718671957195417621984061a59783217380739753a65376539143635287a184719541854184a03270632043a7849381935273a07380739143a072a3715371437170313270) = box27686_17_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967586759783857396718671957195417621984061a59783217380739753a65376539143635287a184719541854184a03270632043a7849381935273a07380739143a072a3715371437170313270 box27686_17_gram891_run0_eq (box27686_17_gram891_run32_eq)

def box27686_17_gram891 : Tree 12 := .close 42 0x86b996b898b6967586759783857396718671957195417621984061a59783217380739753a65376539143635287a184719541854184a03270632043a7849381935273a07380739143a072a3715371437170313270
private theorem box27686_17_gram891_checked : box27686_17_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram891_run (by decide +kernel)

private def box27686_17_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram890_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b88675617585738273807387a1967186717621984061a5849381939783217380739753a65376539143635287a184719541403184a03270632043a781935273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram892_run0 : Option (Grid 12) := box27686_17_gram892_run0Rows.map Grid.ofRows
private theorem box27686_17_gram892_run0_eq : (box27686_17_gram890_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b88675617585738273807387a1967186717621984061a5849381939783217380739753a65376539143635287a184719541403184a03270632043a781935273a07380739143a3715371437170313270)) = box27686_17_gram892_run0 := by decide +kernel

private def box27686_17_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram892_run0.bind (run row27686Orientation.signs 17 0x6082807260727681608186718261762186b996b88675617585738273807387a19671))).map Grid.toRows)
private def box27686_17_gram892_run32 : Option (Grid 12) := box27686_17_gram892_run32Rows.map Grid.ofRows
private theorem box27686_17_gram892_run32_eq : (box27686_17_gram892_run0.bind (run row27686Orientation.signs 17 0x6082807260727681608186718261762186b996b88675617585738273807387a19671)) = box27686_17_gram892_run32 := by decide +kernel

private theorem box27686_17_gram892_run : box27686_17_gram890_right.bind (run row27686Orientation.signs 49 0x6082807260727681608186718261762186b996b88675617585738273807387a1967186717621984061a5849381939783217380739753a65376539143635287a184719541403184a03270632043a781935273a07380739143a3715371437170313270) = box27686_17_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6082807260727681608186718261762186b996b88675617585738273807387a1967186717621984061a5849381939783217380739753a65376539143635287a184719541403184a03270632043a781935273a07380739143a3715371437170313270 box27686_17_gram892_run0_eq (box27686_17_gram892_run32_eq)

def box27686_17_gram892 : Tree 12 := .close 49 0x6082807260727681608186718261762186b996b88675617585738273807387a1967186717621984061a5849381939783217380739753a65376539143635287a184719541403184a03270632043a781935273a07380739143a3715371437170313270
private theorem box27686_17_gram892_checked : box27686_17_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram892_run (by decide +kernel)

def box27686_17_gram890 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (81919266222924) box27686_17_gram891 box27686_17_gram892
private theorem box27686_17_gram890_checked : box27686_17_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram890_run box27686_17_gram890_left_eq box27686_17_gram890_right_eq box27686_17_gram891_checked box27686_17_gram892_checked

def box27686_17_gram888 : Tree 12 := .split 22 0x849381939840403184a0217391434371403184903270983084a743a7a0738073a072607287a1a47143717031 1 10 (103422215487222) box27686_17_gram889 box27686_17_gram890
private theorem box27686_17_gram888_checked : box27686_17_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram888_run box27686_17_gram888_left_eq box27686_17_gram888_right_eq box27686_17_gram889_checked box27686_17_gram890_checked

private def box27686_17_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram887_right.bind (run row27686Orientation.signs 4 0x3270547176517031))).map Grid.toRows)
private def box27686_17_gram893_run0 : Option (Grid 12) := box27686_17_gram893_run0Rows.map Grid.ofRows
private theorem box27686_17_gram893_run0_eq : (box27686_17_gram887_right.bind (run row27686Orientation.signs 4 0x3270547176517031)) = box27686_17_gram893_run0 := by decide +kernel

private theorem box27686_17_gram893_run : box27686_17_gram887_right.bind (run row27686Orientation.signs 4 0x3270547176517031) = box27686_17_gram893_run0 :=
  box27686_17_gram893_run0_eq

private def box27686_17_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram893_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram893_left : Option (Grid 12) := box27686_17_gram893_leftRows.map Grid.ofRows
private theorem box27686_17_gram893_left_eq : splitChild? row27686Orientation.signs box27686_17_gram893_run0 0 0 1 10 (103422215487222) false = box27686_17_gram893_left := by decide +kernel

private def box27686_17_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram893_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram893_right : Option (Grid 12) := box27686_17_gram893_rightRows.map Grid.ofRows
private theorem box27686_17_gram893_right_eq : splitChild? row27686Orientation.signs box27686_17_gram893_run0 0 0 1 10 (103422215487222) true = box27686_17_gram893_right := by decide +kernel

private def box27686_17_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram893_left.bind (run row27686Orientation.signs 20 0x84a787a1817387a1954152738173914387a154715371632043a78173607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram894_run0 : Option (Grid 12) := box27686_17_gram894_run0Rows.map Grid.ofRows
private theorem box27686_17_gram894_run0_eq : (box27686_17_gram893_left.bind (run row27686Orientation.signs 20 0x84a787a1817387a1954152738173914387a154715371632043a78173607287a175a154a1a471a371)) = box27686_17_gram894_run0 := by decide +kernel

private theorem box27686_17_gram894_run : box27686_17_gram893_left.bind (run row27686Orientation.signs 20 0x84a787a1817387a1954152738173914387a154715371632043a78173607287a175a154a1a471a371) = box27686_17_gram894_run0 :=
  box27686_17_gram894_run0_eq

private def box27686_17_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram894_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram894_left : Option (Grid 12) := box27686_17_gram894_leftRows.map Grid.ofRows
private theorem box27686_17_gram894_left_eq : splitChild? row27686Orientation.signs box27686_17_gram894_run0 0 0 3 7 (81919266222924) false = box27686_17_gram894_left := by decide +kernel

private def box27686_17_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram894_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram894_right : Option (Grid 12) := box27686_17_gram894_rightRows.map Grid.ofRows
private theorem box27686_17_gram894_right_eq : splitChild? row27686Orientation.signs box27686_17_gram894_run0 0 0 3 7 (81919266222924) true = box27686_17_gram894_right := by decide +kernel

private def box27686_17_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram894_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617587a1967186717621984096b88675617597838573817321738073914387a184a18671405176213270983043a761a581732173807350739753a65376536352a371537170313270))).map Grid.toRows)
private def box27686_17_gram895_run0 : Option (Grid 12) := box27686_17_gram895_run0Rows.map Grid.ofRows
private theorem box27686_17_gram895_run0_eq : (box27686_17_gram894_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617587a1967186717621984096b88675617597838573817321738073914387a184a18671405176213270983043a761a581732173807350739753a65376536352a371537170313270)) = box27686_17_gram895_run0 := by decide +kernel

private def box27686_17_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram895_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b898b6617587a196718671))).map Grid.toRows)
private def box27686_17_gram895_run32 : Option (Grid 12) := box27686_17_gram895_run32Rows.map Grid.ofRows
private theorem box27686_17_gram895_run32_eq : (box27686_17_gram895_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b898b6617587a196718671)) = box27686_17_gram895_run32 := by decide +kernel

private theorem box27686_17_gram895_run : box27686_17_gram894_left.bind (run row27686Orientation.signs 42 0x70627681608186b996b898b6617587a1967186717621984096b88675617597838573817321738073914387a184a18671405176213270983043a761a581732173807350739753a65376536352a371537170313270) = box27686_17_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x70627681608186b996b898b6617587a1967186717621984096b88675617597838573817321738073914387a184a18671405176213270983043a761a581732173807350739753a65376536352a371537170313270 box27686_17_gram895_run0_eq (box27686_17_gram895_run32_eq)

def box27686_17_gram895 : Tree 12 := .close 42 0x70627681608186b996b898b6617587a1967186717621984096b88675617597838573817321738073914387a184a18671405176213270983043a761a581732173807350739753a65376536352a371537170313270
private theorem box27686_17_gram895_checked : box27686_17_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram895_run (by decide +kernel)

private def box27686_17_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram894_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675967186717621984096b861759783217384a18671405176213270983061a58173217380735073a65376536352a37170313270))).map Grid.toRows)
private def box27686_17_gram896_run0 : Option (Grid 12) := box27686_17_gram896_run0Rows.map Grid.ofRows
private theorem box27686_17_gram896_run0_eq : (box27686_17_gram894_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675967186717621984096b861759783217384a18671405176213270983061a58173217380735073a65376536352a37170313270)) = box27686_17_gram896_run0 := by decide +kernel

private theorem box27686_17_gram896_run : box27686_17_gram894_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675967186717621984096b861759783217384a18671405176213270983061a58173217380735073a65376536352a37170313270) = box27686_17_gram896_run0 :=
  box27686_17_gram896_run0_eq

def box27686_17_gram896 : Tree 12 := .close 29 0x86b996b898b69675967186717621984096b861759783217384a18671405176213270983061a58173217380735073a65376536352a37170313270
private theorem box27686_17_gram896_checked : box27686_17_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram894_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram896_run (by decide +kernel)

def box27686_17_gram894 : Tree 12 := .split 20 0x84a787a1817387a1954152738173914387a154715371632043a78173607287a175a154a1a471a371 3 7 (81919266222924) box27686_17_gram895 box27686_17_gram896
private theorem box27686_17_gram894_checked : box27686_17_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram893_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram894_run box27686_17_gram894_left_eq box27686_17_gram894_right_eq box27686_17_gram895_checked box27686_17_gram896_checked

private def box27686_17_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram893_right.bind (run row27686Orientation.signs 14 0x817387a1527381735371632087a3a273607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram897_run0 : Option (Grid 12) := box27686_17_gram897_run0Rows.map Grid.ofRows
private theorem box27686_17_gram897_run0_eq : (box27686_17_gram893_right.bind (run row27686Orientation.signs 14 0x817387a1527381735371632087a3a273607287a175a154a1a471a371)) = box27686_17_gram897_run0 := by decide +kernel

private theorem box27686_17_gram897_run : box27686_17_gram893_right.bind (run row27686Orientation.signs 14 0x817387a1527381735371632087a3a273607287a175a154a1a471a371) = box27686_17_gram897_run0 :=
  box27686_17_gram897_run0_eq

private def box27686_17_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram897_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram897_left : Option (Grid 12) := box27686_17_gram897_leftRows.map Grid.ofRows
private theorem box27686_17_gram897_left_eq : splitChild? row27686Orientation.signs box27686_17_gram897_run0 0 0 3 7 (81919266222924) false = box27686_17_gram897_left := by decide +kernel

private def box27686_17_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram897_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram897_right : Option (Grid 12) := box27686_17_gram897_rightRows.map Grid.ofRows
private theorem box27686_17_gram897_right_eq : splitChild? row27686Orientation.signs box27686_17_gram897_run0 0 0 3 7 (81919266222924) true = box27686_17_gram897_right := by decide +kernel

private def box27686_17_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram897_left.bind (run row27686Orientation.signs 32 0x96b898b6967597837681967186717621984096b86175817321738073975387a184a186719541762132a0984061a5a273817321738073a65376539143635287a184a1403132a084a743a7a27352738173a073a07287a1a371537170313270))).map Grid.toRows)
private def box27686_17_gram898_run0 : Option (Grid 12) := box27686_17_gram898_run0Rows.map Grid.ofRows
private theorem box27686_17_gram898_run0_eq : (box27686_17_gram897_left.bind (run row27686Orientation.signs 32 0x96b898b6967597837681967186717621984096b86175817321738073975387a184a186719541762132a0984061a5a273817321738073a65376539143635287a184a1403132a084a743a7a27352738173a073a07287a1a371537170313270)) = box27686_17_gram898_run0 := by decide +kernel

private def box27686_17_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram898_run0.bind (run row27686Orientation.signs 15 0x96b898b6967597837681967186717621984096b861758173217380739753))).map Grid.toRows)
private def box27686_17_gram898_run32 : Option (Grid 12) := box27686_17_gram898_run32Rows.map Grid.ofRows
private theorem box27686_17_gram898_run32_eq : (box27686_17_gram898_run0.bind (run row27686Orientation.signs 15 0x96b898b6967597837681967186717621984096b861758173217380739753)) = box27686_17_gram898_run32 := by decide +kernel

private theorem box27686_17_gram898_run : box27686_17_gram897_left.bind (run row27686Orientation.signs 47 0x96b898b6967597837681967186717621984096b86175817321738073975387a184a186719541762132a0984061a5a273817321738073a65376539143635287a184a1403132a084a743a7a27352738173a073a07287a1a371537170313270) = box27686_17_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b6967597837681967186717621984096b86175817321738073975387a184a186719541762132a0984061a5a273817321738073a65376539143635287a184a1403132a084a743a7a27352738173a073a07287a1a371537170313270 box27686_17_gram898_run0_eq (box27686_17_gram898_run32_eq)

def box27686_17_gram898 : Tree 12 := .close 47 0x96b898b6967597837681967186717621984096b86175817321738073975387a184a186719541762132a0984061a5a273817321738073a65376539143635287a184a1403132a084a743a7a27352738173a073a07287a1a371537170313270
private theorem box27686_17_gram898_checked : box27686_17_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram898_run (by decide +kernel)

private def box27686_17_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram897_right.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984096b8617597832173975387a184a186719541762132a0984061a5a27381732173807376539143a07287a184a14031a621327084a743a761a5a27381732173a073a653635287a1a371537170313270))).map Grid.toRows)
private def box27686_17_gram899_run0 : Option (Grid 12) := box27686_17_gram899_run0Rows.map Grid.ofRows
private theorem box27686_17_gram899_run0_eq : (box27686_17_gram897_right.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984096b8617597832173975387a184a186719541762132a0984061a5a27381732173807376539143a07287a184a14031a621327084a743a761a5a27381732173a073a653635287a1a371537170313270)) = box27686_17_gram899_run0 := by decide +kernel

private def box27686_17_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram899_run0.bind (run row27686Orientation.signs 13 0x96b898b6967586717621984096b8617597832173975387a184a1))).map Grid.toRows)
private def box27686_17_gram899_run32 : Option (Grid 12) := box27686_17_gram899_run32Rows.map Grid.ofRows
private theorem box27686_17_gram899_run32_eq : (box27686_17_gram899_run0.bind (run row27686Orientation.signs 13 0x96b898b6967586717621984096b8617597832173975387a184a1)) = box27686_17_gram899_run32 := by decide +kernel

private theorem box27686_17_gram899_run : box27686_17_gram897_right.bind (run row27686Orientation.signs 45 0x96b898b6967586717621984096b8617597832173975387a184a186719541762132a0984061a5a27381732173807376539143a07287a184a14031a621327084a743a761a5a27381732173a073a653635287a1a371537170313270) = box27686_17_gram899_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b6967586717621984096b8617597832173975387a184a186719541762132a0984061a5a27381732173807376539143a07287a184a14031a621327084a743a761a5a27381732173a073a653635287a1a371537170313270 box27686_17_gram899_run0_eq (box27686_17_gram899_run32_eq)

def box27686_17_gram899 : Tree 12 := .close 45 0x96b898b6967586717621984096b8617597832173975387a184a186719541762132a0984061a5a27381732173807376539143a07287a184a14031a621327084a743a761a5a27381732173a073a653635287a1a371537170313270
private theorem box27686_17_gram899_checked : box27686_17_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram897_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram899_run (by decide +kernel)

def box27686_17_gram897 : Tree 12 := .split 14 0x817387a1527381735371632087a3a273607287a175a154a1a471a371 3 7 (81919266222924) box27686_17_gram898 box27686_17_gram899
private theorem box27686_17_gram897_checked : box27686_17_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram897_run box27686_17_gram897_left_eq box27686_17_gram897_right_eq box27686_17_gram898_checked box27686_17_gram899_checked

def box27686_17_gram893 : Tree 12 := .split 4 0x3270547176517031 1 10 (103422215487222) box27686_17_gram894 box27686_17_gram897
private theorem box27686_17_gram893_checked : box27686_17_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram893_run box27686_17_gram893_left_eq box27686_17_gram893_right_eq box27686_17_gram894_checked box27686_17_gram897_checked

def box27686_17_gram887 : Tree 12 := .split 4 0x923087a3a3713270 1 7 (-34295154944767) box27686_17_gram888 box27686_17_gram893
theorem box27686_17_gram887_checked : box27686_17_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram877_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram887_run box27686_17_gram887_left_eq box27686_17_gram887_right_eq box27686_17_gram888_checked box27686_17_gram893_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
