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
private theorem box27686_26_gram2286_run : box27686_26_gram2260_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2260_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2260_right

private def box27686_26_gram2286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2260_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram2286_left : Option (Grid 12) := box27686_26_gram2286_leftRows.map Grid.ofRows
private theorem box27686_26_gram2286_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2260_right 0 0 1 7 (-95266550921493) false = box27686_26_gram2286_left := by decide +kernel

private def box27686_26_gram2286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2260_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram2286_right : Option (Grid 12) := box27686_26_gram2286_rightRows.map Grid.ofRows
private theorem box27686_26_gram2286_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2260_right 0 0 1 7 (-95266550921493) true = box27686_26_gram2286_right := by decide +kernel

private def box27686_26_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2286_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_26_gram2287_run0 : Option (Grid 12) := box27686_26_gram2287_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2287_run0_eq : (box27686_26_gram2286_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_26_gram2287_run0 := by decide +kernel

private theorem box27686_26_gram2287_run : box27686_26_gram2286_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_26_gram2287_run0 :=
  box27686_26_gram2287_run0_eq

def box27686_26_gram2287 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_26_gram2287_checked : box27686_26_gram2287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2286_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2287_run (by decide +kernel)

private def box27686_26_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2286_right.bind (run row27686Orientation.signs 2 0x75a19731))).map Grid.toRows)
private def box27686_26_gram2288_run0 : Option (Grid 12) := box27686_26_gram2288_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2288_run0_eq : (box27686_26_gram2286_right.bind (run row27686Orientation.signs 2 0x75a19731)) = box27686_26_gram2288_run0 := by decide +kernel

private theorem box27686_26_gram2288_run : box27686_26_gram2286_right.bind (run row27686Orientation.signs 2 0x75a19731) = box27686_26_gram2288_run0 :=
  box27686_26_gram2288_run0_eq

private def box27686_26_gram2288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2288_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram2288_left : Option (Grid 12) := box27686_26_gram2288_leftRows.map Grid.ofRows
private theorem box27686_26_gram2288_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2288_run0 0 0 3 7 (79065890324188) false = box27686_26_gram2288_left := by decide +kernel

private def box27686_26_gram2288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2288_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram2288_right : Option (Grid 12) := box27686_26_gram2288_rightRows.map Grid.ofRows
private theorem box27686_26_gram2288_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2288_run0 0 0 3 7 (79065890324188) true = box27686_26_gram2288_right := by decide +kernel

private theorem box27686_26_gram2289_run : box27686_26_gram2288_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2288_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2288_left

private def box27686_26_gram2289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2288_left 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2289_left : Option (Grid 12) := box27686_26_gram2289_leftRows.map Grid.ofRows
private theorem box27686_26_gram2289_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2288_left 0 0 1 10 (152183712950925) false = box27686_26_gram2289_left := by decide +kernel

private def box27686_26_gram2289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2288_left 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2289_right : Option (Grid 12) := box27686_26_gram2289_rightRows.map Grid.ofRows
private theorem box27686_26_gram2289_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2288_left 0 0 1 10 (152183712950925) true = box27686_26_gram2289_right := by decide +kernel

private def box27686_26_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2289_left.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_26_gram2290_run0 : Option (Grid 12) := box27686_26_gram2290_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2290_run0_eq : (box27686_26_gram2289_left.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_26_gram2290_run0 := by decide +kernel

private theorem box27686_26_gram2290_run : box27686_26_gram2289_left.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_26_gram2290_run0 :=
  box27686_26_gram2290_run0_eq

private def box27686_26_gram2290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2290_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2290_left : Option (Grid 12) := box27686_26_gram2290_leftRows.map Grid.ofRows
private theorem box27686_26_gram2290_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2290_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2290_left := by decide +kernel

private def box27686_26_gram2290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2290_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2290_right : Option (Grid 12) := box27686_26_gram2290_rightRows.map Grid.ofRows
private theorem box27686_26_gram2290_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2290_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2290_right := by decide +kernel

private def box27686_26_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2290_left.bind (run row27686Orientation.signs 32 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a35143513270a940984097402130632084a7a375607587a3527354715371a351a0517051503140313270a675a375807375a1a4716371537143713271705175317031))).map Grid.toRows)
private def box27686_26_gram2291_run0 : Option (Grid 12) := box27686_26_gram2291_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2291_run0_eq : (box27686_26_gram2290_left.bind (run row27686Orientation.signs 32 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a35143513270a940984097402130632084a7a375607587a3527354715371a351a0517051503140313270a675a375807375a1a4716371537143713271705175317031)) = box27686_26_gram2291_run0 := by decide +kernel

private def box27686_26_gram2291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2291_run0.bind (run row27686Orientation.signs 22 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a351))).map Grid.toRows)
private def box27686_26_gram2291_run32 : Option (Grid 12) := box27686_26_gram2291_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2291_run32_eq : (box27686_26_gram2291_run0.bind (run row27686Orientation.signs 22 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a351)) = box27686_26_gram2291_run32 := by decide +kernel

private theorem box27686_26_gram2291_run : box27686_26_gram2290_left.bind (run row27686Orientation.signs 54 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a35143513270a940984097402130632084a7a375607587a3527354715371a351a0517051503140313270a675a375807375a1a4716371537143713271705175317031) = box27686_26_gram2291_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a35143513270a940984097402130632084a7a375607587a3527354715371a351a0517051503140313270a675a375807375a1a4716371537143713271705175317031 box27686_26_gram2291_run0_eq (box27686_26_gram2291_run32_eq)

def box27686_26_gram2291 : Tree 12 := .close 54 0x98b696a36352a621862182a032a086b961a598a396a382a38193a9839873a27352738073a65391436352a35143513270a940984097402130632084a7a375607587a3527354715371a351a0517051503140313270a675a375807375a1a4716371537143713271705175317031
private theorem box27686_26_gram2291_checked : box27686_26_gram2291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2290_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2291_run (by decide +kernel)

private def box27686_26_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2290_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_26_gram2292_run0 : Option (Grid 12) := box27686_26_gram2292_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2292_run0_eq : (box27686_26_gram2290_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_26_gram2292_run0 := by decide +kernel

private theorem box27686_26_gram2292_run : box27686_26_gram2290_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_26_gram2292_run0 :=
  box27686_26_gram2292_run0_eq

private def box27686_26_gram2292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2292_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2292_left : Option (Grid 12) := box27686_26_gram2292_leftRows.map Grid.ofRows
private theorem box27686_26_gram2292_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2292_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2292_left := by decide +kernel

private def box27686_26_gram2292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2292_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2292_right : Option (Grid 12) := box27686_26_gram2292_rightRows.map Grid.ofRows
private theorem box27686_26_gram2292_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2292_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2292_right := by decide +kernel

private def box27686_26_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2292_left.bind (run row27686Orientation.signs 32 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621984061a58073a62184a761a58793a6536352984097408493a273827352732173807391439043543140313270984084a743a787a380736372a371537170313270))).map Grid.toRows)
private def box27686_26_gram2293_run0 : Option (Grid 12) := box27686_26_gram2293_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2293_run0_eq : (box27686_26_gram2292_left.bind (run row27686Orientation.signs 32 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621984061a58073a62184a761a58793a6536352984097408493a273827352732173807391439043543140313270984084a743a787a380736372a371537170313270)) = box27686_26_gram2293_run0 := by decide +kernel

private def box27686_26_gram2293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2293_run0.bind (run row27686Orientation.signs 32 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621))).map Grid.toRows)
private def box27686_26_gram2293_run32 : Option (Grid 12) := box27686_26_gram2293_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2293_run32_eq : (box27686_26_gram2293_run0.bind (run row27686Orientation.signs 32 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621)) = box27686_26_gram2293_run32 := by decide +kernel

private def box27686_26_gram2293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2293_run32.bind (run row27686Orientation.signs 14 0x86b963b996b8b39884a798b6819387328261862186b996b898b68193))).map Grid.toRows)
private def box27686_26_gram2293_run64 : Option (Grid 12) := box27686_26_gram2293_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2293_run64_eq : (box27686_26_gram2293_run32.bind (run row27686Orientation.signs 14 0x86b963b996b8b39884a798b6819387328261862186b996b898b68193)) = box27686_26_gram2293_run64 := by decide +kernel

private theorem box27686_26_gram2293_run : box27686_26_gram2292_left.bind (run row27686Orientation.signs 78 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621984061a58073a62184a761a58793a6536352984097408493a273827352732173807391439043543140313270984084a743a787a380736372a371537170313270) = box27686_26_gram2293_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621984061a58073a62184a761a58793a6536352984097408493a273827352732173807391439043543140313270984084a743a787a380736372a371537170313270 box27686_26_gram2293_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621 box27686_26_gram2293_run32_eq (box27686_26_gram2293_run64_eq))

private def box27686_26_gram2293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2293_run64 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2293_left : Option (Grid 12) := box27686_26_gram2293_leftRows.map Grid.ofRows
private theorem box27686_26_gram2293_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2293_run64 0 0 1 10 (146524557457807) false = box27686_26_gram2293_left := by decide +kernel

private def box27686_26_gram2293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2293_run64 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2293_right : Option (Grid 12) := box27686_26_gram2293_rightRows.map Grid.ofRows
private theorem box27686_26_gram2293_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2293_run64 0 0 1 10 (146524557457807) true = box27686_26_gram2293_right := by decide +kernel

private def box27686_26_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2293_left.bind (run row27686Orientation.signs 3 0xa2838261a341))).map Grid.toRows)
private def box27686_26_gram2294_run0 : Option (Grid 12) := box27686_26_gram2294_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2294_run0_eq : (box27686_26_gram2293_left.bind (run row27686Orientation.signs 3 0xa2838261a341)) = box27686_26_gram2294_run0 := by decide +kernel

private theorem box27686_26_gram2294_run : box27686_26_gram2293_left.bind (run row27686Orientation.signs 3 0xa2838261a341) = box27686_26_gram2294_run0 :=
  box27686_26_gram2294_run0_eq

def box27686_26_gram2294 : Tree 12 := .close 3 0xa2838261a341
private theorem box27686_26_gram2294_checked : box27686_26_gram2294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2293_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2294_run (by decide +kernel)

private def box27686_26_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2293_right.bind (run row27686Orientation.signs 9 0x635464939683637254a176816481a4716471))).map Grid.toRows)
private def box27686_26_gram2295_run0 : Option (Grid 12) := box27686_26_gram2295_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2295_run0_eq : (box27686_26_gram2293_right.bind (run row27686Orientation.signs 9 0x635464939683637254a176816481a4716471)) = box27686_26_gram2295_run0 := by decide +kernel

private theorem box27686_26_gram2295_run : box27686_26_gram2293_right.bind (run row27686Orientation.signs 9 0x635464939683637254a176816481a4716471) = box27686_26_gram2295_run0 :=
  box27686_26_gram2295_run0_eq

def box27686_26_gram2295 : Tree 12 := .close 9 0x635464939683637254a176816481a4716471
private theorem box27686_26_gram2295_checked : box27686_26_gram2295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2293_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2295_run (by decide +kernel)

def box27686_26_gram2293 : Tree 12 := .split 78 0x86b963b996b8b39884a798b6819387328261862186b996b898b681939873873296718261862186b998b661a581939671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a5a62161a58193a621984061a58073a62184a761a58793a6536352984097408493a273827352732173807391439043543140313270984084a743a787a380736372a371537170313270 1 10 (146524557457807) box27686_26_gram2294 box27686_26_gram2295
private theorem box27686_26_gram2293_checked : box27686_26_gram2293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2292_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2293_run box27686_26_gram2293_left_eq box27686_26_gram2293_right_eq box27686_26_gram2294_checked box27686_26_gram2295_checked

private def box27686_26_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2292_right.bind (run row27686Orientation.signs 32 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a5849382738073a45154314031a621984084a743a761a587a3a27321738073a6536352a451a351a05154315031327043a752736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_26_gram2296_run0 : Option (Grid 12) := box27686_26_gram2296_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2296_run0_eq : (box27686_26_gram2292_right.bind (run row27686Orientation.signs 32 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a5849382738073a45154314031a621984084a743a761a587a3a27321738073a6536352a451a351a05154315031327043a752736372a371537132717051753170313270)) = box27686_26_gram2296_run0 := by decide +kernel

private def box27686_26_gram2296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2296_run0.bind (run row27686Orientation.signs 32 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a58493))).map Grid.toRows)
private def box27686_26_gram2296_run32 : Option (Grid 12) := box27686_26_gram2296_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2296_run32_eq : (box27686_26_gram2296_run0.bind (run row27686Orientation.signs 32 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a58493)) = box27686_26_gram2296_run32 := by decide +kernel

private def box27686_26_gram2296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2296_run32.bind (run row27686Orientation.signs 10 0x8621218086b980a996b898b68193967182618621))).map Grid.toRows)
private def box27686_26_gram2296_run64 : Option (Grid 12) := box27686_26_gram2296_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2296_run64_eq : (box27686_26_gram2296_run32.bind (run row27686Orientation.signs 10 0x8621218086b980a996b898b68193967182618621)) = box27686_26_gram2296_run64 := by decide +kernel

private theorem box27686_26_gram2296_run : box27686_26_gram2292_right.bind (run row27686Orientation.signs 74 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a5849382738073a45154314031a621984084a743a761a587a3a27321738073a6536352a451a351a05154315031327043a752736372a371537132717051753170313270) = box27686_26_gram2296_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a5849382738073a45154314031a621984084a743a761a587a3a27321738073a6536352a451a351a05154315031327043a752736372a371537132717051753170313270 box27686_26_gram2296_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a58493 box27686_26_gram2296_run32_eq (box27686_26_gram2296_run64_eq))

def box27686_26_gram2296 : Tree 12 := .close 74 0x8621218086b980a996b898b68193967182618621762186b996b898b661a591439671a62186217621a94086b943a761a5819398739671a451a62176219840974061a59143904354314031a62184a043a761a5849382738073a45154314031a621984084a743a761a587a3a27321738073a6536352a451a351a05154315031327043a752736372a371537132717051753170313270
private theorem box27686_26_gram2296_checked : box27686_26_gram2296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2292_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2296_run (by decide +kernel)

def box27686_26_gram2292 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (73170009526101) box27686_26_gram2293 box27686_26_gram2296
private theorem box27686_26_gram2292_checked : box27686_26_gram2292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2290_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2292_run box27686_26_gram2292_left_eq box27686_26_gram2292_right_eq box27686_26_gram2293_checked box27686_26_gram2296_checked

def box27686_26_gram2290 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84002507784966) box27686_26_gram2291 box27686_26_gram2292
private theorem box27686_26_gram2290_checked : box27686_26_gram2290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2289_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2290_run box27686_26_gram2290_left_eq box27686_26_gram2290_right_eq box27686_26_gram2291_checked box27686_26_gram2292_checked

private def box27686_26_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2289_right.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_26_gram2297_run0 : Option (Grid 12) := box27686_26_gram2297_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2297_run0_eq : (box27686_26_gram2289_right.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_26_gram2297_run0 := by decide +kernel

private theorem box27686_26_gram2297_run : box27686_26_gram2289_right.bind (run row27686Orientation.signs 2 0x50737051) = box27686_26_gram2297_run0 :=
  box27686_26_gram2297_run0_eq

private def box27686_26_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2297_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2297_left : Option (Grid 12) := box27686_26_gram2297_leftRows.map Grid.ofRows
private theorem box27686_26_gram2297_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2297_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2297_left := by decide +kernel

private def box27686_26_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2297_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2297_right : Option (Grid 12) := box27686_26_gram2297_rightRows.map Grid.ofRows
private theorem box27686_26_gram2297_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2297_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2297_right := by decide +kernel

private def box27686_26_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2297_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_26_gram2298_run0 : Option (Grid 12) := box27686_26_gram2298_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2298_run0_eq : (box27686_26_gram2297_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_26_gram2298_run0 := by decide +kernel

private theorem box27686_26_gram2298_run : box27686_26_gram2297_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_26_gram2298_run0 :=
  box27686_26_gram2298_run0_eq

def box27686_26_gram2298 : Tree 12 := .close 2 0x71a57531
private theorem box27686_26_gram2298_checked : box27686_26_gram2298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2297_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2298_run (by decide +kernel)

private def box27686_26_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2297_right.bind (run row27686Orientation.signs 32 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a6536352a27352732173637232a032a7a273765391436372a351a0515031403132705371a45170515431503143a7a67575a1a471a37153717031))).map Grid.toRows)
private def box27686_26_gram2299_run0 : Option (Grid 12) := box27686_26_gram2299_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2299_run0_eq : (box27686_26_gram2297_right.bind (run row27686Orientation.signs 32 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a6536352a27352732173637232a032a7a273765391436372a351a0515031403132705371a45170515431503143a7a67575a1a471a37153717031)) = box27686_26_gram2299_run0 := by decide +kernel

private def box27686_26_gram2299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2299_run0.bind (run row27686Orientation.signs 12 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173))).map Grid.toRows)
private def box27686_26_gram2299_run32 : Option (Grid 12) := box27686_26_gram2299_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2299_run32_eq : (box27686_26_gram2299_run0.bind (run row27686Orientation.signs 12 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173)) = box27686_26_gram2299_run32 := by decide +kernel

private theorem box27686_26_gram2299_run : box27686_26_gram2297_right.bind (run row27686Orientation.signs 44 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a6536352a27352732173637232a032a7a273765391436372a351a0515031403132705371a45170515431503143a7a67575a1a471a37153717031) = box27686_26_gram2299_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a6536352a27352732173637232a032a7a273765391436372a351a0515031403132705371a45170515431503143a7a67575a1a471a37153717031 box27686_26_gram2299_run0_eq (box27686_26_gram2299_run32_eq)

private def box27686_26_gram2299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2299_run32 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2299_left : Option (Grid 12) := box27686_26_gram2299_leftRows.map Grid.ofRows
private theorem box27686_26_gram2299_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2299_run32 0 0 3 7 (73170009526101) false = box27686_26_gram2299_left := by decide +kernel

private def box27686_26_gram2299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2299_run32 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2299_right : Option (Grid 12) := box27686_26_gram2299_rightRows.map Grid.ofRows
private theorem box27686_26_gram2299_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2299_run32 0 0 3 7 (73170009526101) true = box27686_26_gram2299_right := by decide +kernel

private def box27686_26_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2299_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a381939873a27382732173914390439671a451a35154314031a621762132709840974084a743a761a587a3a273217380739143904387a1537143717031a6213270))).map Grid.toRows)
private def box27686_26_gram2300_run0 : Option (Grid 12) := box27686_26_gram2300_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2300_run0_eq : (box27686_26_gram2299_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a381939873a27382732173914390439671a451a35154314031a621762132709840974084a743a761a587a3a273217380739143904387a1537143717031a6213270)) = box27686_26_gram2300_run0 := by decide +kernel

private def box27686_26_gram2300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2300_run0.bind (run row27686Orientation.signs 19 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a3))).map Grid.toRows)
private def box27686_26_gram2300_run32 : Option (Grid 12) := box27686_26_gram2300_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2300_run32_eq : (box27686_26_gram2300_run0.bind (run row27686Orientation.signs 19 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a3)) = box27686_26_gram2300_run32 := by decide +kernel

private theorem box27686_26_gram2300_run : box27686_26_gram2299_left.bind (run row27686Orientation.signs 51 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a381939873a27382732173914390439671a451a35154314031a621762132709840974084a743a761a587a3a273217380739143904387a1537143717031a6213270) = box27686_26_gram2300_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a381939873a27382732173914390439671a451a35154314031a621762132709840974084a743a761a587a3a273217380739143904387a1537143717031a6213270 box27686_26_gram2300_run0_eq (box27686_26_gram2300_run32_eq)

def box27686_26_gram2300 : Tree 12 := .close 51 0x8162826186b996b898b661a581939873827391439671a62186217621974086b943a761a587a381939873a27382732173914390439671a451a35154314031a621762132709840974084a743a761a587a3a273217380739143904387a1537143717031a6213270
private theorem box27686_26_gram2300_checked : box27686_26_gram2300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2299_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2300_run (by decide +kernel)

private def box27686_26_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2299_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a5967587a38193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3a2738073547153713271705175317031))).map Grid.toRows)
private def box27686_26_gram2301_run0 : Option (Grid 12) := box27686_26_gram2301_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2301_run0_eq : (box27686_26_gram2299_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a5967587a38193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3a2738073547153713271705175317031)) = box27686_26_gram2301_run0 := by decide +kernel

private def box27686_26_gram2301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2301_run0.bind (run row27686Orientation.signs 8 0x96b898b6987396718621762197402130))).map Grid.toRows)
private def box27686_26_gram2301_run32 : Option (Grid 12) := box27686_26_gram2301_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2301_run32_eq : (box27686_26_gram2301_run0.bind (run row27686Orientation.signs 8 0x96b898b6987396718621762197402130)) = box27686_26_gram2301_run32 := by decide +kernel

private theorem box27686_26_gram2301_run : box27686_26_gram2299_right.bind (run row27686Orientation.signs 40 0x96b898b698739671862176219740213086b932a761a5967587a38193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3a2738073547153713271705175317031) = box27686_26_gram2301_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b698739671862176219740213086b932a761a5967587a38193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3a2738073547153713271705175317031 box27686_26_gram2301_run0_eq (box27686_26_gram2301_run32_eq)

def box27686_26_gram2301 : Tree 12 := .close 40 0x96b898b698739671862176219740213086b932a761a5967587a38193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3a2738073547153713271705175317031
private theorem box27686_26_gram2301_checked : box27686_26_gram2301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2299_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2301_run (by decide +kernel)

def box27686_26_gram2299 : Tree 12 := .split 44 0x61a5a273a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a6536352a27352732173637232a032a7a273765391436372a351a0515031403132705371a45170515431503143a7a67575a1a471a37153717031 3 7 (73170009526101) box27686_26_gram2300 box27686_26_gram2301
private theorem box27686_26_gram2299_checked : box27686_26_gram2299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2297_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2299_run box27686_26_gram2299_left_eq box27686_26_gram2299_right_eq box27686_26_gram2300_checked box27686_26_gram2301_checked

def box27686_26_gram2297 : Tree 12 := .split 2 0x50737051 1 7 (-84002507784966) box27686_26_gram2298 box27686_26_gram2299
private theorem box27686_26_gram2297_checked : box27686_26_gram2297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2289_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2297_run box27686_26_gram2297_left_eq box27686_26_gram2297_right_eq box27686_26_gram2298_checked box27686_26_gram2299_checked

def box27686_26_gram2289 : Tree 12 := .split 0 0x0 1 10 (152183712950925) box27686_26_gram2290 box27686_26_gram2297
private theorem box27686_26_gram2289_checked : box27686_26_gram2289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2288_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2289_run box27686_26_gram2289_left_eq box27686_26_gram2289_right_eq box27686_26_gram2290_checked box27686_26_gram2297_checked

private def box27686_26_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2288_right.bind (run row27686Orientation.signs 4 0x5073537132717531))).map Grid.toRows)
private def box27686_26_gram2302_run0 : Option (Grid 12) := box27686_26_gram2302_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2302_run0_eq : (box27686_26_gram2288_right.bind (run row27686Orientation.signs 4 0x5073537132717531)) = box27686_26_gram2302_run0 := by decide +kernel

private theorem box27686_26_gram2302_run : box27686_26_gram2288_right.bind (run row27686Orientation.signs 4 0x5073537132717531) = box27686_26_gram2302_run0 :=
  box27686_26_gram2302_run0_eq

private def box27686_26_gram2302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2302_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2302_left : Option (Grid 12) := box27686_26_gram2302_leftRows.map Grid.ofRows
private theorem box27686_26_gram2302_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2302_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2302_left := by decide +kernel

private def box27686_26_gram2302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2302_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2302_right : Option (Grid 12) := box27686_26_gram2302_rightRows.map Grid.ofRows
private theorem box27686_26_gram2302_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2302_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2302_right := by decide +kernel

private def box27686_26_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2302_left.bind (run row27686Orientation.signs 31 0xa2737653637232a0a27332a0a27332a0a27332a0a27332a0a273a451a351a0515431503143a7a3755371a451a3515341543143a775a154a182a1a471a351))).map Grid.toRows)
private def box27686_26_gram2303_run0 : Option (Grid 12) := box27686_26_gram2303_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2303_run0_eq : (box27686_26_gram2302_left.bind (run row27686Orientation.signs 31 0xa2737653637232a0a27332a0a27332a0a27332a0a27332a0a273a451a351a0515431503143a7a3755371a451a3515341543143a775a154a182a1a471a351)) = box27686_26_gram2303_run0 := by decide +kernel

private theorem box27686_26_gram2303_run : box27686_26_gram2302_left.bind (run row27686Orientation.signs 31 0xa2737653637232a0a27332a0a27332a0a27332a0a27332a0a273a451a351a0515431503143a7a3755371a451a3515341543143a775a154a182a1a471a351) = box27686_26_gram2303_run0 :=
  box27686_26_gram2303_run0_eq

private def box27686_26_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2303_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2303_left : Option (Grid 12) := box27686_26_gram2303_leftRows.map Grid.ofRows
private theorem box27686_26_gram2303_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2303_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2303_left := by decide +kernel

private def box27686_26_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2303_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2303_right : Option (Grid 12) := box27686_26_gram2303_rightRows.map Grid.ofRows
private theorem box27686_26_gram2303_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2303_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2303_right := by decide +kernel

private def box27686_26_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2303_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_26_gram2304_run0 : Option (Grid 12) := box27686_26_gram2304_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2304_run0_eq : (box27686_26_gram2303_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_26_gram2304_run0 := by decide +kernel

private theorem box27686_26_gram2304_run : box27686_26_gram2303_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_26_gram2304_run0 :=
  box27686_26_gram2304_run0_eq

def box27686_26_gram2304 : Tree 12 := .close 2 0xa7517531
private theorem box27686_26_gram2304_checked : box27686_26_gram2304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2303_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2304_run (by decide +kernel)

private def box27686_26_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2303_right.bind (run row27686Orientation.signs 32 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a0515431503140317621327098409740213084a743a761a5a37587a3a653765391439043635254715371a451a351705154314031327043a7a37552738073637275a1a47153717051703132a0))).map Grid.toRows)
private def box27686_26_gram2305_run0 : Option (Grid 12) := box27686_26_gram2305_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2305_run0_eq : (box27686_26_gram2303_right.bind (run row27686Orientation.signs 32 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a0515431503140317621327098409740213084a743a761a5a37587a3a653765391439043635254715371a451a351705154314031327043a7a37552738073637275a1a47153717051703132a0)) = box27686_26_gram2305_run0 := by decide +kernel

private def box27686_26_gram2305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2305_run0.bind (run row27686Orientation.signs 32 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a05154315031403176213270))).map Grid.toRows)
private def box27686_26_gram2305_run32 : Option (Grid 12) := box27686_26_gram2305_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2305_run32_eq : (box27686_26_gram2305_run0.bind (run row27686Orientation.signs 32 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a05154315031403176213270)) = box27686_26_gram2305_run32 := by decide +kernel

private def box27686_26_gram2305_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2305_run32.bind (run row27686Orientation.signs 8 0x409898b6967597548073984395439043))).map Grid.toRows)
private def box27686_26_gram2305_run64 : Option (Grid 12) := box27686_26_gram2305_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2305_run64_eq : (box27686_26_gram2305_run32.bind (run row27686Orientation.signs 8 0x409898b6967597548073984395439043)) = box27686_26_gram2305_run64 := by decide +kernel

private theorem box27686_26_gram2305_run : box27686_26_gram2303_right.bind (run row27686Orientation.signs 72 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a0515431503140317621327098409740213084a743a761a5a37587a3a653765391439043635254715371a451a351705154314031327043a7a37552738073637275a1a47153717051703132a0) = box27686_26_gram2305_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a0515431503140317621327098409740213084a743a761a5a37587a3a653765391439043635254715371a451a351705154314031327043a7a37552738073637275a1a47153717051703132a0 box27686_26_gram2305_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a05154315031403176213270 box27686_26_gram2305_run32_eq (box27686_26_gram2305_run64_eq))

def box27686_26_gram2305 : Tree 12 := .close 72 0x409898b696759754807398439543904380a29571826140318621762184a082a09740213086b943a796756175975487a38193a273807398439543914390439571a3514351a0515431503140317621327098409740213084a743a761a5a37587a3a653765391439043635254715371a451a351705154314031327043a7a37552738073637275a1a47153717051703132a0
private theorem box27686_26_gram2305_checked : box27686_26_gram2305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2303_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2305_run (by decide +kernel)

def box27686_26_gram2303 : Tree 12 := .split 31 0xa2737653637232a0a27332a0a27332a0a27332a0a27332a0a273a451a351a0515431503143a7a3755371a451a3515341543143a775a154a182a1a471a351 1 7 (-84002507784966) box27686_26_gram2304 box27686_26_gram2305
private theorem box27686_26_gram2303_checked : box27686_26_gram2303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2302_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2303_run box27686_26_gram2303_left_eq box27686_26_gram2303_right_eq box27686_26_gram2304_checked box27686_26_gram2305_checked

private def box27686_26_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2302_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_26_gram2306_run0 : Option (Grid 12) := box27686_26_gram2306_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2306_run0_eq : (box27686_26_gram2302_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_26_gram2306_run0 := by decide +kernel

private theorem box27686_26_gram2306_run : box27686_26_gram2302_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_26_gram2306_run0 :=
  box27686_26_gram2306_run0_eq

def box27686_26_gram2306 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_26_gram2306_checked : box27686_26_gram2306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2302_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2306_run (by decide +kernel)

def box27686_26_gram2302 : Tree 12 := .split 4 0x5073537132717531 1 10 (152183712950925) box27686_26_gram2303 box27686_26_gram2306
private theorem box27686_26_gram2302_checked : box27686_26_gram2302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2288_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2302_run box27686_26_gram2302_left_eq box27686_26_gram2302_right_eq box27686_26_gram2303_checked box27686_26_gram2306_checked

def box27686_26_gram2288 : Tree 12 := .split 2 0x75a19731 3 7 (79065890324188) box27686_26_gram2289 box27686_26_gram2302
private theorem box27686_26_gram2288_checked : box27686_26_gram2288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2286_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2288_run box27686_26_gram2288_left_eq box27686_26_gram2288_right_eq box27686_26_gram2289_checked box27686_26_gram2302_checked

def box27686_26_gram2286 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram2287 box27686_26_gram2288
theorem box27686_26_gram2286_checked : box27686_26_gram2286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2260_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2286_run box27686_26_gram2286_left_eq box27686_26_gram2286_right_eq box27686_26_gram2287_checked box27686_26_gram2288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
