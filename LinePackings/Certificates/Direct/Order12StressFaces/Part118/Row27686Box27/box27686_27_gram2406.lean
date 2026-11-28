module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2406_run : box27686_27_gram2380_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2380_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2380_right

private def box27686_27_gram2406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2380_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram2406_left : Option (Grid 12) := box27686_27_gram2406_leftRows.map Grid.ofRows
private theorem box27686_27_gram2406_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2380_right 0 0 1 7 (-95348848973888) false = box27686_27_gram2406_left := by decide +kernel

private def box27686_27_gram2406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2380_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram2406_right : Option (Grid 12) := box27686_27_gram2406_rightRows.map Grid.ofRows
private theorem box27686_27_gram2406_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2380_right 0 0 1 7 (-95348848973888) true = box27686_27_gram2406_right := by decide +kernel

private def box27686_27_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2406_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_27_gram2407_run0 : Option (Grid 12) := box27686_27_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2407_run0_eq : (box27686_27_gram2406_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_27_gram2407_run0 := by decide +kernel

private theorem box27686_27_gram2407_run : box27686_27_gram2406_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_27_gram2407_run0 :=
  box27686_27_gram2407_run0_eq

def box27686_27_gram2407 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_27_gram2407_checked : box27686_27_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2406_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2407_run (by decide +kernel)

private def box27686_27_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2406_right.bind (run row27686Orientation.signs 2 0x75a19731))).map Grid.toRows)
private def box27686_27_gram2408_run0 : Option (Grid 12) := box27686_27_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2408_run0_eq : (box27686_27_gram2406_right.bind (run row27686Orientation.signs 2 0x75a19731)) = box27686_27_gram2408_run0 := by decide +kernel

private theorem box27686_27_gram2408_run : box27686_27_gram2406_right.bind (run row27686Orientation.signs 2 0x75a19731) = box27686_27_gram2408_run0 :=
  box27686_27_gram2408_run0_eq

private def box27686_27_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2408_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram2408_left : Option (Grid 12) := box27686_27_gram2408_leftRows.map Grid.ofRows
private theorem box27686_27_gram2408_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2408_run0 0 0 3 7 (79414942789378) false = box27686_27_gram2408_left := by decide +kernel

private def box27686_27_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2408_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram2408_right : Option (Grid 12) := box27686_27_gram2408_rightRows.map Grid.ofRows
private theorem box27686_27_gram2408_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2408_run0 0 0 3 7 (79414942789378) true = box27686_27_gram2408_right := by decide +kernel

private theorem box27686_27_gram2409_run : box27686_27_gram2408_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2408_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2408_left

private def box27686_27_gram2409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2408_left 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2409_left : Option (Grid 12) := box27686_27_gram2409_leftRows.map Grid.ofRows
private theorem box27686_27_gram2409_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2408_left 0 0 1 10 (152481891742644) false = box27686_27_gram2409_left := by decide +kernel

private def box27686_27_gram2409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2408_left 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2409_right : Option (Grid 12) := box27686_27_gram2409_rightRows.map Grid.ofRows
private theorem box27686_27_gram2409_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2408_left 0 0 1 10 (152481891742644) true = box27686_27_gram2409_right := by decide +kernel

private def box27686_27_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2409_left.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_27_gram2410_run0 : Option (Grid 12) := box27686_27_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2410_run0_eq : (box27686_27_gram2409_left.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_27_gram2410_run0 := by decide +kernel

private theorem box27686_27_gram2410_run : box27686_27_gram2409_left.bind (run row27686Orientation.signs 2 0x50737051) = box27686_27_gram2410_run0 :=
  box27686_27_gram2410_run0_eq

private def box27686_27_gram2410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2410_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2410_left : Option (Grid 12) := box27686_27_gram2410_leftRows.map Grid.ofRows
private theorem box27686_27_gram2410_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2410_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2410_left := by decide +kernel

private def box27686_27_gram2410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2410_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2410_right : Option (Grid 12) := box27686_27_gram2410_rightRows.map Grid.ofRows
private theorem box27686_27_gram2410_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2410_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2410_right := by decide +kernel

private def box27686_27_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2410_left.bind (run row27686Orientation.signs 32 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270a940984097402130632084a743a7a375607587a380a352735371a451a0517051a3415431503140313270a675a37575a1a4716371537143713271705175317031))).map Grid.toRows)
private def box27686_27_gram2411_run0 : Option (Grid 12) := box27686_27_gram2411_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2411_run0_eq : (box27686_27_gram2410_left.bind (run row27686Orientation.signs 32 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270a940984097402130632084a743a7a375607587a380a352735371a451a0517051a3415431503140313270a675a37575a1a4716371537143713271705175317031)) = box27686_27_gram2411_run0 := by decide +kernel

private def box27686_27_gram2411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2411_run0.bind (run row27686Orientation.signs 25 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270))).map Grid.toRows)
private def box27686_27_gram2411_run32 : Option (Grid 12) := box27686_27_gram2411_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2411_run32_eq : (box27686_27_gram2411_run0.bind (run row27686Orientation.signs 25 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270)) = box27686_27_gram2411_run32 := by decide +kernel

private theorem box27686_27_gram2411_run : box27686_27_gram2410_left.bind (run row27686Orientation.signs 57 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270a940984097402130632084a743a7a375607587a380a352735371a451a0517051a3415431503140313270a675a37575a1a4716371537143713271705175317031) = box27686_27_gram2411_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270a940984097402130632084a743a7a375607587a380a352735371a451a0517051a3415431503140313270a675a37575a1a4716371537143713271705175317031 box27686_27_gram2411_run0_eq (box27686_27_gram2411_run32_eq)

def box27686_27_gram2411 : Tree 12 := .close 57 0x98b698a396a36352a621862132a0a94086b961a598a396a382a390a38193a9839873a27382735273a65391436352a3513270a940984097402130632084a743a7a375607587a380a352735371a451a0517051a3415431503140313270a675a37575a1a4716371537143713271705175317031
private theorem box27686_27_gram2411_checked : box27686_27_gram2411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2410_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2411_run (by decide +kernel)

private def box27686_27_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2410_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_27_gram2412_run0 : Option (Grid 12) := box27686_27_gram2412_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2412_run0_eq : (box27686_27_gram2410_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_27_gram2412_run0 := by decide +kernel

private theorem box27686_27_gram2412_run : box27686_27_gram2410_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_27_gram2412_run0 :=
  box27686_27_gram2412_run0_eq

private def box27686_27_gram2412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2412_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2412_left : Option (Grid 12) := box27686_27_gram2412_leftRows.map Grid.ofRows
private theorem box27686_27_gram2412_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2412_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2412_left := by decide +kernel

private def box27686_27_gram2412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2412_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2412_right : Option (Grid 12) := box27686_27_gram2412_rightRows.map Grid.ofRows
private theorem box27686_27_gram2412_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2412_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2412_right := by decide +kernel

private def box27686_27_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2412_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58193a6536352984097408493a273827352732173807391439043503140313270984084a743a787a380736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2413_run0 : Option (Grid 12) := box27686_27_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2413_run0_eq : (box27686_27_gram2412_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58193a6536352984097408493a273827352732173807391439043503140313270984084a743a787a380736372a371537170313270)) = box27686_27_gram2413_run0 := by decide +kernel

private def box27686_27_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2413_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_27_gram2413_run32 : Option (Grid 12) := box27686_27_gram2413_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2413_run32_eq : (box27686_27_gram2413_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a62161a5a62161a5)) = box27686_27_gram2413_run32 := by decide +kernel

private theorem box27686_27_gram2413_run : box27686_27_gram2412_left.bind (run row27686Orientation.signs 41 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58193a6536352984097408493a273827352732173807391439043503140313270984084a743a787a380736372a371537170313270) = box27686_27_gram2413_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58193a6536352984097408493a273827352732173807391439043503140313270984084a743a787a380736372a371537170313270 box27686_27_gram2413_run0_eq (box27686_27_gram2413_run32_eq)

private def box27686_27_gram2413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2413_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2413_left : Option (Grid 12) := box27686_27_gram2413_leftRows.map Grid.ofRows
private theorem box27686_27_gram2413_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2413_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2413_left := by decide +kernel

private def box27686_27_gram2413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2413_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2413_right : Option (Grid 12) := box27686_27_gram2413_rightRows.map Grid.ofRows
private theorem box27686_27_gram2413_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2413_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2413_right := by decide +kernel

private def box27686_27_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2413_left.bind (run row27686Orientation.signs 32 0x409884a798b687a39873807380a2873296718261a34140318621762182a021a0974086b943a787a381939873a27380739143904396717051a34143a761a587a375a1a471a371a051a6217621))).map Grid.toRows)
private def box27686_27_gram2414_run0 : Option (Grid 12) := box27686_27_gram2414_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2414_run0_eq : (box27686_27_gram2413_left.bind (run row27686Orientation.signs 32 0x409884a798b687a39873807380a2873296718261a34140318621762182a021a0974086b943a787a381939873a27380739143904396717051a34143a761a587a375a1a471a371a051a6217621)) = box27686_27_gram2414_run0 := by decide +kernel

private def box27686_27_gram2414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2414_run0.bind (run row27686Orientation.signs 6 0x409884a798b687a398738073))).map Grid.toRows)
private def box27686_27_gram2414_run32 : Option (Grid 12) := box27686_27_gram2414_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2414_run32_eq : (box27686_27_gram2414_run0.bind (run row27686Orientation.signs 6 0x409884a798b687a398738073)) = box27686_27_gram2414_run32 := by decide +kernel

private theorem box27686_27_gram2414_run : box27686_27_gram2413_left.bind (run row27686Orientation.signs 38 0x409884a798b687a39873807380a2873296718261a34140318621762182a021a0974086b943a787a381939873a27380739143904396717051a34143a761a587a375a1a471a371a051a6217621) = box27686_27_gram2414_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409884a798b687a39873807380a2873296718261a34140318621762182a021a0974086b943a787a381939873a27380739143904396717051a34143a761a587a375a1a471a371a051a6217621 box27686_27_gram2414_run0_eq (box27686_27_gram2414_run32_eq)

def box27686_27_gram2414 : Tree 12 := .close 38 0x409884a798b687a39873807380a2873296718261a34140318621762182a021a0974086b943a787a381939873a27380739143904396717051a34143a761a587a375a1a471a371a051a6217621
private theorem box27686_27_gram2414_checked : box27686_27_gram2414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2413_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2414_run (by decide +kernel)

private def box27686_27_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2413_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a381939873a2738273a073914390439671a4517051a34154314031a6218621762132a021a0984086b984a743a761a587a3a27375a19671a471a371a051a6217621))).map Grid.toRows)
private def box27686_27_gram2415_run0 : Option (Grid 12) := box27686_27_gram2415_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2415_run0_eq : (box27686_27_gram2413_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a381939873a2738273a073914390439671a4517051a34154314031a6218621762132a021a0984086b984a743a761a587a3a27375a19671a471a371a051a6217621)) = box27686_27_gram2415_run0 := by decide +kernel

private def box27686_27_gram2415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2415_run0.bind (run row27686Orientation.signs 22 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a3))).map Grid.toRows)
private def box27686_27_gram2415_run32 : Option (Grid 12) := box27686_27_gram2415_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2415_run32_eq : (box27686_27_gram2415_run0.bind (run row27686Orientation.signs 22 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a3)) = box27686_27_gram2415_run32 := by decide +kernel

private theorem box27686_27_gram2415_run : box27686_27_gram2413_right.bind (run row27686Orientation.signs 54 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a381939873a2738273a073914390439671a4517051a34154314031a6218621762132a021a0984086b984a743a761a587a3a27375a19671a471a371a051a6217621) = box27686_27_gram2415_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a381939873a2738273a073914390439671a4517051a34154314031a6218621762132a021a0984086b984a743a761a587a3a27375a19671a471a371a051a6217621 box27686_27_gram2415_run0_eq (box27686_27_gram2415_run32_eq)

def box27686_27_gram2415 : Tree 12 := .close 54 0x8691862186b996b898b661a581939873827391439671a6218621762132a021a0974086b943a798b661a587a381939873a2738273a073914390439671a4517051a34154314031a6218621762132a021a0984086b984a743a761a587a3a27375a19671a471a371a051a6217621
private theorem box27686_27_gram2415_checked : box27686_27_gram2415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2413_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2415_run (by decide +kernel)

def box27686_27_gram2413 : Tree 12 := .split 41 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58193a6536352984097408493a273827352732173807391439043503140313270984084a743a787a380736372a371537170313270 1 10 (146834082333351) box27686_27_gram2414 box27686_27_gram2415
private theorem box27686_27_gram2413_checked : box27686_27_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2412_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2413_run box27686_27_gram2413_left_eq box27686_27_gram2413_right_eq box27686_27_gram2414_checked box27686_27_gram2415_checked

private def box27686_27_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2412_right.bind (run row27686Orientation.signs 32 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a62143a7617582738073a45154317621984084a743a761a587a3a27321738073a65376536352a451a3515431327043a752736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_27_gram2416_run0 : Option (Grid 12) := box27686_27_gram2416_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2416_run0_eq : (box27686_27_gram2412_right.bind (run row27686Orientation.signs 32 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a62143a7617582738073a45154317621984084a743a761a587a3a27321738073a65376536352a451a3515431327043a752736372a371537132717051753170313270)) = box27686_27_gram2416_run0 := by decide +kernel

private def box27686_27_gram2416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2416_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a621))).map Grid.toRows)
private def box27686_27_gram2416_run32 : Option (Grid 12) := box27686_27_gram2416_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2416_run32_eq : (box27686_27_gram2416_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a621)) = box27686_27_gram2416_run32 := by decide +kernel

private def box27686_27_gram2416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2416_run32.bind (run row27686Orientation.signs 16 0x409884a798b68732803282618621984086b996b884a798b68193873296718261))).map Grid.toRows)
private def box27686_27_gram2416_run64 : Option (Grid 12) := box27686_27_gram2416_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2416_run64_eq : (box27686_27_gram2416_run32.bind (run row27686Orientation.signs 16 0x409884a798b68732803282618621984086b996b884a798b68193873296718261)) = box27686_27_gram2416_run64 := by decide +kernel

private theorem box27686_27_gram2416_run : box27686_27_gram2412_right.bind (run row27686Orientation.signs 80 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a62143a7617582738073a45154317621984084a743a761a587a3a27321738073a65376536352a451a3515431327043a752736372a371537132717051753170313270) = box27686_27_gram2416_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a62143a7617582738073a45154317621984084a743a761a587a3a27321738073a65376536352a451a3515431327043a752736372a371537132717051753170313270 box27686_27_gram2416_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a621 box27686_27_gram2416_run32_eq (box27686_27_gram2416_run64_eq))

def box27686_27_gram2416 : Tree 12 := .close 80 0x409884a798b68732803282618621984086b996b884a798b68193873296718261862186b996b898b661a581939873873296718261a6218621762186b961a5819391439671a62176219840974084a743a761a5849391439043a45154314031a62143a7617582738073a45154317621984084a743a761a587a3a27321738073a65376536352a451a3515431327043a752736372a371537132717051753170313270
private theorem box27686_27_gram2416_checked : box27686_27_gram2416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2412_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2416_run (by decide +kernel)

def box27686_27_gram2412 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (73526531741824) box27686_27_gram2413 box27686_27_gram2416
private theorem box27686_27_gram2412_checked : box27686_27_gram2412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2410_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2412_run box27686_27_gram2412_left_eq box27686_27_gram2412_right_eq box27686_27_gram2413_checked box27686_27_gram2416_checked

def box27686_27_gram2410 : Tree 12 := .split 2 0x50737051 1 7 (-84162388267941) box27686_27_gram2411 box27686_27_gram2412
private theorem box27686_27_gram2410_checked : box27686_27_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2409_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2410_run box27686_27_gram2410_left_eq box27686_27_gram2410_right_eq box27686_27_gram2411_checked box27686_27_gram2412_checked

private def box27686_27_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2409_right.bind (run row27686Orientation.signs 7 0xa273a351a05150735371705175a1))).map Grid.toRows)
private def box27686_27_gram2417_run0 : Option (Grid 12) := box27686_27_gram2417_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2417_run0_eq : (box27686_27_gram2409_right.bind (run row27686Orientation.signs 7 0xa273a351a05150735371705175a1)) = box27686_27_gram2417_run0 := by decide +kernel

private theorem box27686_27_gram2417_run : box27686_27_gram2409_right.bind (run row27686Orientation.signs 7 0xa273a351a05150735371705175a1) = box27686_27_gram2417_run0 :=
  box27686_27_gram2417_run0_eq

private def box27686_27_gram2417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2417_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2417_left : Option (Grid 12) := box27686_27_gram2417_leftRows.map Grid.ofRows
private theorem box27686_27_gram2417_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2417_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2417_left := by decide +kernel

private def box27686_27_gram2417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2417_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2417_right : Option (Grid 12) := box27686_27_gram2417_rightRows.map Grid.ofRows
private theorem box27686_27_gram2417_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2417_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2417_right := by decide +kernel

private def box27686_27_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2417_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_27_gram2418_run0 : Option (Grid 12) := box27686_27_gram2418_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2418_run0_eq : (box27686_27_gram2417_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_27_gram2418_run0 := by decide +kernel

private theorem box27686_27_gram2418_run : box27686_27_gram2417_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_27_gram2418_run0 :=
  box27686_27_gram2418_run0_eq

def box27686_27_gram2418 : Tree 12 := .close 2 0x71a57531
private theorem box27686_27_gram2418_checked : box27686_27_gram2418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2417_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2418_run (by decide +kernel)

private def box27686_27_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2417_right.bind (run row27686Orientation.signs 32 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372a351a051503140313270984084a743a732a78073765363725371a451a3517051543150314031327043a7a67587a37653637287a175a1a47153717051703132a0))).map Grid.toRows)
private def box27686_27_gram2419_run0 : Option (Grid 12) := box27686_27_gram2419_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2419_run0_eq : (box27686_27_gram2417_right.bind (run row27686Orientation.signs 32 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372a351a051503140313270984084a743a732a78073765363725371a451a3517051543150314031327043a7a67587a37653637287a175a1a47153717051703132a0)) = box27686_27_gram2419_run0 := by decide +kernel

private def box27686_27_gram2419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2419_run0.bind (run row27686Orientation.signs 32 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372))).map Grid.toRows)
private def box27686_27_gram2419_run32 : Option (Grid 12) := box27686_27_gram2419_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2419_run32_eq : (box27686_27_gram2419_run0.bind (run row27686Orientation.signs 32 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372)) = box27686_27_gram2419_run32 := by decide +kernel

private def box27686_27_gram2419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2419_run32.bind (run row27686Orientation.signs 8 0x61a5a62184a761a58193a273217387a1))).map Grid.toRows)
private def box27686_27_gram2419_run64 : Option (Grid 12) := box27686_27_gram2419_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2419_run64_eq : (box27686_27_gram2419_run32.bind (run row27686Orientation.signs 8 0x61a5a62184a761a58193a273217387a1)) = box27686_27_gram2419_run64 := by decide +kernel

private theorem box27686_27_gram2419_run : box27686_27_gram2417_right.bind (run row27686Orientation.signs 72 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372a351a051503140313270984084a743a732a78073765363725371a451a3517051543150314031327043a7a67587a37653637287a175a1a47153717051703132a0) = box27686_27_gram2419_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372a351a051503140313270984084a743a732a78073765363725371a451a3517051543150314031327043a7a67587a37653637287a175a1a47153717051703132a0 box27686_27_gram2419_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372 box27686_27_gram2419_run32_eq (box27686_27_gram2419_run64_eq))

private def box27686_27_gram2419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2419_run64 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2419_left : Option (Grid 12) := box27686_27_gram2419_leftRows.map Grid.ofRows
private theorem box27686_27_gram2419_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2419_run64 0 0 3 7 (73526531741824) false = box27686_27_gram2419_left := by decide +kernel

private def box27686_27_gram2419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2419_run64 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2419_right : Option (Grid 12) := box27686_27_gram2419_rightRows.map Grid.ofRows
private theorem box27686_27_gram2419_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2419_run64 0 0 3 7 (73526531741824) true = box27686_27_gram2419_right := by decide +kernel

private def box27686_27_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2419_left.bind (run row27686Orientation.signs 32 0x52969683928398739761826186b963a996b898b661a56375987396719571a62186217621974086b961a581939873a2738273527321739143904396714031a62176213270974043a761a587a3a2732173914343717031a6213270))).map Grid.toRows)
private def box27686_27_gram2420_run0 : Option (Grid 12) := box27686_27_gram2420_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2420_run0_eq : (box27686_27_gram2419_left.bind (run row27686Orientation.signs 32 0x52969683928398739761826186b963a996b898b661a56375987396719571a62186217621974086b961a581939873a2738273527321739143904396714031a62176213270974043a761a587a3a2732173914343717031a6213270)) = box27686_27_gram2420_run0 := by decide +kernel

private def box27686_27_gram2420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2420_run0.bind (run row27686Orientation.signs 13 0x52969683928398739761826186b963a996b898b661a563759873))).map Grid.toRows)
private def box27686_27_gram2420_run32 : Option (Grid 12) := box27686_27_gram2420_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2420_run32_eq : (box27686_27_gram2420_run0.bind (run row27686Orientation.signs 13 0x52969683928398739761826186b963a996b898b661a563759873)) = box27686_27_gram2420_run32 := by decide +kernel

private theorem box27686_27_gram2420_run : box27686_27_gram2419_left.bind (run row27686Orientation.signs 45 0x52969683928398739761826186b963a996b898b661a56375987396719571a62186217621974086b961a581939873a2738273527321739143904396714031a62176213270974043a761a587a3a2732173914343717031a6213270) = box27686_27_gram2420_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52969683928398739761826186b963a996b898b661a56375987396719571a62186217621974086b961a581939873a2738273527321739143904396714031a62176213270974043a761a587a3a2732173914343717031a6213270 box27686_27_gram2420_run0_eq (box27686_27_gram2420_run32_eq)

def box27686_27_gram2420 : Tree 12 := .close 45 0x52969683928398739761826186b963a996b898b661a56375987396719571a62186217621974086b961a581939873a2738273527321739143904396714031a62176213270974043a761a587a3a2732173914343717031a6213270
private theorem box27686_27_gram2420_checked : box27686_27_gram2420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2419_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2420_run (by decide +kernel)

private def box27686_27_gram2421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2419_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a798b661a59675975487a3819398738273954391439043a35154314031a6218621762132709740213086b943a732a761a587a3a273827396719571547153713271705175317031a621762132a09840))).map Grid.toRows)
private def box27686_27_gram2421_run0 : Option (Grid 12) := box27686_27_gram2421_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2421_run0_eq : (box27686_27_gram2419_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a798b661a59675975487a3819398738273954391439043a35154314031a6218621762132709740213086b943a732a761a587a3a273827396719571547153713271705175317031a621762132a09840)) = box27686_27_gram2421_run0 := by decide +kernel

private def box27686_27_gram2421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2421_run0.bind (run row27686Orientation.signs 17 0x96b898b698739671862176219740213086b932a798b661a59675975487a381939873))).map Grid.toRows)
private def box27686_27_gram2421_run32 : Option (Grid 12) := box27686_27_gram2421_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2421_run32_eq : (box27686_27_gram2421_run0.bind (run row27686Orientation.signs 17 0x96b898b698739671862176219740213086b932a798b661a59675975487a381939873)) = box27686_27_gram2421_run32 := by decide +kernel

private theorem box27686_27_gram2421_run : box27686_27_gram2419_right.bind (run row27686Orientation.signs 49 0x96b898b698739671862176219740213086b932a798b661a59675975487a3819398738273954391439043a35154314031a6218621762132709740213086b943a732a761a587a3a273827396719571547153713271705175317031a621762132a09840) = box27686_27_gram2421_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b698739671862176219740213086b932a798b661a59675975487a3819398738273954391439043a35154314031a6218621762132709740213086b943a732a761a587a3a273827396719571547153713271705175317031a621762132a09840 box27686_27_gram2421_run0_eq (box27686_27_gram2421_run32_eq)

def box27686_27_gram2421 : Tree 12 := .close 49 0x96b898b698739671862176219740213086b932a798b661a59675975487a3819398738273954391439043a35154314031a6218621762132709740213086b943a732a761a587a3a273827396719571547153713271705175317031a621762132a09840
private theorem box27686_27_gram2421_checked : box27686_27_gram2421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2419_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2421_run (by decide +kernel)

def box27686_27_gram2419 : Tree 12 := .split 72 0x61a5a62184a761a58193a273217387a1a62132a09840974061a590a38193a2732173a62132a0a940984084a761a5a62161a5a273217387a1a653635232a032a787a380a38193a2735273914390436372a351a051503140313270984084a743a732a78073765363725371a451a3517051543150314031327043a7a67587a37653637287a175a1a47153717051703132a0 3 7 (73526531741824) box27686_27_gram2420 box27686_27_gram2421
private theorem box27686_27_gram2419_checked : box27686_27_gram2419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2417_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2419_run box27686_27_gram2419_left_eq box27686_27_gram2419_right_eq box27686_27_gram2420_checked box27686_27_gram2421_checked

def box27686_27_gram2417 : Tree 12 := .split 7 0xa273a351a05150735371705175a1 1 7 (-84162388267941) box27686_27_gram2418 box27686_27_gram2419
private theorem box27686_27_gram2417_checked : box27686_27_gram2417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2409_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2417_run box27686_27_gram2417_left_eq box27686_27_gram2417_right_eq box27686_27_gram2418_checked box27686_27_gram2419_checked

def box27686_27_gram2409 : Tree 12 := .split 0 0x0 1 10 (152481891742644) box27686_27_gram2410 box27686_27_gram2417
private theorem box27686_27_gram2409_checked : box27686_27_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2408_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2409_run box27686_27_gram2409_left_eq box27686_27_gram2409_right_eq box27686_27_gram2410_checked box27686_27_gram2417_checked

private def box27686_27_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2408_right.bind (run row27686Orientation.signs 4 0x5073327170517531))).map Grid.toRows)
private def box27686_27_gram2422_run0 : Option (Grid 12) := box27686_27_gram2422_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2422_run0_eq : (box27686_27_gram2408_right.bind (run row27686Orientation.signs 4 0x5073327170517531)) = box27686_27_gram2422_run0 := by decide +kernel

private theorem box27686_27_gram2422_run : box27686_27_gram2408_right.bind (run row27686Orientation.signs 4 0x5073327170517531) = box27686_27_gram2422_run0 :=
  box27686_27_gram2422_run0_eq

private def box27686_27_gram2422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2422_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2422_left : Option (Grid 12) := box27686_27_gram2422_leftRows.map Grid.ofRows
private theorem box27686_27_gram2422_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2422_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2422_left := by decide +kernel

private def box27686_27_gram2422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2422_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2422_right : Option (Grid 12) := box27686_27_gram2422_rightRows.map Grid.ofRows
private theorem box27686_27_gram2422_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2422_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2422_right := by decide +kernel

private def box27686_27_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2422_left.bind (run row27686Orientation.signs 19 0xa27332a0a273a07376536372a35132a0a2735371a351534143a7a37575a154a1a471a351a051))).map Grid.toRows)
private def box27686_27_gram2423_run0 : Option (Grid 12) := box27686_27_gram2423_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2423_run0_eq : (box27686_27_gram2422_left.bind (run row27686Orientation.signs 19 0xa27332a0a273a07376536372a35132a0a2735371a351534143a7a37575a154a1a471a351a051)) = box27686_27_gram2423_run0 := by decide +kernel

private theorem box27686_27_gram2423_run : box27686_27_gram2422_left.bind (run row27686Orientation.signs 19 0xa27332a0a273a07376536372a35132a0a2735371a351534143a7a37575a154a1a471a351a051) = box27686_27_gram2423_run0 :=
  box27686_27_gram2423_run0_eq

private def box27686_27_gram2423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2423_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2423_left : Option (Grid 12) := box27686_27_gram2423_leftRows.map Grid.ofRows
private theorem box27686_27_gram2423_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2423_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2423_left := by decide +kernel

private def box27686_27_gram2423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2423_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2423_right : Option (Grid 12) := box27686_27_gram2423_rightRows.map Grid.ofRows
private theorem box27686_27_gram2423_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2423_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2423_right := by decide +kernel

private def box27686_27_gram2424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2423_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_27_gram2424_run0 : Option (Grid 12) := box27686_27_gram2424_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2424_run0_eq : (box27686_27_gram2423_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_27_gram2424_run0 := by decide +kernel

private theorem box27686_27_gram2424_run : box27686_27_gram2423_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_27_gram2424_run0 :=
  box27686_27_gram2424_run0_eq

def box27686_27_gram2424 : Tree 12 := .close 2 0xa7517531
private theorem box27686_27_gram2424_checked : box27686_27_gram2424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2423_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2424_run (by decide +kernel)

private def box27686_27_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2423_right.bind (run row27686Orientation.signs 32 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621327098409740213084a743a761a587a3a65376539143635254715371a451a3517051543150314031327043a7a37552738073637275a1a47153717051703132a0))).map Grid.toRows)
private def box27686_27_gram2425_run0 : Option (Grid 12) := box27686_27_gram2425_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2425_run0_eq : (box27686_27_gram2423_right.bind (run row27686Orientation.signs 32 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621327098409740213084a743a761a587a3a65376539143635254715371a451a3517051543150314031327043a7a37552738073637275a1a47153717051703132a0)) = box27686_27_gram2425_run0 := by decide +kernel

private def box27686_27_gram2425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2425_run0.bind (run row27686Orientation.signs 32 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621))).map Grid.toRows)
private def box27686_27_gram2425_run32 : Option (Grid 12) := box27686_27_gram2425_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2425_run32_eq : (box27686_27_gram2425_run0.bind (run row27686Orientation.signs 32 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621)) = box27686_27_gram2425_run32 := by decide +kernel

private theorem box27686_27_gram2425_run : box27686_27_gram2423_right.bind (run row27686Orientation.signs 64 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621327098409740213084a743a761a587a3a65376539143635254715371a451a3517051543150314031327043a7a37552738073637275a1a47153717051703132a0) = box27686_27_gram2425_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621327098409740213084a743a761a587a3a65376539143635254715371a451a3517051543150314031327043a7a37552738073637275a1a47153717051703132a0 box27686_27_gram2425_run0_eq (box27686_27_gram2425_run32_eq)

def box27686_27_gram2425 : Tree 12 := .close 64 0x98b696759754984395718621762184a082a09740213086b996756175975482a38193a273807398439543914390439571a451a3514351a0515431503140317621327098409740213084a743a761a587a3a65376539143635254715371a451a3517051543150314031327043a7a37552738073637275a1a47153717051703132a0
private theorem box27686_27_gram2425_checked : box27686_27_gram2425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2423_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2425_run (by decide +kernel)

def box27686_27_gram2423 : Tree 12 := .split 19 0xa27332a0a273a07376536372a35132a0a2735371a351534143a7a37575a154a1a471a351a051 1 7 (-84162388267941) box27686_27_gram2424 box27686_27_gram2425
private theorem box27686_27_gram2423_checked : box27686_27_gram2423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2422_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2423_run box27686_27_gram2423_left_eq box27686_27_gram2423_right_eq box27686_27_gram2424_checked box27686_27_gram2425_checked

private def box27686_27_gram2426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2422_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_27_gram2426_run0 : Option (Grid 12) := box27686_27_gram2426_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2426_run0_eq : (box27686_27_gram2422_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_27_gram2426_run0 := by decide +kernel

private theorem box27686_27_gram2426_run : box27686_27_gram2422_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_27_gram2426_run0 :=
  box27686_27_gram2426_run0_eq

def box27686_27_gram2426 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_27_gram2426_checked : box27686_27_gram2426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2422_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2426_run (by decide +kernel)

def box27686_27_gram2422 : Tree 12 := .split 4 0x5073327170517531 1 10 (152481891742644) box27686_27_gram2423 box27686_27_gram2426
private theorem box27686_27_gram2422_checked : box27686_27_gram2422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2408_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2422_run box27686_27_gram2422_left_eq box27686_27_gram2422_right_eq box27686_27_gram2423_checked box27686_27_gram2426_checked

def box27686_27_gram2408 : Tree 12 := .split 2 0x75a19731 3 7 (79414942789378) box27686_27_gram2409 box27686_27_gram2422
private theorem box27686_27_gram2408_checked : box27686_27_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2406_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2408_run box27686_27_gram2408_left_eq box27686_27_gram2408_right_eq box27686_27_gram2409_checked box27686_27_gram2422_checked

def box27686_27_gram2406 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram2407 box27686_27_gram2408
theorem box27686_27_gram2406_checked : box27686_27_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2380_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2406_run box27686_27_gram2406_left_eq box27686_27_gram2406_right_eq box27686_27_gram2407_checked box27686_27_gram2408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
