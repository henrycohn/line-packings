module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1285_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_16_gram1286_run0 : Option (Grid 12) := box27686_16_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1286_run0_eq : (box27686_16_gram1285_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_16_gram1286_run0 := by decide +kernel

private theorem box27686_16_gram1286_run : box27686_16_gram1285_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_16_gram1286_run0 :=
  box27686_16_gram1286_run0_eq

private def box27686_16_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1286_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1286_left : Option (Grid 12) := box27686_16_gram1286_leftRows.map Grid.ofRows
private theorem box27686_16_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1286_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1286_left := by decide +kernel

private def box27686_16_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1286_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1286_right : Option (Grid 12) := box27686_16_gram1286_rightRows.map Grid.ofRows
private theorem box27686_16_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1286_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1286_right := by decide +kernel

private def box27686_16_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1286_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840914080734031327084a787a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1287_run0 : Option (Grid 12) := box27686_16_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1287_run0_eq : (box27686_16_gram1286_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840914080734031327084a787a3a0739143a072a471a37143717031)) = box27686_16_gram1287_run0 := by decide +kernel

private theorem box27686_16_gram1287_run : box27686_16_gram1286_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840914080734031327084a787a3a0739143a072a471a37143717031) = box27686_16_gram1287_run0 :=
  box27686_16_gram1287_run0_eq

private def box27686_16_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1287_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1287_left : Option (Grid 12) := box27686_16_gram1287_leftRows.map Grid.ofRows
private theorem box27686_16_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1287_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1287_left := by decide +kernel

private def box27686_16_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1287_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1287_right : Option (Grid 12) := box27686_16_gram1287_rightRows.map Grid.ofRows
private theorem box27686_16_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1287_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1287_right := by decide +kernel

private def box27686_16_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1287_left.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840b794b1849174b193819397839173807387a184718741903191748193978387a184a18741b39898a38193984384715471a94084a787a3a98387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1288_run0 : Option (Grid 12) := box27686_16_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1288_run0_eq : (box27686_16_gram1287_left.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840b794b1849174b193819397839173807387a184718741903191748193978387a184a18741b39898a38193984384715471a94084a787a3a98387a175a1a471a371)) = box27686_16_gram1288_run0 := by decide +kernel

private def box27686_16_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1288_run0.bind (run row27686Orientation.signs 20 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840))).map Grid.toRows)
private def box27686_16_gram1288_run32 : Option (Grid 12) := box27686_16_gram1288_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1288_run32_eq : (box27686_16_gram1288_run0.bind (run row27686Orientation.signs 20 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840)) = box27686_16_gram1288_run32 := by decide +kernel

private theorem box27686_16_gram1288_run : box27686_16_gram1287_left.bind (run row27686Orientation.signs 52 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840b794b1849174b193819397839173807387a184718741903191748193978387a184a18741b39898a38193984384715471a94084a787a3a98387a175a1a471a371) = box27686_16_gram1288_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840b794b1849174b193819397839173807387a184718741903191748193978387a184a18741b39898a38193984384715471a94084a787a3a98387a175a1a471a371 box27686_16_gram1288_run0_eq (box27686_16_gram1288_run32_eq)

def box27686_16_gram1288 : Tree 12 := .close 52 0x52b6b2735273b781b598b398b198b597b78595749174978387a185a1b78195718571874197319840b794b1849174b193819397839173807387a184718741903191748193978387a184a18741b39898a38193984384715471a94084a787a3a98387a175a1a471a371
private theorem box27686_16_gram1288_checked : box27686_16_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1287_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1288_run (by decide +kernel)

private def box27686_16_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1287_right.bind (run row27686Orientation.signs 28 0x87a18471819387a1984081938471984081938471a051503184a0984091408073507376a25371403184a743a787a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1289_run0 : Option (Grid 12) := box27686_16_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1289_run0_eq : (box27686_16_gram1287_right.bind (run row27686Orientation.signs 28 0x87a18471819387a1984081938471984081938471a051503184a0984091408073507376a25371403184a743a787a3a27387a175a1a471a371)) = box27686_16_gram1289_run0 := by decide +kernel

private theorem box27686_16_gram1289_run : box27686_16_gram1287_right.bind (run row27686Orientation.signs 28 0x87a18471819387a1984081938471984081938471a051503184a0984091408073507376a25371403184a743a787a3a27387a175a1a471a371) = box27686_16_gram1289_run0 :=
  box27686_16_gram1289_run0_eq

private def box27686_16_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1289_run0 0 0 3 7 (69647262103504) false).map Grid.toRows)
private def box27686_16_gram1289_left : Option (Grid 12) := box27686_16_gram1289_leftRows.map Grid.ofRows
private theorem box27686_16_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1289_run0 0 0 3 7 (69647262103504) false = box27686_16_gram1289_left := by decide +kernel

private def box27686_16_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1289_run0 0 0 3 7 (69647262103504) true).map Grid.toRows)
private def box27686_16_gram1289_right : Option (Grid 12) := box27686_16_gram1289_rightRows.map Grid.ofRows
private theorem box27686_16_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1289_run0 0 0 3 7 (69647262103504) true = box27686_16_gram1289_right := by decide +kernel

private def box27686_16_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1289_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621974061a598a38193978382732173a65391437692967263528741403192a03270a940974043a787a384938193a9839783a2735273914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1290_run0 : Option (Grid 12) := box27686_16_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1290_run0_eq : (box27686_16_gram1289_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621974061a598a38193978382732173a65391437692967263528741403192a03270a940974043a787a384938193a9839783a2735273914390436372a072a3715371437170313270)) = box27686_16_gram1290_run0 := by decide +kernel

private def box27686_16_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1290_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967563759671957186217621974061a598a3))).map Grid.toRows)
private def box27686_16_gram1290_run32 : Option (Grid 12) := box27686_16_gram1290_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1290_run32_eq : (box27686_16_gram1290_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967563759671957186217621974061a598a3)) = box27686_16_gram1290_run32 := by decide +kernel

private theorem box27686_16_gram1290_run : box27686_16_gram1289_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6967563759671957186217621974061a598a38193978382732173a65391437692967263528741403192a03270a940974043a787a384938193a9839783a2735273914390436372a072a3715371437170313270) = box27686_16_gram1290_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967563759671957186217621974061a598a38193978382732173a65391437692967263528741403192a03270a940974043a787a384938193a9839783a2735273914390436372a072a3715371437170313270 box27686_16_gram1290_run0_eq (box27686_16_gram1290_run32_eq)

def box27686_16_gram1290 : Tree 12 := .close 45 0x63b996b8b39898b6967563759671957186217621974061a598a38193978382732173a65391437692967263528741403192a03270a940974043a787a384938193a9839783a2735273914390436372a072a3715371437170313270
private theorem box27686_16_gram1290_checked : box27686_16_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1289_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1290_run (by decide +kernel)

private def box27686_16_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1289_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a598a3827387a195718741a6218621a940974061a5849381939783a27382732173a6539143904363524031327043a7a98352736372a072a371537170313270))).map Grid.toRows)
private def box27686_16_gram1291_run0 : Option (Grid 12) := box27686_16_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1291_run0_eq : (box27686_16_gram1289_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a598a3827387a195718741a6218621a940974061a5849381939783a27382732173a6539143904363524031327043a7a98352736372a072a371537170313270)) = box27686_16_gram1291_run0 := by decide +kernel

private def box27686_16_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1291_run0.bind (run row27686Orientation.signs 5 0x862186b996b882a796a5))).map Grid.toRows)
private def box27686_16_gram1291_run32 : Option (Grid 12) := box27686_16_gram1291_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1291_run32_eq : (box27686_16_gram1291_run0.bind (run row27686Orientation.signs 5 0x862186b996b882a796a5)) = box27686_16_gram1291_run32 := by decide +kernel

private theorem box27686_16_gram1291_run : box27686_16_gram1289_right.bind (run row27686Orientation.signs 37 0x862186b996b882a796a561a598a3827387a195718741a6218621a940974061a5849381939783a27382732173a6539143904363524031327043a7a98352736372a072a371537170313270) = box27686_16_gram1291_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b882a796a561a598a3827387a195718741a6218621a940974061a5849381939783a27382732173a6539143904363524031327043a7a98352736372a072a371537170313270 box27686_16_gram1291_run0_eq (box27686_16_gram1291_run32_eq)

def box27686_16_gram1291 : Tree 12 := .close 37 0x862186b996b882a796a561a598a3827387a195718741a6218621a940974061a5849381939783a27382732173a6539143904363524031327043a7a98352736372a072a371537170313270
private theorem box27686_16_gram1291_checked : box27686_16_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1289_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1291_run (by decide +kernel)

def box27686_16_gram1289 : Tree 12 := .split 28 0x87a18471819387a1984081938471984081938471a051503184a0984091408073507376a25371403184a743a787a3a27387a175a1a471a371 3 7 (69647262103504) box27686_16_gram1290 box27686_16_gram1291
private theorem box27686_16_gram1289_checked : box27686_16_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1287_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1289_run box27686_16_gram1289_left_eq box27686_16_gram1289_right_eq box27686_16_gram1290_checked box27686_16_gram1291_checked

def box27686_16_gram1287 : Tree 12 := .split 18 0x84939840849384a09840914080734031327084a787a3a0739143a072a471a37143717031 1 10 (126123127244601) box27686_16_gram1288 box27686_16_gram1289
private theorem box27686_16_gram1287_checked : box27686_16_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1286_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1287_run box27686_16_gram1287_left_eq box27686_16_gram1287_right_eq box27686_16_gram1288_checked box27686_16_gram1289_checked

private def box27686_16_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1286_right.bind (run row27686Orientation.signs 7 0x6372765363723270a07243717031))).map Grid.toRows)
private def box27686_16_gram1292_run0 : Option (Grid 12) := box27686_16_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1292_run0_eq : (box27686_16_gram1286_right.bind (run row27686Orientation.signs 7 0x6372765363723270a07243717031)) = box27686_16_gram1292_run0 := by decide +kernel

private theorem box27686_16_gram1292_run : box27686_16_gram1286_right.bind (run row27686Orientation.signs 7 0x6372765363723270a07243717031) = box27686_16_gram1292_run0 :=
  box27686_16_gram1292_run0_eq

private def box27686_16_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1292_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1292_left : Option (Grid 12) := box27686_16_gram1292_leftRows.map Grid.ofRows
private theorem box27686_16_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1292_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1292_left := by decide +kernel

private def box27686_16_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1292_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1292_right : Option (Grid 12) := box27686_16_gram1292_rightRows.map Grid.ofRows
private theorem box27686_16_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1292_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1292_right := by decide +kernel

private def box27686_16_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1292_left.bind (run row27686Orientation.signs 32 0x637276538471984087a181935273847132709840819384717051503184a09840849380735073914353714031984084a743a787a3a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1293_run0 : Option (Grid 12) := box27686_16_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1293_run0_eq : (box27686_16_gram1292_left.bind (run row27686Orientation.signs 32 0x637276538471984087a181935273847132709840819384717051503184a09840849380735073914353714031984084a743a787a3a073807387a175a1a471a371)) = box27686_16_gram1293_run0 := by decide +kernel

private theorem box27686_16_gram1293_run : box27686_16_gram1292_left.bind (run row27686Orientation.signs 32 0x637276538471984087a181935273847132709840819384717051503184a09840849380735073914353714031984084a743a787a3a073807387a175a1a471a371) = box27686_16_gram1293_run0 :=
  box27686_16_gram1293_run0_eq

private def box27686_16_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1293_run0 0 0 3 7 (69647262103504) false).map Grid.toRows)
private def box27686_16_gram1293_left : Option (Grid 12) := box27686_16_gram1293_leftRows.map Grid.ofRows
private theorem box27686_16_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1293_run0 0 0 3 7 (69647262103504) false = box27686_16_gram1293_left := by decide +kernel

private def box27686_16_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1293_run0 0 0 3 7 (69647262103504) true).map Grid.toRows)
private def box27686_16_gram1293_right : Option (Grid 12) := box27686_16_gram1293_rightRows.map Grid.ofRows
private theorem box27686_16_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1293_run0 0 0 3 7 (69647262103504) true = box27686_16_gram1293_right := by decide +kernel

private def box27686_16_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1293_left.bind (run row27686Orientation.signs 32 0x917676959675617597659562967195719731762192a096b861a598a3a273527321739143904376924031a621862192a03270a94043a761a58193a9839783a27382732173a073a65391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1294_run0 : Option (Grid 12) := box27686_16_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1294_run0_eq : (box27686_16_gram1293_left.bind (run row27686Orientation.signs 32 0x917676959675617597659562967195719731762192a096b861a598a3a273527321739143904376924031a621862192a03270a94043a761a58193a9839783a27382732173a073a65391439043a0726352a3715371437170313270)) = box27686_16_gram1294_run0 := by decide +kernel

private def box27686_16_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1294_run0.bind (run row27686Orientation.signs 13 0x917676959675617597659562967195719731762192a096b861a5))).map Grid.toRows)
private def box27686_16_gram1294_run32 : Option (Grid 12) := box27686_16_gram1294_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1294_run32_eq : (box27686_16_gram1294_run0.bind (run row27686Orientation.signs 13 0x917676959675617597659562967195719731762192a096b861a5)) = box27686_16_gram1294_run32 := by decide +kernel

private theorem box27686_16_gram1294_run : box27686_16_gram1293_left.bind (run row27686Orientation.signs 45 0x917676959675617597659562967195719731762192a096b861a598a3a273527321739143904376924031a621862192a03270a94043a761a58193a9839783a27382732173a073a65391439043a0726352a3715371437170313270) = box27686_16_gram1294_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x917676959675617597659562967195719731762192a096b861a598a3a273527321739143904376924031a621862192a03270a94043a761a58193a9839783a27382732173a073a65391439043a0726352a3715371437170313270 box27686_16_gram1294_run0_eq (box27686_16_gram1294_run32_eq)

def box27686_16_gram1294 : Tree 12 := .close 45 0x917676959675617597659562967195719731762192a096b861a598a3a273527321739143904376924031a621862192a03270a94043a761a58193a9839783a27382732173a073a65391439043a0726352a3715371437170313270
private theorem box27686_16_gram1294_checked : box27686_16_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1294_run (by decide +kernel)

private def box27686_16_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1293_right.bind (run row27686Orientation.signs 32 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783a273527321739143904387a14031a62186213270984043a761a584938193a983a27382732173a0738073a653765391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1295_run0 : Option (Grid 12) := box27686_16_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1295_run0_eq : (box27686_16_gram1293_right.bind (run row27686Orientation.signs 32 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783a273527321739143904387a14031a62186213270984043a761a584938193a983a27382732173a0738073a653765391439043a0726352a3715371437170313270)) = box27686_16_gram1295_run0 := by decide +kernel

private def box27686_16_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1295_run0.bind (run row27686Orientation.signs 20 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783))).map Grid.toRows)
private def box27686_16_gram1295_run32 : Option (Grid 12) := box27686_16_gram1295_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1295_run32_eq : (box27686_16_gram1295_run0.bind (run row27686Orientation.signs 20 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783)) = box27686_16_gram1295_run32 := by decide +kernel

private theorem box27686_16_gram1295_run : box27686_16_gram1293_right.bind (run row27686Orientation.signs 52 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783a273527321739143904387a14031a62186213270984043a761a584938193a983a27382732173a0738073a653765391439043a0726352a3715371437170313270) = box27686_16_gram1295_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783a273527321739143904387a14031a62186213270984043a761a584938193a983a27382732173a0738073a653765391439043a0726352a3715371437170313270 box27686_16_gram1295_run0_eq (box27686_16_gram1295_run32_eq)

def box27686_16_gram1295 : Tree 12 := .close 52 0x9176769596756175976591749783956287a1967195719731762192a0a94096b861a5917481939783a273527321739143904387a14031a62186213270984043a761a584938193a983a27382732173a0738073a653765391439043a0726352a3715371437170313270
private theorem box27686_16_gram1295_checked : box27686_16_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1295_run (by decide +kernel)

def box27686_16_gram1293 : Tree 12 := .split 32 0x637276538471984087a181935273847132709840819384717051503184a09840849380735073914353714031984084a743a787a3a073807387a175a1a471a371 3 7 (69647262103504) box27686_16_gram1294 box27686_16_gram1295
private theorem box27686_16_gram1293_checked : box27686_16_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1292_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1293_run box27686_16_gram1293_left_eq box27686_16_gram1293_right_eq box27686_16_gram1294_checked box27686_16_gram1295_checked

private def box27686_16_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1292_right.bind (run row27686Orientation.signs 32 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a273827321738073a62184a03270984061a58493a2732173a653635287a1a05170519731503184a098405273a07380735073914390435371403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1296_run0 : Option (Grid 12) := box27686_16_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1296_run0_eq : (box27686_16_gram1292_right.bind (run row27686Orientation.signs 32 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a273827321738073a62184a03270984061a58493a2732173a653635287a1a05170519731503184a098405273a07380735073914390435371403184a743a787a375a1a471a371)) = box27686_16_gram1296_run0 := by decide +kernel

private def box27686_16_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1296_run0.bind (run row27686Orientation.signs 30 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a27382732173))).map Grid.toRows)
private def box27686_16_gram1296_run32 : Option (Grid 12) := box27686_16_gram1296_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1296_run32_eq : (box27686_16_gram1296_run0.bind (run row27686Orientation.signs 30 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a27382732173)) = box27686_16_gram1296_run32 := by decide +kernel

private theorem box27686_16_gram1296_run : box27686_16_gram1292_right.bind (run row27686Orientation.signs 62 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a273827321738073a62184a03270984061a58493a2732173a653635287a1a05170519731503184a098405273a07380735073914390435371403184a743a787a375a1a471a371) = box27686_16_gram1296_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a273827321738073a62184a03270984061a58493a2732173a653635287a1a05170519731503184a098405273a07380735073914390435371403184a743a787a375a1a471a371 box27686_16_gram1296_run0_eq (box27686_16_gram1296_run32_eq)

def box27686_16_gram1296 : Tree 12 := .close 62 0x409884a798b6873287a1967182618621762186b996b861758193827387a1967186217621984061a5819376538471a621984061a58193a273827321738073a62184a03270984061a58493a2732173a653635287a1a05170519731503184a098405273a07380735073914390435371403184a743a787a375a1a471a371
private theorem box27686_16_gram1296_checked : box27686_16_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1292_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1296_run (by decide +kernel)

def box27686_16_gram1292 : Tree 12 := .split 7 0x6372765363723270a07243717031 1 10 (126123127244601) box27686_16_gram1293 box27686_16_gram1296
private theorem box27686_16_gram1292_checked : box27686_16_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1286_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1292_run box27686_16_gram1292_left_eq box27686_16_gram1292_right_eq box27686_16_gram1293_checked box27686_16_gram1296_checked

def box27686_16_gram1286 : Tree 12 := .split 3 0x923043a7a371 1 7 (-56861732013596) box27686_16_gram1287 box27686_16_gram1292
theorem box27686_16_gram1286_checked : box27686_16_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1285_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1286_run box27686_16_gram1286_left_eq box27686_16_gram1286_right_eq box27686_16_gram1287_checked box27686_16_gram1292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
