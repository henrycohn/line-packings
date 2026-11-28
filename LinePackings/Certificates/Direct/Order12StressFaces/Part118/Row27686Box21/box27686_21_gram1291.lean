module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1290_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_21_gram1291_run0 : Option (Grid 12) := box27686_21_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1291_run0_eq : (box27686_21_gram1290_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_21_gram1291_run0 := by decide +kernel

private theorem box27686_21_gram1291_run : box27686_21_gram1290_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_21_gram1291_run0 :=
  box27686_21_gram1291_run0_eq

private def box27686_21_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1291_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram1291_left : Option (Grid 12) := box27686_21_gram1291_leftRows.map Grid.ofRows
private theorem box27686_21_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1291_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1291_left := by decide +kernel

private def box27686_21_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1291_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram1291_right : Option (Grid 12) := box27686_21_gram1291_rightRows.map Grid.ofRows
private theorem box27686_21_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1291_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1291_right := by decide +kernel

private def box27686_21_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1291_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_21_gram1292_run0 : Option (Grid 12) := box27686_21_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1292_run0_eq : (box27686_21_gram1291_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_21_gram1292_run0 := by decide +kernel

private theorem box27686_21_gram1292_run : box27686_21_gram1291_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_21_gram1292_run0 :=
  box27686_21_gram1292_run0_eq

private def box27686_21_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1292_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1292_left : Option (Grid 12) := box27686_21_gram1292_leftRows.map Grid.ofRows
private theorem box27686_21_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1292_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1292_left := by decide +kernel

private def box27686_21_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1292_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1292_right : Option (Grid 12) := box27686_21_gram1292_rightRows.map Grid.ofRows
private theorem box27686_21_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1292_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1292_right := by decide +kernel

private def box27686_21_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1292_left.bind (run row27686Orientation.signs 32 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a18193917391749783987387a1819397409140b398917497839873907387a1849381939783987398719740914087a32173a341403132709143a471437197317031))).map Grid.toRows)
private def box27686_21_gram1293_run0 : Option (Grid 12) := box27686_21_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1293_run0_eq : (box27686_21_gram1292_left.bind (run row27686Orientation.signs 32 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a18193917391749783987387a1819397409140b398917497839873907387a1849381939783987398719740914087a32173a341403132709143a471437197317031)) = box27686_21_gram1293_run0 := by decide +kernel

private def box27686_21_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1293_run0.bind (run row27686Orientation.signs 32 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a1))).map Grid.toRows)
private def box27686_21_gram1293_run32 : Option (Grid 12) := box27686_21_gram1293_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1293_run32_eq : (box27686_21_gram1293_run0.bind (run row27686Orientation.signs 32 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a1)) = box27686_21_gram1293_run32 := by decide +kernel

private def box27686_21_gram1293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1293_run32.bind (run row27686Orientation.signs 2 0xb398b198))).map Grid.toRows)
private def box27686_21_gram1293_run64 : Option (Grid 12) := box27686_21_gram1293_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1293_run64_eq : (box27686_21_gram1293_run32.bind (run row27686Orientation.signs 2 0xb398b198)) = box27686_21_gram1293_run64 := by decide +kernel

private theorem box27686_21_gram1293_run : box27686_21_gram1292_left.bind (run row27686Orientation.signs 66 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a18193917391749783987387a1819397409140b398917497839873907387a1849381939783987398719740914087a32173a341403132709143a471437197317031) = box27686_21_gram1293_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a18193917391749783987387a1819397409140b398917497839873907387a1849381939783987398719740914087a32173a341403132709143a471437197317031 box27686_21_gram1293_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a1 box27686_21_gram1293_run32_eq (box27686_21_gram1293_run64_eq))

private def box27686_21_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1293_run64 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1293_left : Option (Grid 12) := box27686_21_gram1293_leftRows.map Grid.ofRows
private theorem box27686_21_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1293_run64 0 0 1 10 (127832457398717) false = box27686_21_gram1293_left := by decide +kernel

private def box27686_21_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1293_run64 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1293_right : Option (Grid 12) := box27686_21_gram1293_rightRows.map Grid.ofRows
private theorem box27686_21_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1293_run64 0 0 1 10 (127832457398717) true = box27686_21_gram1293_right := by decide +kernel

private def box27686_21_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1293_left.bind (run row27686Orientation.signs 2 0x817487a1))).map Grid.toRows)
private def box27686_21_gram1294_run0 : Option (Grid 12) := box27686_21_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1294_run0_eq : (box27686_21_gram1293_left.bind (run row27686Orientation.signs 2 0x817487a1)) = box27686_21_gram1294_run0 := by decide +kernel

private theorem box27686_21_gram1294_run : box27686_21_gram1293_left.bind (run row27686Orientation.signs 2 0x817487a1) = box27686_21_gram1294_run0 :=
  box27686_21_gram1294_run0_eq

def box27686_21_gram1294 : Tree 12 := .close 2 0x817487a1
private theorem box27686_21_gram1294_checked : box27686_21_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1294_run (by decide +kernel)

private def box27686_21_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1293_right.bind (run row27686Orientation.signs 27 0xb753b562b732b781b281b398b19852b6b265b1849174b2a3819397839873b573a27382735273917387a175a1ba81b78184718741a341))).map Grid.toRows)
private def box27686_21_gram1295_run0 : Option (Grid 12) := box27686_21_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1295_run0_eq : (box27686_21_gram1293_right.bind (run row27686Orientation.signs 27 0xb753b562b732b781b281b398b19852b6b265b1849174b2a3819397839873b573a27382735273917387a175a1ba81b78184718741a341)) = box27686_21_gram1295_run0 := by decide +kernel

private theorem box27686_21_gram1295_run : box27686_21_gram1293_right.bind (run row27686Orientation.signs 27 0xb753b562b732b781b281b398b19852b6b265b1849174b2a3819397839873b573a27382735273917387a175a1ba81b78184718741a341) = box27686_21_gram1295_run0 :=
  box27686_21_gram1295_run0_eq

def box27686_21_gram1295 : Tree 12 := .close 27 0xb753b562b732b781b281b398b19852b6b265b1849174b2a3819397839873b573a27382735273917387a175a1ba81b78184718741a341
private theorem box27686_21_gram1295_checked : box27686_21_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1295_run (by decide +kernel)

def box27686_21_gram1293 : Tree 12 := .split 66 0xb398b1989174819397839873917387a197409174819397839873917387a190319174b793819397839873917387a19174b19381939783917387a1917481939783987387a18193917391749783987387a1819397409140b398917497839873907387a1849381939783987398719740914087a32173a341403132709143a471437197317031 1 10 (127832457398717) box27686_21_gram1294 box27686_21_gram1295
private theorem box27686_21_gram1293_checked : box27686_21_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1292_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1293_run box27686_21_gram1293_left_eq box27686_21_gram1293_right_eq box27686_21_gram1294_checked box27686_21_gram1295_checked

private def box27686_21_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1292_right.bind (run row27686Orientation.signs 15 0x84939740914098102173807397314031327087a39143a371637143717031))).map Grid.toRows)
private def box27686_21_gram1296_run0 : Option (Grid 12) := box27686_21_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1296_run0_eq : (box27686_21_gram1292_right.bind (run row27686Orientation.signs 15 0x84939740914098102173807397314031327087a39143a371637143717031)) = box27686_21_gram1296_run0 := by decide +kernel

private theorem box27686_21_gram1296_run : box27686_21_gram1292_right.bind (run row27686Orientation.signs 15 0x84939740914098102173807397314031327087a39143a371637143717031) = box27686_21_gram1296_run0 :=
  box27686_21_gram1296_run0_eq

private def box27686_21_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1296_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1296_left : Option (Grid 12) := box27686_21_gram1296_leftRows.map Grid.ofRows
private theorem box27686_21_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1296_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1296_left := by decide +kernel

private def box27686_21_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1296_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1296_right : Option (Grid 12) := box27686_21_gram1296_rightRows.map Grid.ofRows
private theorem box27686_21_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1296_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1296_right := by decide +kernel

private def box27686_21_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1296_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b781847187419731b398b19884a7917498a3b793b1938193978387a1a940b398917498a3879384938193a983978398735273a07398715371a341a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1297_run0 : Option (Grid 12) := box27686_21_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1297_run0_eq : (box27686_21_gram1296_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b781847187419731b398b19884a7917498a3b793b1938193978387a1a940b398917498a3879384938193a983978398735273a07398715371a341a94087a375a1a471a371a051)) = box27686_21_gram1297_run0 := by decide +kernel

private def box27686_21_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1297_run0.bind (run row27686Orientation.signs 20 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b78184718741))).map Grid.toRows)
private def box27686_21_gram1297_run32 : Option (Grid 12) := box27686_21_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1297_run32_eq : (box27686_21_gram1297_run0.bind (run row27686Orientation.signs 20 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b78184718741)) = box27686_21_gram1297_run32 := by decide +kernel

private theorem box27686_21_gram1297_run : box27686_21_gram1296_left.bind (run row27686Orientation.signs 52 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b781847187419731b398b19884a7917498a3b793b1938193978387a1a940b398917498a3879384938193a983978398735273a07398715371a341a94087a375a1a471a371a051) = box27686_21_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b781847187419731b398b19884a7917498a3b793b1938193978387a1a940b398917498a3879384938193a983978398735273a07398715371a341a94087a375a1a471a371a051 box27686_21_gram1297_run0_eq (box27686_21_gram1297_run32_eq)

def box27686_21_gram1297 : Tree 12 := .close 52 0xb753b562b732b781b281b2a8b198b265b18481939873b573a2738273917387a1ba81b781847187419731b398b19884a7917498a3b793b1938193978387a1a940b398917498a3879384938193a983978398735273a07398715371a341a94087a375a1a471a371a051
private theorem box27686_21_gram1297_checked : box27686_21_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1296_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1297_run (by decide +kernel)

private def box27686_21_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1296_right.bind (run row27686Orientation.signs 23 0x847180738741a940819398738471a051503187a384935371a341984084a7a67587a380a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_21_gram1298_run0 : Option (Grid 12) := box27686_21_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1298_run0_eq : (box27686_21_gram1296_right.bind (run row27686Orientation.signs 23 0x847180738741a940819398738471a051503187a384935371a341984084a7a67587a380a3a07387a175a1a471a341)) = box27686_21_gram1298_run0 := by decide +kernel

private theorem box27686_21_gram1298_run : box27686_21_gram1296_right.bind (run row27686Orientation.signs 23 0x847180738741a940819398738471a051503187a384935371a341984084a7a67587a380a3a07387a175a1a471a341) = box27686_21_gram1298_run0 :=
  box27686_21_gram1298_run0_eq

private def box27686_21_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1298_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1298_left : Option (Grid 12) := box27686_21_gram1298_leftRows.map Grid.ofRows
private theorem box27686_21_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1298_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1298_left := by decide +kernel

private def box27686_21_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1298_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1298_right : Option (Grid 12) := box27686_21_gram1298_rightRows.map Grid.ofRows
private theorem box27686_21_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1298_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1298_right := by decide +kernel

private def box27686_21_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1298_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a98397839873a27382732173a073a653967263528741a341403192a03270a940974087a392a384938193a98397839873a2735273914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1299_run0 : Option (Grid 12) := box27686_21_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1299_run0_eq : (box27686_21_gram1298_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a98397839873a27382732173a073a653967263528741a341403192a03270a940974087a392a384938193a98397839873a2735273914390436372a3715371437170313270)) = box27686_21_gram1299_run0 := by decide +kernel

private def box27686_21_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1299_run0.bind (run row27686Orientation.signs 18 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a9839783))).map Grid.toRows)
private def box27686_21_gram1299_run32 : Option (Grid 12) := box27686_21_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1299_run32_eq : (box27686_21_gram1299_run0.bind (run row27686Orientation.signs 18 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a9839783)) = box27686_21_gram1299_run32 := by decide +kernel

private theorem box27686_21_gram1299_run : box27686_21_gram1298_left.bind (run row27686Orientation.signs 50 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a98397839873a27382732173a073a653967263528741a341403192a03270a940974087a392a384938193a98397839873a2735273914390436372a3715371437170313270) = box27686_21_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a98397839873a27382732173a073a653967263528741a341403192a03270a940974087a392a384938193a98397839873a2735273914390436372a3715371437170313270 box27686_21_gram1299_run0_eq (box27686_21_gram1299_run32_eq)

def box27686_21_gram1299 : Tree 12 := .close 50 0x862186b996b896a561a59571a6218621a9409740914086b961a598a396a38193a98397839873a27382732173a073a653967263528741a341403192a03270a940974087a392a384938193a98397839873a2735273914390436372a3715371437170313270
private theorem box27686_21_gram1299_checked : box27686_21_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1298_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1299_run (by decide +kernel)

private def box27686_21_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1298_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a598a387a396a38193a983a27382732173a073a6539043967263528741a3414031327092a38493a9839783a273527391436372a371637153714371703132709840))).map Grid.toRows)
private def box27686_21_gram1300_run0 : Option (Grid 12) := box27686_21_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1300_run0_eq : (box27686_21_gram1298_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a598a387a396a38193a983a27382732173a073a6539043967263528741a3414031327092a38493a9839783a273527391436372a371637153714371703132709840)) = box27686_21_gram1300_run0 := by decide +kernel

private def box27686_21_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1300_run0.bind (run row27686Orientation.signs 23 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a5))).map Grid.toRows)
private def box27686_21_gram1300_run32 : Option (Grid 12) := box27686_21_gram1300_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1300_run32_eq : (box27686_21_gram1300_run0.bind (run row27686Orientation.signs 23 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a5)) = box27686_21_gram1300_run32 := by decide +kernel

private theorem box27686_21_gram1300_run : box27686_21_gram1298_right.bind (run row27686Orientation.signs 55 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a598a387a396a38193a983a27382732173a073a6539043967263528741a3414031327092a38493a9839783a273527391436372a371637153714371703132709840) = box27686_21_gram1300_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a598a387a396a38193a983a27382732173a073a6539043967263528741a3414031327092a38493a9839783a273527391436372a371637153714371703132709840 box27686_21_gram1300_run0_eq (box27686_21_gram1300_run32_eq)

def box27686_21_gram1300 : Tree 12 := .close 55 0x60828072607276816081826186b996b896a561a598a396a38193827380739571a6218621a9409740914086b961a598a387a396a38193a983a27382732173a073a6539043967263528741a3414031327092a38493a9839783a273527391436372a371637153714371703132709840
private theorem box27686_21_gram1300_checked : box27686_21_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1298_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1300_run (by decide +kernel)

def box27686_21_gram1298 : Tree 12 := .split 23 0x847180738741a940819398738471a051503187a384935371a341984084a7a67587a380a3a07387a175a1a471a341 3 7 (47668099006672) box27686_21_gram1299 box27686_21_gram1300
private theorem box27686_21_gram1298_checked : box27686_21_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1296_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1298_run box27686_21_gram1298_left_eq box27686_21_gram1298_right_eq box27686_21_gram1299_checked box27686_21_gram1300_checked

def box27686_21_gram1296 : Tree 12 := .split 15 0x84939740914098102173807397314031327087a39143a371637143717031 1 10 (127832457398717) box27686_21_gram1297 box27686_21_gram1298
private theorem box27686_21_gram1296_checked : box27686_21_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1292_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1296_run box27686_21_gram1296_left_eq box27686_21_gram1296_right_eq box27686_21_gram1297_checked box27686_21_gram1298_checked

def box27686_21_gram1292 : Tree 12 := .split 2 0x92303270 1 7 (-82107188418115) box27686_21_gram1293 box27686_21_gram1296
private theorem box27686_21_gram1292_checked : box27686_21_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1291_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1292_run box27686_21_gram1292_left_eq box27686_21_gram1292_right_eq box27686_21_gram1293_checked box27686_21_gram1296_checked

private def box27686_21_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1291_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_21_gram1301_run0 : Option (Grid 12) := box27686_21_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1301_run0_eq : (box27686_21_gram1291_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_21_gram1301_run0 := by decide +kernel

private theorem box27686_21_gram1301_run : box27686_21_gram1291_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_21_gram1301_run0 :=
  box27686_21_gram1301_run0_eq

private def box27686_21_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1301_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1301_left : Option (Grid 12) := box27686_21_gram1301_leftRows.map Grid.ofRows
private theorem box27686_21_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1301_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1301_left := by decide +kernel

private def box27686_21_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1301_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1301_right : Option (Grid 12) := box27686_21_gram1301_rightRows.map Grid.ofRows
private theorem box27686_21_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1301_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1301_right := by decide +kernel

private def box27686_21_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1301_left.bind (run row27686Orientation.signs 19 0x84938193987387939871a9409740914087a3a073a341503140319143a4715371437197317031))).map Grid.toRows)
private def box27686_21_gram1302_run0 : Option (Grid 12) := box27686_21_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1302_run0_eq : (box27686_21_gram1301_left.bind (run row27686Orientation.signs 19 0x84938193987387939871a9409740914087a3a073a341503140319143a4715371437197317031)) = box27686_21_gram1302_run0 := by decide +kernel

private theorem box27686_21_gram1302_run : box27686_21_gram1301_left.bind (run row27686Orientation.signs 19 0x84938193987387939871a9409740914087a3a073a341503140319143a4715371437197317031) = box27686_21_gram1302_run0 :=
  box27686_21_gram1302_run0_eq

private def box27686_21_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1302_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1302_left : Option (Grid 12) := box27686_21_gram1302_leftRows.map Grid.ofRows
private theorem box27686_21_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1302_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1302_left := by decide +kernel

private def box27686_21_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1302_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1302_right : Option (Grid 12) := box27686_21_gram1302_rightRows.map Grid.ofRows
private theorem box27686_21_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1302_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1302_right := by decide +kernel

private def box27686_21_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1302_left.bind (run row27686Orientation.signs 14 0x409884a7a49790a480a4a094a98397839873807387a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1303_run0 : Option (Grid 12) := box27686_21_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1303_run0_eq : (box27686_21_gram1302_left.bind (run row27686Orientation.signs 14 0x409884a7a49790a480a4a094a98397839873807387a1a471a051a341)) = box27686_21_gram1303_run0 := by decide +kernel

private theorem box27686_21_gram1303_run : box27686_21_gram1302_left.bind (run row27686Orientation.signs 14 0x409884a7a49790a480a4a094a98397839873807387a1a471a051a341) = box27686_21_gram1303_run0 :=
  box27686_21_gram1303_run0_eq

def box27686_21_gram1303 : Tree 12 := .close 14 0x409884a7a49790a480a4a094a98397839873807387a1a471a051a341
private theorem box27686_21_gram1303_checked : box27686_21_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1302_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1303_run (by decide +kernel)

private def box27686_21_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1302_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398b19884a7917498a387a390a3b7938193a9839783b1839173a073537170518741a341a490a940b39884a7917498a397a387a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1304_run0 : Option (Grid 12) := box27686_21_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1304_run0_eq : (box27686_21_gram1302_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398b19884a7917498a387a390a3b7938193a9839783b1839173a073537170518741a341a490a940b39884a7917498a397a387a390a3a983a07375a1a471a051a341)) = box27686_21_gram1304_run0 := by decide +kernel

private def box27686_21_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1304_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398))).map Grid.toRows)
private def box27686_21_gram1304_run32 : Option (Grid 12) := box27686_21_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1304_run32_eq : (box27686_21_gram1304_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398)) = box27686_21_gram1304_run32 := by decide +kernel

private def box27686_21_gram1304_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1304_run32.bind (run row27686Orientation.signs 8 0xb265b573b273b753b792b562b781b281))).map Grid.toRows)
private def box27686_21_gram1304_run64 : Option (Grid 12) := box27686_21_gram1304_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1304_run64_eq : (box27686_21_gram1304_run32.bind (run row27686Orientation.signs 8 0xb265b573b273b753b792b562b781b281)) = box27686_21_gram1304_run64 := by decide +kernel

private theorem box27686_21_gram1304_run : box27686_21_gram1302_right.bind (run row27686Orientation.signs 72 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398b19884a7917498a387a390a3b7938193a9839783b1839173a073537170518741a341a490a940b39884a7917498a397a387a390a3a983a07375a1a471a051a341) = box27686_21_gram1304_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398b19884a7917498a387a390a3b7938193a9839783b1839173a073537170518741a341a490a940b39884a7917498a397a387a390a3a983a07375a1a471a051a341 box27686_21_gram1304_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398 box27686_21_gram1304_run32_eq (box27686_21_gram1304_run64_eq))

def box27686_21_gram1304 : Tree 12 := .close 72 0xb265b573b273b753b792b562b781b2818271874192a0b398b19852b6b265b184a084917498a3b2a392a381939783b573a27382735273917321738073ba81b7818741a34132a0a4903270a9409740b398b19884a7917498a387a390a3b7938193a9839783b1839173a073537170518741a341a490a940b39884a7917498a397a387a390a3a983a07375a1a471a051a341
private theorem box27686_21_gram1304_checked : box27686_21_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1302_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1304_run (by decide +kernel)

def box27686_21_gram1302 : Tree 12 := .split 19 0x84938193987387939871a9409740914087a3a073a341503140319143a4715371437197317031 1 10 (127832457398717) box27686_21_gram1303 box27686_21_gram1304
private theorem box27686_21_gram1302_checked : box27686_21_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1301_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1302_run box27686_21_gram1302_left_eq box27686_21_gram1302_right_eq box27686_21_gram1303_checked box27686_21_gram1304_checked

private def box27686_21_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1301_right.bind (run row27686Orientation.signs 18 0x849398409740914084a7217380734031327087a384939143a471a3716371437197317031))).map Grid.toRows)
private def box27686_21_gram1305_run0 : Option (Grid 12) := box27686_21_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1305_run0_eq : (box27686_21_gram1301_right.bind (run row27686Orientation.signs 18 0x849398409740914084a7217380734031327087a384939143a471a3716371437197317031)) = box27686_21_gram1305_run0 := by decide +kernel

private theorem box27686_21_gram1305_run : box27686_21_gram1301_right.bind (run row27686Orientation.signs 18 0x849398409740914084a7217380734031327087a384939143a471a3716371437197317031) = box27686_21_gram1305_run0 :=
  box27686_21_gram1305_run0_eq

private def box27686_21_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1305_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1305_left : Option (Grid 12) := box27686_21_gram1305_leftRows.map Grid.ofRows
private theorem box27686_21_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1305_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1305_left := by decide +kernel

private def box27686_21_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1305_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1305_right : Option (Grid 12) := box27686_21_gram1305_rightRows.map Grid.ofRows
private theorem box27686_21_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1305_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1305_right := by decide +kernel

private def box27686_21_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1305_left.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a791748193b7839783b183917387a1a05187415031b398917498a384938193a9839783987352735371a341a940984084a787a380a3a07387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_21_gram1306_run0 : Option (Grid 12) := box27686_21_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1306_run0_eq : (box27686_21_gram1305_left.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a791748193b7839783b183917387a1a05187415031b398917498a384938193a9839783987352735371a341a940984084a787a380a3a07387a175a1a471a371a051a341)) = box27686_21_gram1306_run0 := by decide +kernel

private def box27686_21_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1306_run0.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a79174))).map Grid.toRows)
private def box27686_21_gram1306_run32 : Option (Grid 12) := box27686_21_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1306_run32_eq : (box27686_21_gram1306_run0.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a79174)) = box27686_21_gram1306_run32 := by decide +kernel

private def box27686_21_gram1306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1306_run32.bind (run row27686Orientation.signs 7 0xb7959783b753b56287a1b781b281))).map Grid.toRows)
private def box27686_21_gram1306_run64 : Option (Grid 12) := box27686_21_gram1306_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1306_run64_eq : (box27686_21_gram1306_run32.bind (run row27686Orientation.signs 7 0xb7959783b753b56287a1b781b281)) = box27686_21_gram1306_run64 := by decide +kernel

private theorem box27686_21_gram1306_run : box27686_21_gram1305_left.bind (run row27686Orientation.signs 71 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a791748193b7839783b183917387a1a05187415031b398917498a384938193a9839783987352735371a341a940984084a787a380a3a07387a175a1a471a371a051a341) = box27686_21_gram1306_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a791748193b7839783b183917387a1a05187415031b398917498a384938193a9839783987352735371a341a940984084a787a380a3a07387a175a1a471a371a051a341 box27686_21_gram1306_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a79174 box27686_21_gram1306_run32_eq (box27686_21_gram1306_run64_eq))

def box27686_21_gram1306 : Tree 12 := .close 71 0xb7959783b753b56287a1b781b281957182718741973121a084909840b19884a7b265b184a0849174819397839873b573a27382739173807387a1a0918091b7818471874197319031b19884a791748193b7839783b183917387a1a05187415031b398917498a384938193a9839783987352735371a341a940984084a787a380a3a07387a175a1a471a371a051a341
private theorem box27686_21_gram1306_checked : box27686_21_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1305_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1306_run (by decide +kernel)

private def box27686_21_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1305_right.bind (run row27686Orientation.signs 23 0x984076928471a051503192a092a38493a98397835371a341a940984084a7a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1307_run0 : Option (Grid 12) := box27686_21_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1307_run0_eq : (box27686_21_gram1305_right.bind (run row27686Orientation.signs 23 0x984076928471a051503192a092a38493a98397835371a341a940984084a7a67587a3a273a07375a1a471a051a341)) = box27686_21_gram1307_run0 := by decide +kernel

private theorem box27686_21_gram1307_run : box27686_21_gram1305_right.bind (run row27686Orientation.signs 23 0x984076928471a051503192a092a38493a98397835371a341a940984084a7a67587a3a273a07375a1a471a051a341) = box27686_21_gram1307_run0 :=
  box27686_21_gram1307_run0_eq

private def box27686_21_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1307_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1307_left : Option (Grid 12) := box27686_21_gram1307_leftRows.map Grid.ofRows
private theorem box27686_21_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1307_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1307_left := by decide +kernel

private def box27686_21_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1307_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1307_right : Option (Grid 12) := box27686_21_gram1307_rightRows.map Grid.ofRows
private theorem box27686_21_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1307_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1307_right := by decide +kernel

private def box27686_21_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1307_left.bind (run row27686Orientation.signs 32 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a598a387a396a38193a9839873a273827352732173a073a653904363528741a34140313270a940974087a3849381935273914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1308_run0 : Option (Grid 12) := box27686_21_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1308_run0_eq : (box27686_21_gram1307_left.bind (run row27686Orientation.signs 32 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a598a387a396a38193a9839873a273827352732173a073a653904363528741a34140313270a940974087a3849381935273914390436372a3715371437170313270)) = box27686_21_gram1308_run0 := by decide +kernel

private def box27686_21_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1308_run0.bind (run row27686Orientation.signs 32 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a5))).map Grid.toRows)
private def box27686_21_gram1308_run32 : Option (Grid 12) := box27686_21_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1308_run32_eq : (box27686_21_gram1308_run0.bind (run row27686Orientation.signs 32 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a5)) = box27686_21_gram1308_run32 := by decide +kernel

private def box27686_21_gram1308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1308_run32.bind (run row27686Orientation.signs 8 0x21a6218661a5a695a68582a38193a983))).map Grid.toRows)
private def box27686_21_gram1308_run64 : Option (Grid 12) := box27686_21_gram1308_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1308_run64_eq : (box27686_21_gram1308_run32.bind (run row27686Orientation.signs 8 0x21a6218661a5a695a68582a38193a983)) = box27686_21_gram1308_run64 := by decide +kernel

private theorem box27686_21_gram1308_run : box27686_21_gram1307_left.bind (run row27686Orientation.signs 72 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a598a387a396a38193a9839873a273827352732173a073a653904363528741a34140313270a940974087a3849381935273914390436372a3715371437170313270) = box27686_21_gram1308_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a598a387a396a38193a9839873a273827352732173a073a653904363528741a34140313270a940974087a3849381935273914390436372a3715371437170313270 box27686_21_gram1308_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a5 box27686_21_gram1308_run32_eq (box27686_21_gram1308_run64_eq))

def box27686_21_gram1308 : Tree 12 := .close 72 0x21a6218661a5a695a68582a38193a983a2739173a3826182956285a1967185718261a6218621762186b996b896a561a598a396a392a381939783827376929571a621862192a0a9409740914086b961a598a387a396a38193a9839873a273827352732173a073a653904363528741a34140313270a940974087a3849381935273914390436372a3715371437170313270
private theorem box27686_21_gram1308_checked : box27686_21_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1307_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1308_run (by decide +kernel)

private def box27686_21_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1307_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762186b996b861a598a396a38193827391737692635287a18741a621862184a061a596a3819397839873a2738273527321738073a65363523270a940974087a35273a073914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_21_gram1309_run0 : Option (Grid 12) := box27686_21_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1309_run0_eq : (box27686_21_gram1307_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762186b996b861a598a396a38193827391737692635287a18741a621862184a061a596a3819397839873a2738273527321738073a65363523270a940974087a35273a073914390436372a37163715371437170313270)) = box27686_21_gram1309_run0 := by decide +kernel

private def box27686_21_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1309_run0.bind (run row27686Orientation.signs 18 0x98b69675978387a1967195718621762186b996b861a598a396a381938273917376926352))).map Grid.toRows)
private def box27686_21_gram1309_run32 : Option (Grid 12) := box27686_21_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1309_run32_eq : (box27686_21_gram1309_run0.bind (run row27686Orientation.signs 18 0x98b69675978387a1967195718621762186b996b861a598a396a381938273917376926352)) = box27686_21_gram1309_run32 := by decide +kernel

private theorem box27686_21_gram1309_run : box27686_21_gram1307_right.bind (run row27686Orientation.signs 50 0x98b69675978387a1967195718621762186b996b861a598a396a38193827391737692635287a18741a621862184a061a596a3819397839873a2738273527321738073a65363523270a940974087a35273a073914390436372a37163715371437170313270) = box27686_21_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b69675978387a1967195718621762186b996b861a598a396a38193827391737692635287a18741a621862184a061a596a3819397839873a2738273527321738073a65363523270a940974087a35273a073914390436372a37163715371437170313270 box27686_21_gram1309_run0_eq (box27686_21_gram1309_run32_eq)

def box27686_21_gram1309 : Tree 12 := .close 50 0x98b69675978387a1967195718621762186b996b861a598a396a38193827391737692635287a18741a621862184a061a596a3819397839873a2738273527321738073a65363523270a940974087a35273a073914390436372a37163715371437170313270
private theorem box27686_21_gram1309_checked : box27686_21_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1307_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1309_run (by decide +kernel)

def box27686_21_gram1307 : Tree 12 := .split 23 0x984076928471a051503192a092a38493a98397835371a341a940984084a7a67587a3a273a07375a1a471a051a341 3 7 (59533549310976) box27686_21_gram1308 box27686_21_gram1309
private theorem box27686_21_gram1307_checked : box27686_21_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1305_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1307_run box27686_21_gram1307_left_eq box27686_21_gram1307_right_eq box27686_21_gram1308_checked box27686_21_gram1309_checked

def box27686_21_gram1305 : Tree 12 := .split 18 0x849398409740914084a7217380734031327087a384939143a471a3716371437197317031 1 10 (127832457398717) box27686_21_gram1306 box27686_21_gram1307
private theorem box27686_21_gram1305_checked : box27686_21_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1301_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1305_run box27686_21_gram1305_left_eq box27686_21_gram1305_right_eq box27686_21_gram1306_checked box27686_21_gram1307_checked

def box27686_21_gram1301 : Tree 12 := .split 2 0x92303270 1 7 (-82107188418115) box27686_21_gram1302 box27686_21_gram1305
private theorem box27686_21_gram1301_checked : box27686_21_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1291_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1301_run box27686_21_gram1301_left_eq box27686_21_gram1301_right_eq box27686_21_gram1302_checked box27686_21_gram1305_checked

def box27686_21_gram1291 : Tree 12 := .split 4 0xa051507375a1a941 3 7 (53600824158824) box27686_21_gram1292 box27686_21_gram1301
theorem box27686_21_gram1291_checked : box27686_21_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1290_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1291_run box27686_21_gram1291_left_eq box27686_21_gram1291_right_eq box27686_21_gram1292_checked box27686_21_gram1301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
