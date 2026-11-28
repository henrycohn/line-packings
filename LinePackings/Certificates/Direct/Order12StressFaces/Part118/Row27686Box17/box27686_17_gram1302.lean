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
private def box27686_17_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1288_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_17_gram1302_run0 : Option (Grid 12) := box27686_17_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1302_run0_eq : (box27686_17_gram1288_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_17_gram1302_run0 := by decide +kernel

private theorem box27686_17_gram1302_run : box27686_17_gram1288_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_17_gram1302_run0 :=
  box27686_17_gram1302_run0_eq

private def box27686_17_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1302_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1302_left : Option (Grid 12) := box27686_17_gram1302_leftRows.map Grid.ofRows
private theorem box27686_17_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1302_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1302_left := by decide +kernel

private def box27686_17_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1302_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1302_right : Option (Grid 12) := box27686_17_gram1302_rightRows.map Grid.ofRows
private theorem box27686_17_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1302_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1302_right := by decide +kernel

private def box27686_17_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1302_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_17_gram1303_run0 : Option (Grid 12) := box27686_17_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1303_run0_eq : (box27686_17_gram1302_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_17_gram1303_run0 := by decide +kernel

private theorem box27686_17_gram1303_run : box27686_17_gram1302_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_17_gram1303_run0 :=
  box27686_17_gram1303_run0_eq

private def box27686_17_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1303_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1303_left : Option (Grid 12) := box27686_17_gram1303_leftRows.map Grid.ofRows
private theorem box27686_17_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1303_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1303_left := by decide +kernel

private def box27686_17_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1303_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1303_right : Option (Grid 12) := box27686_17_gram1303_rightRows.map Grid.ofRows
private theorem box27686_17_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1303_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1303_right := by decide +kernel

private def box27686_17_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1303_left.bind (run row27686Orientation.signs 25 0x6372765332708493637295717051403132709840974084a787a3849380735073914375a1a471637153714371327175317031))).map Grid.toRows)
private def box27686_17_gram1304_run0 : Option (Grid 12) := box27686_17_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1304_run0_eq : (box27686_17_gram1303_left.bind (run row27686Orientation.signs 25 0x6372765332708493637295717051403132709840974084a787a3849380735073914375a1a471637153714371327175317031)) = box27686_17_gram1304_run0 := by decide +kernel

private theorem box27686_17_gram1304_run : box27686_17_gram1303_left.bind (run row27686Orientation.signs 25 0x6372765332708493637295717051403132709840974084a787a3849380735073914375a1a471637153714371327175317031) = box27686_17_gram1304_run0 :=
  box27686_17_gram1304_run0_eq

private def box27686_17_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1304_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1304_left : Option (Grid 12) := box27686_17_gram1304_leftRows.map Grid.ofRows
private theorem box27686_17_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1304_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1304_left := by decide +kernel

private def box27686_17_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1304_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1304_right : Option (Grid 12) := box27686_17_gram1304_rightRows.map Grid.ofRows
private theorem box27686_17_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1304_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1304_right := by decide +kernel

private def box27686_17_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1304_left.bind (run row27686Orientation.signs 32 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3879381939873a27352738073a65376536352a05150313270a9409840974087a390a3a983527353717051a341a940984084a7a67587a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1305_run0 : Option (Grid 12) := box27686_17_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1305_run0_eq : (box27686_17_gram1304_left.bind (run row27686Orientation.signs 32 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3879381939873a27352738073a65376536352a05150313270a9409840974087a390a3a983527353717051a341a940984084a7a67587a3a07375a1a471a051a341)) = box27686_17_gram1305_run0 := by decide +kernel

private def box27686_17_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1305_run0.bind (run row27686Orientation.signs 31 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3))).map Grid.toRows)
private def box27686_17_gram1305_run32 : Option (Grid 12) := box27686_17_gram1305_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1305_run32_eq : (box27686_17_gram1305_run0.bind (run row27686Orientation.signs 31 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3)) = box27686_17_gram1305_run32 := by decide +kernel

private theorem box27686_17_gram1305_run : box27686_17_gram1304_left.bind (run row27686Orientation.signs 63 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3879381939873a27352738073a65376536352a05150313270a9409840974087a390a3a983527353717051a341a940984084a7a67587a3a07375a1a471a051a341) = box27686_17_gram1305_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3879381939873a27352738073a65376536352a05150313270a9409840974087a390a3a983527353717051a341a940984084a7a67587a3a07375a1a471a051a341 box27686_17_gram1305_run0_eq (box27686_17_gram1305_run32_eq)

def box27686_17_gram1305 : Tree 12 := .close 63 0x926596a395a3a983a653a3829562967182617621632186b963a996b861a596a3a9836352a621862198a092a082a032a021a0a94086b982a761a596a390a3879381939873a27352738073a65376536352a05150313270a9409840974087a390a3a983527353717051a341a940984084a7a67587a3a07375a1a471a051a341
private theorem box27686_17_gram1305_checked : box27686_17_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1304_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1305_run (by decide +kernel)

private def box27686_17_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1304_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0a9409840974084a743a761a5a37587a3a2732173a073a65376539143635254715371a4517051a3415431403132a043a7a675a375a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1306_run0 : Option (Grid 12) := box27686_17_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1306_run0_eq : (box27686_17_gram1304_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0a9409840974084a743a761a5a37587a3a2732173a073a65376539143635254715371a4517051a3415431403132a043a7a675a375a273527375a1a471a051a341)) = box27686_17_gram1306_run0 := by decide +kernel

private def box27686_17_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1306_run0.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0))).map Grid.toRows)
private def box27686_17_gram1306_run32 : Option (Grid 12) := box27686_17_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1306_run32_eq : (box27686_17_gram1306_run0.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0)) = box27686_17_gram1306_run32 := by decide +kernel

private theorem box27686_17_gram1306_run : box27686_17_gram1304_right.bind (run row27686Orientation.signs 64 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0a9409840974084a743a761a5a37587a3a2732173a073a65376539143635254715371a4517051a3415431403132a043a7a675a375a273527375a1a471a051a341) = box27686_17_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0a9409840974084a743a761a5a37587a3a2732173a073a65376539143635254715371a4517051a3415431403132a043a7a675a375a273527375a1a471a051a341 box27686_17_gram1306_run0_eq (box27686_17_gram1306_run32_eq)

def box27686_17_gram1306 : Tree 12 := .close 64 0x96b898b696758621762182a098409740954086b984a782a761a5967587a396a390a38793849381939873a273217380739543a341543150314031a621762132a0a9409840974084a743a761a5a37587a3a2732173a073a65376539143635254715371a4517051a3415431403132a043a7a675a375a273527375a1a471a051a341
private theorem box27686_17_gram1306_checked : box27686_17_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1304_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1306_run (by decide +kernel)

def box27686_17_gram1304 : Tree 12 := .split 25 0x6372765332708493637295717051403132709840974084a787a3849380735073914375a1a471637153714371327175317031 1 10 (149506922515527) box27686_17_gram1305 box27686_17_gram1306
private theorem box27686_17_gram1304_checked : box27686_17_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1303_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1304_run box27686_17_gram1304_left_eq box27686_17_gram1304_right_eq box27686_17_gram1305_checked box27686_17_gram1306_checked

private def box27686_17_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1303_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031))).map Grid.toRows)
private def box27686_17_gram1307_run0 : Option (Grid 12) := box27686_17_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1307_run0_eq : (box27686_17_gram1303_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031)) = box27686_17_gram1307_run0 := by decide +kernel

private theorem box27686_17_gram1307_run : box27686_17_gram1303_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031) = box27686_17_gram1307_run0 :=
  box27686_17_gram1307_run0_eq

private def box27686_17_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1307_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1307_left : Option (Grid 12) := box27686_17_gram1307_leftRows.map Grid.ofRows
private theorem box27686_17_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1307_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1307_left := by decide +kernel

private def box27686_17_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1307_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1307_right : Option (Grid 12) := box27686_17_gram1307_rightRows.map Grid.ofRows
private theorem box27686_17_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1307_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1307_right := by decide +kernel

private def box27686_17_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1307_left.bind (run row27686Orientation.signs 16 0x98408493765363724031984084a743a787a380a35371a341a67575a1a471a051))).map Grid.toRows)
private def box27686_17_gram1308_run0 : Option (Grid 12) := box27686_17_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1308_run0_eq : (box27686_17_gram1307_left.bind (run row27686Orientation.signs 16 0x98408493765363724031984084a743a787a380a35371a341a67575a1a471a051)) = box27686_17_gram1308_run0 := by decide +kernel

private theorem box27686_17_gram1308_run : box27686_17_gram1307_left.bind (run row27686Orientation.signs 16 0x98408493765363724031984084a743a787a380a35371a341a67575a1a471a051) = box27686_17_gram1308_run0 :=
  box27686_17_gram1308_run0_eq

private def box27686_17_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1308_run0 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1308_left : Option (Grid 12) := box27686_17_gram1308_leftRows.map Grid.ofRows
private theorem box27686_17_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1308_run0 0 0 3 7 (69996071929783) false = box27686_17_gram1308_left := by decide +kernel

private def box27686_17_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1308_run0 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1308_right : Option (Grid 12) := box27686_17_gram1308_rightRows.map Grid.ofRows
private theorem box27686_17_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1308_run0 0 0 3 7 (69996071929783) true = box27686_17_gram1308_right := by decide +kernel

private def box27686_17_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1308_left.bind (run row27686Orientation.signs 32 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a621862132a0a940974082a761a587a3879381939873a27382732173a653914390436352a051a341503140313270974043a787a3527390436372a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1309_run0 : Option (Grid 12) := box27686_17_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1309_run0_eq : (box27686_17_gram1308_left.bind (run row27686Orientation.signs 32 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a621862132a0a940974082a761a587a3879381939873a27382732173a653914390436352a051a341503140313270974043a787a3527390436372a3715371437170313270)) = box27686_17_gram1309_run0 := by decide +kernel

private def box27686_17_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1309_run0.bind (run row27686Orientation.signs 22 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a6218621))).map Grid.toRows)
private def box27686_17_gram1309_run32 : Option (Grid 12) := box27686_17_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1309_run32_eq : (box27686_17_gram1309_run0.bind (run row27686Orientation.signs 22 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a6218621)) = box27686_17_gram1309_run32 := by decide +kernel

private theorem box27686_17_gram1309_run : box27686_17_gram1308_left.bind (run row27686Orientation.signs 54 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a621862132a0a940974082a761a587a3879381939873a27382732173a653914390436352a051a341503140313270974043a787a3527390436372a3715371437170313270) = box27686_17_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a621862132a0a940974082a761a587a3879381939873a27382732173a653914390436352a051a341503140313270974043a787a3527390436372a3715371437170313270 box27686_17_gram1309_run0_eq (box27686_17_gram1309_run32_eq)

def box27686_17_gram1309 : Tree 12 := .close 54 0x976597a395a375a3a983a38296718261a341762186b996b843a796a561a58193a983987382739571a621862132a0a940974082a761a587a3879381939873a27382732173a653914390436352a051a341503140313270974043a787a3527390436372a3715371437170313270
private theorem box27686_17_gram1309_checked : box27686_17_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1308_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1309_run (by decide +kernel)

private def box27686_17_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1308_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740849381939873a27352732173807391439043a05187415031403184a032a03270974043a787a384938193a983a0738073914390436372a3716371537143717031))).map Grid.toRows)
private def box27686_17_gram1310_run0 : Option (Grid 12) := box27686_17_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1310_run0_eq : (box27686_17_gram1308_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740849381939873a27352732173807391439043a05187415031403184a032a03270974043a787a384938193a983a0738073914390436372a3716371537143717031)) = box27686_17_gram1310_run0 := by decide +kernel

private def box27686_17_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1310_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740))).map Grid.toRows)
private def box27686_17_gram1310_run32 : Option (Grid 12) := box27686_17_gram1310_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1310_run32_eq : (box27686_17_gram1310_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740)) = box27686_17_gram1310_run32 := by decide +kernel

private theorem box27686_17_gram1310_run : box27686_17_gram1308_right.bind (run row27686Orientation.signs 64 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740849381939873a27352732173807391439043a05187415031403184a032a03270974043a787a384938193a983a0738073914390436372a3716371537143717031) = box27686_17_gram1310_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740849381939873a27352732173807391439043a05187415031403184a032a03270974043a787a384938193a983a0738073914390436372a3716371537143717031 box27686_17_gram1310_run0_eq (box27686_17_gram1310_run32_eq)

def box27686_17_gram1310 : Tree 12 := .close 64 0x9762769196719761762196b861a5978387a1a6218621984086b982a761a596a392a381939873a27382738073a6539672635287a1874184a092a032a0a9409740849381939873a27352732173807391439043a05187415031403184a032a03270974043a787a384938193a983a0738073914390436372a3716371537143717031
private theorem box27686_17_gram1310_checked : box27686_17_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1308_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1310_run (by decide +kernel)

def box27686_17_gram1308 : Tree 12 := .split 16 0x98408493765363724031984084a743a787a380a35371a341a67575a1a471a051 3 7 (69996071929783) box27686_17_gram1309 box27686_17_gram1310
private theorem box27686_17_gram1308_checked : box27686_17_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1307_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1308_run box27686_17_gram1308_left_eq box27686_17_gram1308_right_eq box27686_17_gram1309_checked box27686_17_gram1310_checked

private def box27686_17_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1307_right.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273a653635287a1637280a352732173807376536372a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a341))).map Grid.toRows)
private def box27686_17_gram1311_run0 : Option (Grid 12) := box27686_17_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1311_run0_eq : (box27686_17_gram1307_right.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273a653635287a1637280a352732173807376536372a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a341)) = box27686_17_gram1311_run0 := by decide +kernel

private def box27686_17_gram1311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1311_run0.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273))).map Grid.toRows)
private def box27686_17_gram1311_run32 : Option (Grid 12) := box27686_17_gram1311_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1311_run32_eq : (box27686_17_gram1311_run0.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273)) = box27686_17_gram1311_run32 := by decide +kernel

private def box27686_17_gram1311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1311_run32.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a2738273))).map Grid.toRows)
private def box27686_17_gram1311_run64 : Option (Grid 12) := box27686_17_gram1311_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1311_run64_eq : (box27686_17_gram1311_run32.bind (run row27686Orientation.signs 32 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a2738273)) = box27686_17_gram1311_run64 := by decide +kernel

private def box27686_17_gram1311_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1311_run64.bind (run row27686Orientation.signs 18 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a5))).map Grid.toRows)
private def box27686_17_gram1311_run96 : Option (Grid 12) := box27686_17_gram1311_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1311_run96_eq : (box27686_17_gram1311_run64.bind (run row27686Orientation.signs 18 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a5)) = box27686_17_gram1311_run96 := by decide +kernel

private theorem box27686_17_gram1311_run : box27686_17_gram1307_right.bind (run row27686Orientation.signs 114 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273a653635287a1637280a352732173807376536372a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a341) = box27686_17_gram1311_run96 :=
  run_from_eq row27686Orientation.signs 32 82 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273a653635287a1637280a352732173807376536372a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a341 box27686_17_gram1311_run0_eq (run_from_eq row27686Orientation.signs 32 50 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273 box27686_17_gram1311_run32_eq (run_from_eq row27686Orientation.signs 32 18 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a2738273 box27686_17_gram1311_run64_eq (box27686_17_gram1311_run96_eq)))

private def box27686_17_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1311_run96 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1311_left : Option (Grid 12) := box27686_17_gram1311_leftRows.map Grid.ofRows
private theorem box27686_17_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1311_run96 0 0 3 7 (69996071929783) false = box27686_17_gram1311_left := by decide +kernel

private def box27686_17_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1311_run96 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1311_right : Option (Grid 12) := box27686_17_gram1311_rightRows.map Grid.ofRows
private theorem box27686_17_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1311_run96 0 0 3 7 (69996071929783) true = box27686_17_gram1311_right := by decide +kernel

private def box27686_17_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1311_left.bind (run row27686Orientation.signs 11 0x8691862186b996b898b6819398738273914343718621))).map Grid.toRows)
private def box27686_17_gram1312_run0 : Option (Grid 12) := box27686_17_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1312_run0_eq : (box27686_17_gram1311_left.bind (run row27686Orientation.signs 11 0x8691862186b996b898b6819398738273914343718621)) = box27686_17_gram1312_run0 := by decide +kernel

private theorem box27686_17_gram1312_run : box27686_17_gram1311_left.bind (run row27686Orientation.signs 11 0x8691862186b996b898b6819398738273914343718621) = box27686_17_gram1312_run0 :=
  box27686_17_gram1312_run0_eq

def box27686_17_gram1312 : Tree 12 := .close 11 0x8691862186b996b898b6819398738273914343718621
private theorem box27686_17_gram1312_checked : box27686_17_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1311_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1312_run (by decide +kernel)

private def box27686_17_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1311_right.bind (run row27686Orientation.signs 18 0x816286918261213086b996b832a798b661a581938273a6719671a3718621762132709840))).map Grid.toRows)
private def box27686_17_gram1313_run0 : Option (Grid 12) := box27686_17_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1313_run0_eq : (box27686_17_gram1311_right.bind (run row27686Orientation.signs 18 0x816286918261213086b996b832a798b661a581938273a6719671a3718621762132709840)) = box27686_17_gram1313_run0 := by decide +kernel

private theorem box27686_17_gram1313_run : box27686_17_gram1311_right.bind (run row27686Orientation.signs 18 0x816286918261213086b996b832a798b661a581938273a6719671a3718621762132709840) = box27686_17_gram1313_run0 :=
  box27686_17_gram1313_run0_eq

def box27686_17_gram1313 : Tree 12 := .close 18 0x816286918261213086b996b832a798b661a581938273a6719671a3718621762132709840
private theorem box27686_17_gram1313_checked : box27686_17_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1311_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1313_run (by decide +kernel)

def box27686_17_gram1311 : Tree 12 := .split 114 0x86b996b884a798b661a5819380a28732a6719671826186217621984086b984a798b661a58193827380738732a6719671826186217621984086b984a798b661a58193217380738732a67196718261a6518621762132a0984086b984a761a58193a273827387a196718261a651a6218621762132a0984061a58193a273827321738073a62132a0984084a761a587a1a62161a58193a273a62132a0984084a761a58493a273a653635287a1637280a352732173807376536372a051503132709840974084a732a787a38073765391439043637253717051a341403143a7a67575a1a471a341 3 7 (69996071929783) box27686_17_gram1312 box27686_17_gram1313
private theorem box27686_17_gram1311_checked : box27686_17_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1307_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1311_run box27686_17_gram1311_left_eq box27686_17_gram1311_right_eq box27686_17_gram1312_checked box27686_17_gram1313_checked

def box27686_17_gram1307 : Tree 12 := .split 6 0x503132705073537143717031 1 10 (149506922515527) box27686_17_gram1308 box27686_17_gram1311
private theorem box27686_17_gram1307_checked : box27686_17_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1303_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1307_run box27686_17_gram1307_left_eq box27686_17_gram1307_right_eq box27686_17_gram1308_checked box27686_17_gram1311_checked

def box27686_17_gram1303 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-80379861973071) box27686_17_gram1304 box27686_17_gram1307
private theorem box27686_17_gram1303_checked : box27686_17_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1302_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1303_run box27686_17_gram1303_left_eq box27686_17_gram1303_right_eq box27686_17_gram1304_checked box27686_17_gram1307_checked

private def box27686_17_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1302_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_17_gram1314_run0 : Option (Grid 12) := box27686_17_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1314_run0_eq : (box27686_17_gram1302_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_17_gram1314_run0 := by decide +kernel

private theorem box27686_17_gram1314_run : box27686_17_gram1302_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_17_gram1314_run0 :=
  box27686_17_gram1314_run0_eq

private def box27686_17_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1314_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1314_left : Option (Grid 12) := box27686_17_gram1314_leftRows.map Grid.ofRows
private theorem box27686_17_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1314_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1314_left := by decide +kernel

private def box27686_17_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1314_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1314_right : Option (Grid 12) := box27686_17_gram1314_rightRows.map Grid.ofRows
private theorem box27686_17_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1314_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1314_right := by decide +kernel

private def box27686_17_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1314_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_17_gram1315_run0 : Option (Grid 12) := box27686_17_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1315_run0_eq : (box27686_17_gram1314_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_17_gram1315_run0 := by decide +kernel

private theorem box27686_17_gram1315_run : box27686_17_gram1314_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_17_gram1315_run0 :=
  box27686_17_gram1315_run0_eq

def box27686_17_gram1315 : Tree 12 := .close 2 0x71a57531
private theorem box27686_17_gram1315_checked : box27686_17_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1314_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1315_run (by decide +kernel)

private def box27686_17_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1314_right.bind (run row27686Orientation.signs 15 0x6372543143a7765363723270537170515031807375a1a471a37153717031))).map Grid.toRows)
private def box27686_17_gram1316_run0 : Option (Grid 12) := box27686_17_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1316_run0_eq : (box27686_17_gram1314_right.bind (run row27686Orientation.signs 15 0x6372543143a7765363723270537170515031807375a1a471a37153717031)) = box27686_17_gram1316_run0 := by decide +kernel

private theorem box27686_17_gram1316_run : box27686_17_gram1314_right.bind (run row27686Orientation.signs 15 0x6372543143a7765363723270537170515031807375a1a471a37153717031) = box27686_17_gram1316_run0 :=
  box27686_17_gram1316_run0_eq

private def box27686_17_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1316_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1316_left : Option (Grid 12) := box27686_17_gram1316_leftRows.map Grid.ofRows
private theorem box27686_17_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1316_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1316_left := by decide +kernel

private def box27686_17_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1316_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1316_right : Option (Grid 12) := box27686_17_gram1316_rightRows.map Grid.ofRows
private theorem box27686_17_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1316_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1316_right := by decide +kernel

private def box27686_17_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1316_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a584938193a62198a082a0a94061a58073a65391436352a4515431403121a043a787a3a273527321736372a3514351a05150313270765354715371705175a1a471))).map Grid.toRows)
private def box27686_17_gram1317_run0 : Option (Grid 12) := box27686_17_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1317_run0_eq : (box27686_17_gram1316_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a584938193a62198a082a0a94061a58073a65391436352a4515431403121a043a787a3a273527321736372a3514351a05150313270765354715371705175a1a471)) = box27686_17_gram1317_run0 := by decide +kernel

private def box27686_17_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1317_run0.bind (run row27686Orientation.signs 29 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a5))).map Grid.toRows)
private def box27686_17_gram1317_run32 : Option (Grid 12) := box27686_17_gram1317_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1317_run32_eq : (box27686_17_gram1317_run0.bind (run row27686Orientation.signs 29 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a5)) = box27686_17_gram1317_run32 := by decide +kernel

private theorem box27686_17_gram1317_run : box27686_17_gram1316_left.bind (run row27686Orientation.signs 61 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a584938193a62198a082a0a94061a58073a65391436352a4515431403121a043a787a3a273527321736372a3514351a05150313270765354715371705175a1a471) = box27686_17_gram1317_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a584938193a62198a082a0a94061a58073a65391436352a4515431403121a043a787a3a273527321736372a3514351a05150313270765354715371705175a1a471 box27686_17_gram1317_run0_eq (box27686_17_gram1317_run32_eq)

def box27686_17_gram1317 : Tree 12 := .close 61 0xa283a273a382826186b996b898b661a58193a671967186217621984086b9967561758193954391439671957182618621762184a0974043a761a584938193a62198a082a0a94061a58073a65391436352a4515431403121a043a787a3a273527321736372a3514351a05150313270765354715371705175a1a471
private theorem box27686_17_gram1317_checked : box27686_17_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1316_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1317_run (by decide +kernel)

private def box27686_17_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1316_right.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a761a58493765391439043635254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051))).map Grid.toRows)
private def box27686_17_gram1318_run0 : Option (Grid 12) := box27686_17_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1318_run0_eq : (box27686_17_gram1316_right.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a761a58493765391439043635254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051)) = box27686_17_gram1318_run0 := by decide +kernel

private def box27686_17_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1318_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740))).map Grid.toRows)
private def box27686_17_gram1318_run32 : Option (Grid 12) := box27686_17_gram1318_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1318_run32_eq : (box27686_17_gram1318_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740)) = box27686_17_gram1318_run32 := by decide +kernel

private def box27686_17_gram1318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1318_run32.bind (run row27686Orientation.signs 9 0x8621213086b996b898b661a5967581938273))).map Grid.toRows)
private def box27686_17_gram1318_run64 : Option (Grid 12) := box27686_17_gram1318_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1318_run64_eq : (box27686_17_gram1318_run32.bind (run row27686Orientation.signs 9 0x8621213086b996b898b661a5967581938273)) = box27686_17_gram1318_run64 := by decide +kernel

private theorem box27686_17_gram1318_run : box27686_17_gram1316_right.bind (run row27686Orientation.signs 73 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a761a58493765391439043635254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051) = box27686_17_gram1318_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a761a58493765391439043635254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051 box27686_17_gram1318_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740 box27686_17_gram1318_run32_eq (box27686_17_gram1318_run64_eq))

def box27686_17_gram1318 : Tree 12 := .close 73 0x8621213086b996b898b661a5967581938273a671a6218621762132a0984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a761a58493765391439043635254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051
private theorem box27686_17_gram1318_checked : box27686_17_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1316_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1318_run (by decide +kernel)

def box27686_17_gram1316 : Tree 12 := .split 15 0x6372543143a7765363723270537170515031807375a1a471a37153717031 1 10 (149506922515527) box27686_17_gram1317 box27686_17_gram1318
private theorem box27686_17_gram1316_checked : box27686_17_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1314_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1316_run box27686_17_gram1316_left_eq box27686_17_gram1316_right_eq box27686_17_gram1317_checked box27686_17_gram1318_checked

def box27686_17_gram1314 : Tree 12 := .split 3 0x507332717531 1 7 (-80379861973071) box27686_17_gram1315 box27686_17_gram1316
private theorem box27686_17_gram1314_checked : box27686_17_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1302_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1314_run box27686_17_gram1314_left_eq box27686_17_gram1314_right_eq box27686_17_gram1315_checked box27686_17_gram1316_checked

def box27686_17_gram1302 : Tree 12 := .split 2 0x75a1a471 3 7 (75957669076354) box27686_17_gram1303 box27686_17_gram1314
theorem box27686_17_gram1302_checked : box27686_17_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1302_run box27686_17_gram1302_left_eq box27686_17_gram1302_right_eq box27686_17_gram1303_checked box27686_17_gram1314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
