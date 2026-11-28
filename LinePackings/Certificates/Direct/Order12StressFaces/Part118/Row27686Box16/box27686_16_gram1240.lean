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
private def box27686_16_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1226_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_16_gram1240_run0 : Option (Grid 12) := box27686_16_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1240_run0_eq : (box27686_16_gram1226_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_16_gram1240_run0 := by decide +kernel

private theorem box27686_16_gram1240_run : box27686_16_gram1226_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_16_gram1240_run0 :=
  box27686_16_gram1240_run0_eq

private def box27686_16_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1240_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1240_left : Option (Grid 12) := box27686_16_gram1240_leftRows.map Grid.ofRows
private theorem box27686_16_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1240_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1240_left := by decide +kernel

private def box27686_16_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1240_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1240_right : Option (Grid 12) := box27686_16_gram1240_rightRows.map Grid.ofRows
private theorem box27686_16_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1240_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1240_right := by decide +kernel

private def box27686_16_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1240_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_16_gram1241_run0 : Option (Grid 12) := box27686_16_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1241_run0_eq : (box27686_16_gram1240_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_16_gram1241_run0 := by decide +kernel

private theorem box27686_16_gram1241_run : box27686_16_gram1240_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_16_gram1241_run0 :=
  box27686_16_gram1241_run0_eq

private def box27686_16_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1241_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1241_left : Option (Grid 12) := box27686_16_gram1241_leftRows.map Grid.ofRows
private theorem box27686_16_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1241_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1241_left := by decide +kernel

private def box27686_16_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1241_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1241_right : Option (Grid 12) := box27686_16_gram1241_rightRows.map Grid.ofRows
private theorem box27686_16_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1241_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1241_right := by decide +kernel

private def box27686_16_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1241_left.bind (run row27686Orientation.signs 26 0x637284937653637250313270957153717051543140319840974084a787a3849380735073914375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_16_gram1242_run0 : Option (Grid 12) := box27686_16_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1242_run0_eq : (box27686_16_gram1241_left.bind (run row27686Orientation.signs 26 0x637284937653637250313270957153717051543140319840974084a787a3849380735073914375a1a47163714371327175317031)) = box27686_16_gram1242_run0 := by decide +kernel

private theorem box27686_16_gram1242_run : box27686_16_gram1241_left.bind (run row27686Orientation.signs 26 0x637284937653637250313270957153717051543140319840974084a787a3849380735073914375a1a47163714371327175317031) = box27686_16_gram1242_run0 :=
  box27686_16_gram1242_run0_eq

private def box27686_16_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1242_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1242_left : Option (Grid 12) := box27686_16_gram1242_leftRows.map Grid.ofRows
private theorem box27686_16_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1242_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1242_left := by decide +kernel

private def box27686_16_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1242_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1242_right : Option (Grid 12) := box27686_16_gram1242_rightRows.map Grid.ofRows
private theorem box27686_16_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1242_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1242_right := by decide +kernel

private def box27686_16_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1242_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3879381939873a2738073a6536352a05150313270a940974087a390a3a98352736372547153717051a34132a0a940984084a7a67587a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1243_run0 : Option (Grid 12) := box27686_16_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1243_run0_eq : (box27686_16_gram1242_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3879381939873a2738073a6536352a05150313270a940974087a390a3a98352736372547153717051a34132a0a940984084a7a67587a3a27375a1a471a051a341)) = box27686_16_gram1243_run0 := by decide +kernel

private def box27686_16_gram1243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1243_run0.bind (run row27686Orientation.signs 20 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3))).map Grid.toRows)
private def box27686_16_gram1243_run32 : Option (Grid 12) := box27686_16_gram1243_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1243_run32_eq : (box27686_16_gram1243_run0.bind (run row27686Orientation.signs 20 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3)) = box27686_16_gram1243_run32 := by decide +kernel

private theorem box27686_16_gram1243_run : box27686_16_gram1242_left.bind (run row27686Orientation.signs 52 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3879381939873a2738073a6536352a05150313270a940974087a390a3a98352736372547153717051a34132a0a940984084a7a67587a3a27375a1a471a051a341) = box27686_16_gram1243_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3879381939873a2738073a6536352a05150313270a940974087a390a3a98352736372547153717051a34132a0a940984084a7a67587a3a27375a1a471a051a341 box27686_16_gram1243_run0_eq (box27686_16_gram1243_run32_eq)

def box27686_16_gram1243 : Tree 12 := .close 52 0x81628132826132a086b996b896a561a5a621862198a082a021a0a940954086b982a761a596a390a3879381939873a2738073a6536352a05150313270a940974087a390a3a98352736372547153717051a34132a0a940984084a7a67587a3a27375a1a471a051a341
private theorem box27686_16_gram1243_checked : box27686_16_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1242_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1243_run (by decide +kernel)

private def box27686_16_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1242_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a621762132a0a94098409740954084a743a761a587a390a3a2732173a6537653635254715371a4517051a3415431403132a0a94043a7a273527375a1a471a451a051a341))).map Grid.toRows)
private def box27686_16_gram1244_run0 : Option (Grid 12) := box27686_16_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1244_run0_eq : (box27686_16_gram1242_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a621762132a0a94098409740954084a743a761a587a390a3a2732173a6537653635254715371a4517051a3415431403132a0a94043a7a273527375a1a471a451a051a341)) = box27686_16_gram1244_run0 := by decide +kernel

private def box27686_16_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1244_run0.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a6217621))).map Grid.toRows)
private def box27686_16_gram1244_run32 : Option (Grid 12) := box27686_16_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1244_run32_eq : (box27686_16_gram1244_run0.bind (run row27686Orientation.signs 32 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a6217621)) = box27686_16_gram1244_run32 := by decide +kernel

private def box27686_16_gram1244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1244_run32.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_16_gram1244_run64 : Option (Grid 12) := box27686_16_gram1244_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1244_run64_eq : (box27686_16_gram1244_run32.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_16_gram1244_run64 := by decide +kernel

private theorem box27686_16_gram1244_run : box27686_16_gram1242_right.bind (run row27686Orientation.signs 65 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a621762132a0a94098409740954084a743a761a587a390a3a2732173a6537653635254715371a4517051a3415431403132a0a94043a7a273527375a1a471a451a051a341) = box27686_16_gram1244_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a621762132a0a94098409740954084a743a761a587a390a3a2732173a6537653635254715371a4517051a3415431403132a0a94043a7a273527375a1a471a451a051a341 box27686_16_gram1244_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a6217621 box27686_16_gram1244_run32_eq (box27686_16_gram1244_run64_eq))

def box27686_16_gram1244 : Tree 12 := .close 65 0x96b898b696758621762182a098409740954086b984a782a761a5967587a390a38793849381939873a27321738073954391439671a351a341543150314031a621762132a0a94098409740954084a743a761a587a390a3a2732173a6537653635254715371a4517051a3415431403132a0a94043a7a273527375a1a471a451a051a341
private theorem box27686_16_gram1244_checked : box27686_16_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1244_run (by decide +kernel)

def box27686_16_gram1242 : Tree 12 := .split 26 0x637284937653637250313270957153717051543140319840974084a787a3849380735073914375a1a47163714371327175317031 1 10 (149210258988269) box27686_16_gram1243 box27686_16_gram1244
private theorem box27686_16_gram1242_checked : box27686_16_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1241_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1242_run box27686_16_gram1242_left_eq box27686_16_gram1242_right_eq box27686_16_gram1243_checked box27686_16_gram1244_checked

private def box27686_16_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1241_right.bind (run row27686Orientation.signs 8 0x503132705073a4716371537143717031))).map Grid.toRows)
private def box27686_16_gram1245_run0 : Option (Grid 12) := box27686_16_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1245_run0_eq : (box27686_16_gram1241_right.bind (run row27686Orientation.signs 8 0x503132705073a4716371537143717031)) = box27686_16_gram1245_run0 := by decide +kernel

private theorem box27686_16_gram1245_run : box27686_16_gram1241_right.bind (run row27686Orientation.signs 8 0x503132705073a4716371537143717031) = box27686_16_gram1245_run0 :=
  box27686_16_gram1245_run0_eq

private def box27686_16_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1245_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1245_left : Option (Grid 12) := box27686_16_gram1245_leftRows.map Grid.ofRows
private theorem box27686_16_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1245_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1245_left := by decide +kernel

private def box27686_16_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1245_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1245_right : Option (Grid 12) := box27686_16_gram1245_rightRows.map Grid.ofRows
private theorem box27686_16_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1245_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1245_right := by decide +kernel

private def box27686_16_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1245_left.bind (run row27686Orientation.signs 21 0x807376536372403184a743a787a38493a341a940984084a743a7a67587a380a387a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1246_run0 : Option (Grid 12) := box27686_16_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1246_run0_eq : (box27686_16_gram1245_left.bind (run row27686Orientation.signs 21 0x807376536372403184a743a787a38493a341a940984084a743a7a67587a380a387a175a1a471a371a051)) = box27686_16_gram1246_run0 := by decide +kernel

private theorem box27686_16_gram1246_run : box27686_16_gram1245_left.bind (run row27686Orientation.signs 21 0x807376536372403184a743a787a38493a341a940984084a743a7a67587a380a387a175a1a471a371a051) = box27686_16_gram1246_run0 :=
  box27686_16_gram1246_run0_eq

private def box27686_16_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1246_run0 0 0 3 7 (69647262103504) false).map Grid.toRows)
private def box27686_16_gram1246_left : Option (Grid 12) := box27686_16_gram1246_leftRows.map Grid.ofRows
private theorem box27686_16_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1246_run0 0 0 3 7 (69647262103504) false = box27686_16_gram1246_left := by decide +kernel

private def box27686_16_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1246_run0 0 0 3 7 (69647262103504) true).map Grid.toRows)
private def box27686_16_gram1246_right : Option (Grid 12) := box27686_16_gram1246_rightRows.map Grid.ofRows
private theorem box27686_16_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1246_run0 0 0 3 7 (69647262103504) true = box27686_16_gram1246_right := by decide +kernel

private def box27686_16_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1246_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a6539143904396726352a0518741a3415031403184a03270a940974043a787a392a384938193a983a273527380737653914390436372a37153714371703132709840))).map Grid.toRows)
private def box27686_16_gram1247_run0 : Option (Grid 12) := box27686_16_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1247_run0_eq : (box27686_16_gram1246_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a6539143904396726352a0518741a3415031403184a03270a940974043a787a392a384938193a983a273527380737653914390436372a37153714371703132709840)) = box27686_16_gram1247_run0 := by decide +kernel

private def box27686_16_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1247_run0.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a653))).map Grid.toRows)
private def box27686_16_gram1247_run32 : Option (Grid 12) := box27686_16_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1247_run32_eq : (box27686_16_gram1247_run0.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a653)) = box27686_16_gram1247_run32 := by decide +kernel

private theorem box27686_16_gram1247_run : box27686_16_gram1246_left.bind (run row27686Orientation.signs 64 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a6539143904396726352a0518741a3415031403184a03270a940974043a787a392a384938193a983a273527380737653914390436372a37153714371703132709840) = box27686_16_gram1247_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a6539143904396726352a0518741a3415031403184a03270a940974043a787a392a384938193a983a273527380737653914390436372a37153714371703132709840 box27686_16_gram1247_run0_eq (box27686_16_gram1247_run32_eq)

def box27686_16_gram1247 : Tree 12 := .close 64 0x826186b996b896a561a58193a9839873827391439571a341a621862132a0a940974086b943a782a761a587a396a382a38193a98397839873a27382732173a6539143904396726352a0518741a3415031403184a03270a940974043a787a392a384938193a983a273527380737653914390436372a37153714371703132709840
private theorem box27686_16_gram1247_checked : box27686_16_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1246_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1247_run (by decide +kernel)

private def box27686_16_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1246_right.bind (run row27686Orientation.signs 32 0x409898b696758621762184a086b982a761a596a3987382738073a65376539672635287a195718741a940974092a384938193a2735273217376539843914390436372a0515031403198a084a092a032a03270a94043a7a0738073a371637153717031))).map Grid.toRows)
private def box27686_16_gram1248_run0 : Option (Grid 12) := box27686_16_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1248_run0_eq : (box27686_16_gram1246_right.bind (run row27686Orientation.signs 32 0x409898b696758621762184a086b982a761a596a3987382738073a65376539672635287a195718741a940974092a384938193a2735273217376539843914390436372a0515031403198a084a092a032a03270a94043a7a0738073a371637153717031)) = box27686_16_gram1248_run0 := by decide +kernel

private def box27686_16_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1248_run0.bind (run row27686Orientation.signs 17 0x409898b696758621762184a086b982a761a596a3987382738073a653765396726352))).map Grid.toRows)
private def box27686_16_gram1248_run32 : Option (Grid 12) := box27686_16_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1248_run32_eq : (box27686_16_gram1248_run0.bind (run row27686Orientation.signs 17 0x409898b696758621762184a086b982a761a596a3987382738073a653765396726352)) = box27686_16_gram1248_run32 := by decide +kernel

private theorem box27686_16_gram1248_run : box27686_16_gram1246_right.bind (run row27686Orientation.signs 49 0x409898b696758621762184a086b982a761a596a3987382738073a65376539672635287a195718741a940974092a384938193a2735273217376539843914390436372a0515031403198a084a092a032a03270a94043a7a0738073a371637153717031) = box27686_16_gram1248_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696758621762184a086b982a761a596a3987382738073a65376539672635287a195718741a940974092a384938193a2735273217376539843914390436372a0515031403198a084a092a032a03270a94043a7a0738073a371637153717031 box27686_16_gram1248_run0_eq (box27686_16_gram1248_run32_eq)

def box27686_16_gram1248 : Tree 12 := .close 49 0x409898b696758621762184a086b982a761a596a3987382738073a65376539672635287a195718741a940974092a384938193a2735273217376539843914390436372a0515031403198a084a092a032a03270a94043a7a0738073a371637153717031
private theorem box27686_16_gram1248_checked : box27686_16_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1246_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1248_run (by decide +kernel)

def box27686_16_gram1246 : Tree 12 := .split 21 0x807376536372403184a743a787a38493a341a940984084a743a7a67587a380a387a175a1a471a371a051 3 7 (69647262103504) box27686_16_gram1247 box27686_16_gram1248
private theorem box27686_16_gram1246_checked : box27686_16_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1245_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1246_run box27686_16_gram1246_left_eq box27686_16_gram1246_right_eq box27686_16_gram1247_checked box27686_16_gram1248_checked

private def box27686_16_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1245_right.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0984080a38493a27352736372a051503132709840974084a732a787a39143904376a2547153717051a3415431403143a7a675a273807387a175a182a1a471a341))).map Grid.toRows)
private def box27686_16_gram1249_run0 : Option (Grid 12) := box27686_16_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1249_run0_eq : (box27686_16_gram1245_right.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0984080a38493a27352736372a051503132709840974084a732a787a39143904376a2547153717051a3415431403143a7a675a273807387a175a182a1a471a341)) = box27686_16_gram1249_run0 := by decide +kernel

private def box27686_16_gram1249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1249_run0.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0))).map Grid.toRows)
private def box27686_16_gram1249_run32 : Option (Grid 12) := box27686_16_gram1249_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1249_run32_eq : (box27686_16_gram1249_run0.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0)) = box27686_16_gram1249_run32 := by decide +kernel

private def box27686_16_gram1249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1249_run32.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a7))).map Grid.toRows)
private def box27686_16_gram1249_run64 : Option (Grid 12) := box27686_16_gram1249_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1249_run64_eq : (box27686_16_gram1249_run32.bind (run row27686Orientation.signs 32 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a7)) = box27686_16_gram1249_run64 := by decide +kernel

private def box27686_16_gram1249_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1249_run64.bind (run row27686Orientation.signs 28 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621))).map Grid.toRows)
private def box27686_16_gram1249_run96 : Option (Grid 12) := box27686_16_gram1249_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1249_run96_eq : (box27686_16_gram1249_run64.bind (run row27686Orientation.signs 28 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621)) = box27686_16_gram1249_run96 := by decide +kernel

private theorem box27686_16_gram1249_run : box27686_16_gram1245_right.bind (run row27686Orientation.signs 124 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0984080a38493a27352736372a051503132709840974084a732a787a39143904376a2547153717051a3415431403143a7a675a273807387a175a182a1a471a341) = box27686_16_gram1249_run96 :=
  run_from_eq row27686Orientation.signs 32 92 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0984080a38493a27352736372a051503132709840974084a732a787a39143904376a2547153717051a3415431403143a7a675a273807387a175a182a1a471a341 box27686_16_gram1249_run0_eq (run_from_eq row27686Orientation.signs 32 60 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0 box27686_16_gram1249_run32_eq (run_from_eq row27686Orientation.signs 32 28 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a7 box27686_16_gram1249_run64_eq (box27686_16_gram1249_run96_eq)))

def box27686_16_gram1249 : Tree 12 := .close 124 0x906460546493968390839873807260727681648164719761826186b963b996b8b39884a798b661a5637581938732a6719671826186217621984086b984a798b661a58193217380a28732a6719671826186217621984086b984a798b661a5819382738732a67196718261a6518621762132a0984086b984a761a5a2738273217387a19671a651a621762132a061a58193a273a62132a0984084a761a5a27321738073765387a1a62132a061a58193a2732173a653635232a0984080a38493a27352736372a051503132709840974084a732a787a39143904376a2547153717051a3415431403143a7a675a273807387a175a182a1a471a341
private theorem box27686_16_gram1249_checked : box27686_16_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1245_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1249_run (by decide +kernel)

def box27686_16_gram1245 : Tree 12 := .split 8 0x503132705073a4716371537143717031 1 10 (149210258988269) box27686_16_gram1246 box27686_16_gram1249
private theorem box27686_16_gram1245_checked : box27686_16_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1245_run box27686_16_gram1245_left_eq box27686_16_gram1245_right_eq box27686_16_gram1246_checked box27686_16_gram1249_checked

def box27686_16_gram1241 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-79948863757265) box27686_16_gram1242 box27686_16_gram1245
private theorem box27686_16_gram1241_checked : box27686_16_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1240_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1241_run box27686_16_gram1241_left_eq box27686_16_gram1241_right_eq box27686_16_gram1242_checked box27686_16_gram1245_checked

private def box27686_16_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1240_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_16_gram1250_run0 : Option (Grid 12) := box27686_16_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1250_run0_eq : (box27686_16_gram1240_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_16_gram1250_run0 := by decide +kernel

private theorem box27686_16_gram1250_run : box27686_16_gram1240_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_16_gram1250_run0 :=
  box27686_16_gram1250_run0_eq

private def box27686_16_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1250_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1250_left : Option (Grid 12) := box27686_16_gram1250_leftRows.map Grid.ofRows
private theorem box27686_16_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1250_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1250_left := by decide +kernel

private def box27686_16_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1250_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1250_right : Option (Grid 12) := box27686_16_gram1250_rightRows.map Grid.ofRows
private theorem box27686_16_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1250_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1250_right := by decide +kernel

private def box27686_16_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1250_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_16_gram1251_run0 : Option (Grid 12) := box27686_16_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1251_run0_eq : (box27686_16_gram1250_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_16_gram1251_run0 := by decide +kernel

private theorem box27686_16_gram1251_run : box27686_16_gram1250_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_16_gram1251_run0 :=
  box27686_16_gram1251_run0_eq

def box27686_16_gram1251 : Tree 12 := .close 2 0x71a57531
private theorem box27686_16_gram1251_checked : box27686_16_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1251_run (by decide +kernel)

private def box27686_16_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1250_right.bind (run row27686Orientation.signs 14 0x54314031327043a7537170515031807375a1a471a371637153717031))).map Grid.toRows)
private def box27686_16_gram1252_run0 : Option (Grid 12) := box27686_16_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1252_run0_eq : (box27686_16_gram1250_right.bind (run row27686Orientation.signs 14 0x54314031327043a7537170515031807375a1a471a371637153717031)) = box27686_16_gram1252_run0 := by decide +kernel

private theorem box27686_16_gram1252_run : box27686_16_gram1250_right.bind (run row27686Orientation.signs 14 0x54314031327043a7537170515031807375a1a471a371637153717031) = box27686_16_gram1252_run0 :=
  box27686_16_gram1252_run0_eq

private def box27686_16_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1252_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1252_left : Option (Grid 12) := box27686_16_gram1252_leftRows.map Grid.ofRows
private theorem box27686_16_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1252_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1252_left := by decide +kernel

private def box27686_16_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1252_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1252_right : Option (Grid 12) := box27686_16_gram1252_rightRows.map Grid.ofRows
private theorem box27686_16_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1252_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1252_right := by decide +kernel

private def box27686_16_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1252_left.bind (run row27686Orientation.signs 24 0x63727653637252737653637232a787a376536372a35132709840849354715371705184a0984084a787a375a1a471a051))).map Grid.toRows)
private def box27686_16_gram1253_run0 : Option (Grid 12) := box27686_16_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1253_run0_eq : (box27686_16_gram1252_left.bind (run row27686Orientation.signs 24 0x63727653637252737653637232a787a376536372a35132709840849354715371705184a0984084a787a375a1a471a051)) = box27686_16_gram1253_run0 := by decide +kernel

private theorem box27686_16_gram1253_run : box27686_16_gram1252_left.bind (run row27686Orientation.signs 24 0x63727653637252737653637232a787a376536372a35132709840849354715371705184a0984084a787a375a1a471a051) = box27686_16_gram1253_run0 :=
  box27686_16_gram1253_run0_eq

private def box27686_16_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1253_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1253_left : Option (Grid 12) := box27686_16_gram1253_leftRows.map Grid.ofRows
private theorem box27686_16_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1253_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1253_left := by decide +kernel

private def box27686_16_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1253_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1253_right : Option (Grid 12) := box27686_16_gram1253_rightRows.map Grid.ofRows
private theorem box27686_16_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1253_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1253_right := by decide +kernel

private def box27686_16_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1253_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0974086b996a561a5a27380739843954395718471a05150314031a6213270a940974043a761a587a38193a983a2732173a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1254_run0 : Option (Grid 12) := box27686_16_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1254_run0_eq : (box27686_16_gram1253_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0974086b996a561a5a27380739843954395718471a05150314031a6213270a940974043a761a587a38193a983a2732173a65391436352a3715371437170313270)) = box27686_16_gram1254_run0 := by decide +kernel

private def box27686_16_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1254_run0.bind (run row27686Orientation.signs 7 0x98b6967598438621762184a082a0))).map Grid.toRows)
private def box27686_16_gram1254_run32 : Option (Grid 12) := box27686_16_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1254_run32_eq : (box27686_16_gram1254_run0.bind (run row27686Orientation.signs 7 0x98b6967598438621762184a082a0)) = box27686_16_gram1254_run32 := by decide +kernel

private theorem box27686_16_gram1254_run : box27686_16_gram1253_left.bind (run row27686Orientation.signs 39 0x98b6967598438621762184a082a0974086b996a561a5a27380739843954395718471a05150314031a6213270a940974043a761a587a38193a983a2732173a65391436352a3715371437170313270) = box27686_16_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967598438621762184a082a0974086b996a561a5a27380739843954395718471a05150314031a6213270a940974043a761a587a38193a983a2732173a65391436352a3715371437170313270 box27686_16_gram1254_run0_eq (box27686_16_gram1254_run32_eq)

def box27686_16_gram1254 : Tree 12 := .close 39 0x98b6967598438621762184a082a0974086b996a561a5a27380739843954395718471a05150314031a6213270a940974043a761a587a38193a983a2732173a65391436352a3715371437170313270
private theorem box27686_16_gram1254_checked : box27686_16_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1253_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1254_run (by decide +kernel)

private def box27686_16_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1253_right.bind (run row27686Orientation.signs 32 0x8261213086b996b832a79675617582a38193a27382739843954391439571a35154318621762184a082a03270974043a732a761a5a37587a38193a2732173a0738073a6537653914363525471a3715371437132717051753170313270))).map Grid.toRows)
private def box27686_16_gram1255_run0 : Option (Grid 12) := box27686_16_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1255_run0_eq : (box27686_16_gram1253_right.bind (run row27686Orientation.signs 32 0x8261213086b996b832a79675617582a38193a27382739843954391439571a35154318621762184a082a03270974043a732a761a5a37587a38193a2732173a0738073a6537653914363525471a3715371437132717051753170313270)) = box27686_16_gram1255_run0 := by decide +kernel

private def box27686_16_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1255_run0.bind (run row27686Orientation.signs 14 0x8261213086b996b832a79675617582a38193a2738273984395439143))).map Grid.toRows)
private def box27686_16_gram1255_run32 : Option (Grid 12) := box27686_16_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1255_run32_eq : (box27686_16_gram1255_run0.bind (run row27686Orientation.signs 14 0x8261213086b996b832a79675617582a38193a2738273984395439143)) = box27686_16_gram1255_run32 := by decide +kernel

private theorem box27686_16_gram1255_run : box27686_16_gram1253_right.bind (run row27686Orientation.signs 46 0x8261213086b996b832a79675617582a38193a27382739843954391439571a35154318621762184a082a03270974043a732a761a5a37587a38193a2732173a0738073a6537653914363525471a3715371437132717051753170313270) = box27686_16_gram1255_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8261213086b996b832a79675617582a38193a27382739843954391439571a35154318621762184a082a03270974043a732a761a5a37587a38193a2732173a0738073a6537653914363525471a3715371437132717051753170313270 box27686_16_gram1255_run0_eq (box27686_16_gram1255_run32_eq)

def box27686_16_gram1255 : Tree 12 := .close 46 0x8261213086b996b832a79675617582a38193a27382739843954391439571a35154318621762184a082a03270974043a732a761a5a37587a38193a2732173a0738073a6537653914363525471a3715371437132717051753170313270
private theorem box27686_16_gram1255_checked : box27686_16_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1253_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1255_run (by decide +kernel)

def box27686_16_gram1253 : Tree 12 := .split 24 0x63727653637252737653637232a787a376536372a35132709840849354715371705184a0984084a787a375a1a471a051 3 7 (81584725255150) box27686_16_gram1254 box27686_16_gram1255
private theorem box27686_16_gram1253_checked : box27686_16_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1253_run box27686_16_gram1253_left_eq box27686_16_gram1253_right_eq box27686_16_gram1254_checked box27686_16_gram1255_checked

private def box27686_16_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1252_right.bind (run row27686Orientation.signs 32 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213043a761a590a38493a2739143637254715371a451705154314031a62132a0a9409840213084a743a732a761a5a67587a3a273a07375a1a471a451a351a051))).map Grid.toRows)
private def box27686_16_gram1256_run0 : Option (Grid 12) := box27686_16_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1256_run0_eq : (box27686_16_gram1252_right.bind (run row27686Orientation.signs 32 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213043a761a590a38493a2739143637254715371a451705154314031a62132a0a9409840213084a743a732a761a5a67587a3a273a07375a1a471a451a351a051)) = box27686_16_gram1256_run0 := by decide +kernel

private def box27686_16_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1256_run0.bind (run row27686Orientation.signs 32 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740))).map Grid.toRows)
private def box27686_16_gram1256_run32 : Option (Grid 12) := box27686_16_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1256_run32_eq : (box27686_16_gram1256_run0.bind (run row27686Orientation.signs 32 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740)) = box27686_16_gram1256_run32 := by decide +kernel

private def box27686_16_gram1256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1256_run32.bind (run row27686Orientation.signs 12 0x32a7a283a382a372826132a0213086b998b661a596758193))).map Grid.toRows)
private def box27686_16_gram1256_run64 : Option (Grid 12) := box27686_16_gram1256_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1256_run64_eq : (box27686_16_gram1256_run32.bind (run row27686Orientation.signs 12 0x32a7a283a382a372826132a0213086b998b661a596758193)) = box27686_16_gram1256_run64 := by decide +kernel

private theorem box27686_16_gram1256_run : box27686_16_gram1252_right.bind (run row27686Orientation.signs 76 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213043a761a590a38493a2739143637254715371a451705154314031a62132a0a9409840213084a743a732a761a5a67587a3a273a07375a1a471a451a351a051) = box27686_16_gram1256_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213043a761a590a38493a2739143637254715371a451705154314031a62132a0a9409840213084a743a732a761a5a67587a3a273a07375a1a471a451a351a051 box27686_16_gram1256_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740 box27686_16_gram1256_run32_eq (box27686_16_gram1256_run64_eq))

def box27686_16_gram1256 : Tree 12 := .close 76 0x32a7a283a382a372826132a0213086b998b661a596758193a2738273a372a6718621762132a0984097409540213084a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213043a761a590a38493a2739143637254715371a451705154314031a62132a0a9409840213084a743a732a761a5a67587a3a273a07375a1a471a451a351a051
private theorem box27686_16_gram1256_checked : box27686_16_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1256_run (by decide +kernel)

def box27686_16_gram1252 : Tree 12 := .split 14 0x54314031327043a7537170515031807375a1a471a371637153717031 1 10 (149210258988269) box27686_16_gram1253 box27686_16_gram1256
private theorem box27686_16_gram1252_checked : box27686_16_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1250_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1252_run box27686_16_gram1252_left_eq box27686_16_gram1252_right_eq box27686_16_gram1253_checked box27686_16_gram1256_checked

def box27686_16_gram1250 : Tree 12 := .split 3 0x507332717531 1 7 (-79948863757265) box27686_16_gram1251 box27686_16_gram1252
private theorem box27686_16_gram1250_checked : box27686_16_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1250_run box27686_16_gram1250_left_eq box27686_16_gram1250_right_eq box27686_16_gram1251_checked box27686_16_gram1252_checked

def box27686_16_gram1240 : Tree 12 := .split 2 0x75a1a471 3 7 (75615993679327) box27686_16_gram1241 box27686_16_gram1250
theorem box27686_16_gram1240_checked : box27686_16_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1226_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1240_run box27686_16_gram1240_left_eq box27686_16_gram1240_right_eq box27686_16_gram1241_checked box27686_16_gram1250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
