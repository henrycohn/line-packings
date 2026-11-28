module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1108_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_14_gram1118_run0 : Option (Grid 12) := box27686_14_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1118_run0_eq : (box27686_14_gram1108_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_14_gram1118_run0 := by decide +kernel

private theorem box27686_14_gram1118_run : box27686_14_gram1108_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_14_gram1118_run0 :=
  box27686_14_gram1118_run0_eq

private def box27686_14_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1118_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1118_left : Option (Grid 12) := box27686_14_gram1118_leftRows.map Grid.ofRows
private theorem box27686_14_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1118_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1118_left := by decide +kernel

private def box27686_14_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1118_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1118_right : Option (Grid 12) := box27686_14_gram1118_rightRows.map Grid.ofRows
private theorem box27686_14_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1118_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1118_right := by decide +kernel

private def box27686_14_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1118_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_14_gram1119_run0 : Option (Grid 12) := box27686_14_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1119_run0_eq : (box27686_14_gram1118_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_14_gram1119_run0 := by decide +kernel

private theorem box27686_14_gram1119_run : box27686_14_gram1118_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_14_gram1119_run0 :=
  box27686_14_gram1119_run0_eq

private def box27686_14_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1119_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1119_left : Option (Grid 12) := box27686_14_gram1119_leftRows.map Grid.ofRows
private theorem box27686_14_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1119_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1119_left := by decide +kernel

private def box27686_14_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1119_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1119_right : Option (Grid 12) := box27686_14_gram1119_rightRows.map Grid.ofRows
private theorem box27686_14_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1119_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1119_right := by decide +kernel

private def box27686_14_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1119_left.bind (run row27686Orientation.signs 32 0x76536372765363728493984084a787938493327098409740849395715371705140319840974084a787a380735073914375a1a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_14_gram1120_run0 : Option (Grid 12) := box27686_14_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1120_run0_eq : (box27686_14_gram1119_left.bind (run row27686Orientation.signs 32 0x76536372765363728493984084a787938493327098409740849395715371705140319840974084a787a380735073914375a1a471a371637153714371327175317031)) = box27686_14_gram1120_run0 := by decide +kernel

private def box27686_14_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1120_run0.bind (run row27686Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27686_14_gram1120_run32 : Option (Grid 12) := box27686_14_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1120_run32_eq : (box27686_14_gram1120_run0.bind (run row27686Orientation.signs 1 0x7653)) = box27686_14_gram1120_run32 := by decide +kernel

private theorem box27686_14_gram1120_run : box27686_14_gram1119_left.bind (run row27686Orientation.signs 33 0x76536372765363728493984084a787938493327098409740849395715371705140319840974084a787a380735073914375a1a471a371637153714371327175317031) = box27686_14_gram1120_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x76536372765363728493984084a787938493327098409740849395715371705140319840974084a787a380735073914375a1a471a371637153714371327175317031 box27686_14_gram1120_run0_eq (box27686_14_gram1120_run32_eq)

private def box27686_14_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1120_run32 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1120_left : Option (Grid 12) := box27686_14_gram1120_leftRows.map Grid.ofRows
private theorem box27686_14_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1120_run32 0 0 1 10 (148617386513093) false = box27686_14_gram1120_left := by decide +kernel

private def box27686_14_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1120_run32 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1120_right : Option (Grid 12) := box27686_14_gram1120_rightRows.map Grid.ofRows
private theorem box27686_14_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1120_run32 0 0 1 10 (148617386513093) true = box27686_14_gram1120_right := by decide +kernel

private def box27686_14_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1120_left.bind (run row27686Orientation.signs 32 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a341503184a092a032a021a0a490a94097a387a390a38193a9839873a27352732173a07380737653637253717051a34132a0a940a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram1121_run0 : Option (Grid 12) := box27686_14_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1121_run0_eq : (box27686_14_gram1120_left.bind (run row27686Orientation.signs 32 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a341503184a092a032a021a0a490a94097a387a390a38193a9839873a27352732173a07380737653637253717051a34132a0a940a67587a3a273a07375a1a471a051a341)) = box27686_14_gram1121_run0 := by decide +kernel

private def box27686_14_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1121_run0.bind (run row27686Orientation.signs 32 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a3415031))).map Grid.toRows)
private def box27686_14_gram1121_run32 : Option (Grid 12) := box27686_14_gram1121_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1121_run32_eq : (box27686_14_gram1121_run0.bind (run row27686Orientation.signs 32 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a3415031)) = box27686_14_gram1121_run32 := by decide +kernel

private def box27686_14_gram1121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1121_run32.bind (run row27686Orientation.signs 24 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b7926352))).map Grid.toRows)
private def box27686_14_gram1121_run64 : Option (Grid 12) := box27686_14_gram1121_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1121_run64_eq : (box27686_14_gram1121_run32.bind (run row27686Orientation.signs 24 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b7926352)) = box27686_14_gram1121_run64 := by decide +kernel

private theorem box27686_14_gram1121_run : box27686_14_gram1120_left.bind (run row27686Orientation.signs 88 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a341503184a092a032a021a0a490a94097a387a390a38193a9839873a27352732173a07380737653637253717051a34132a0a940a67587a3a273a07375a1a471a051a341) = box27686_14_gram1121_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a341503184a092a032a021a0a490a94097a387a390a38193a9839873a27352732173a07380737653637253717051a34132a0a940a67587a3a273a07375a1a471a051a341 box27686_14_gram1121_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a3415031 box27686_14_gram1121_run32_eq (box27686_14_gram1121_run64_eq))

def box27686_14_gram1121 : Tree 12 := .close 88 0x85a285628652826182a086b996b852b661a598a396a3b2a38193ba83a983b5738573a273527391738073a653b792635285718741a341862192a082a032a021a0a490a940974086b9b39882a7b79498a387a390a38193a98397839873a27352739173807396726152a0518741a341503184a092a032a021a0a490a94097a387a390a38193a9839873a27352732173a07380737653637253717051a34132a0a940a67587a3a273a07375a1a471a051a341
private theorem box27686_14_gram1121_checked : box27686_14_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1121_run (by decide +kernel)

private def box27686_14_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1120_right.bind (run row27686Orientation.signs 32 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621762132a0984084a743a782a761a587a390a38793a27321738073a6537653635254715371a451a341543132a0a94043a7a67587a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram1122_run0 : Option (Grid 12) := box27686_14_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1122_run0_eq : (box27686_14_gram1120_right.bind (run row27686Orientation.signs 32 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621762132a0984084a743a782a761a587a390a38793a27321738073a6537653635254715371a451a341543132a0a94043a7a67587a3a273527375a1a471a051a341)) = box27686_14_gram1122_run0 := by decide +kernel

private def box27686_14_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1122_run0.bind (run row27686Orientation.signs 23 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621))).map Grid.toRows)
private def box27686_14_gram1122_run32 : Option (Grid 12) := box27686_14_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1122_run32_eq : (box27686_14_gram1122_run0.bind (run row27686Orientation.signs 23 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621)) = box27686_14_gram1122_run32 := by decide +kernel

private theorem box27686_14_gram1122_run : box27686_14_gram1120_right.bind (run row27686Orientation.signs 55 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621762132a0984084a743a782a761a587a390a38793a27321738073a6537653635254715371a451a341543132a0a94043a7a67587a3a273527375a1a471a051a341) = box27686_14_gram1122_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621762132a0984084a743a782a761a587a390a38793a27321738073a6537653635254715371a451a341543132a0a94043a7a67587a3a273527375a1a471a051a341 box27686_14_gram1122_run0_eq (box27686_14_gram1122_run32_eq)

def box27686_14_gram1122 : Tree 12 := .close 55 0x409884a798b6873296718261a451543140318621762182a086b961a596758193a27321738073954391439671a621762132a0984084a743a782a761a587a390a38793a27321738073a6537653635254715371a451a341543132a0a94043a7a67587a3a273527375a1a471a051a341
private theorem box27686_14_gram1122_checked : box27686_14_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1120_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1122_run (by decide +kernel)

def box27686_14_gram1120 : Tree 12 := .split 33 0x76536372765363728493984084a787938493327098409740849395715371705140319840974084a787a380735073914375a1a471a371637153714371327175317031 1 10 (148617386513093) box27686_14_gram1121 box27686_14_gram1122
private theorem box27686_14_gram1120_checked : box27686_14_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1119_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1120_run box27686_14_gram1120_left_eq box27686_14_gram1120_right_eq box27686_14_gram1121_checked box27686_14_gram1122_checked

private def box27686_14_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1119_right.bind (run row27686Orientation.signs 7 0x5031327050736371537143717031))).map Grid.toRows)
private def box27686_14_gram1123_run0 : Option (Grid 12) := box27686_14_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1123_run0_eq : (box27686_14_gram1119_right.bind (run row27686Orientation.signs 7 0x5031327050736371537143717031)) = box27686_14_gram1123_run0 := by decide +kernel

private theorem box27686_14_gram1123_run : box27686_14_gram1119_right.bind (run row27686Orientation.signs 7 0x5031327050736371537143717031) = box27686_14_gram1123_run0 :=
  box27686_14_gram1123_run0_eq

private def box27686_14_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1123_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1123_left : Option (Grid 12) := box27686_14_gram1123_leftRows.map Grid.ofRows
private theorem box27686_14_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1123_run0 0 0 1 10 (148617386513093) false = box27686_14_gram1123_left := by decide +kernel

private def box27686_14_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1123_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1123_right : Option (Grid 12) := box27686_14_gram1123_rightRows.map Grid.ofRows
private theorem box27686_14_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1123_run0 0 0 1 10 (148617386513093) true = box27686_14_gram1123_right := by decide +kernel

private def box27686_14_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1123_left.bind (run row27686Orientation.signs 24 0x8471a05150314031984084a743a787a38493807376a25371a3414031984084a7a67587a380a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1124_run0 : Option (Grid 12) := box27686_14_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1124_run0_eq : (box27686_14_gram1123_left.bind (run row27686Orientation.signs 24 0x8471a05150314031984084a743a787a38493807376a25371a3414031984084a7a67587a380a3a27375a1a471a371a051)) = box27686_14_gram1124_run0 := by decide +kernel

private theorem box27686_14_gram1124_run : box27686_14_gram1123_left.bind (run row27686Orientation.signs 24 0x8471a05150314031984084a743a787a38493807376a25371a3414031984084a7a67587a380a3a27375a1a471a371a051) = box27686_14_gram1124_run0 :=
  box27686_14_gram1124_run0_eq

private def box27686_14_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1124_run0 0 0 3 7 (68951944163208) false).map Grid.toRows)
private def box27686_14_gram1124_left : Option (Grid 12) := box27686_14_gram1124_leftRows.map Grid.ofRows
private theorem box27686_14_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1124_run0 0 0 3 7 (68951944163208) false = box27686_14_gram1124_left := by decide +kernel

private def box27686_14_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1124_run0 0 0 3 7 (68951944163208) true).map Grid.toRows)
private def box27686_14_gram1124_right : Option (Grid 12) := box27686_14_gram1124_rightRows.map Grid.ofRows
private theorem box27686_14_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1124_run0 0 0 3 7 (68951944163208) true = box27686_14_gram1124_right := by decide +kernel

private def box27686_14_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1124_left.bind (run row27686Orientation.signs 32 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a98397839873a27382732173a65391439043967263528741a341403192a03270a940974043a787a384938193a983a2735273914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1125_run0 : Option (Grid 12) := box27686_14_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1125_run0_eq : (box27686_14_gram1124_left.bind (run row27686Orientation.signs 32 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a98397839873a27382732173a65391439043967263528741a341403192a03270a940974043a787a384938193a983a2735273914390436372a3715371437170313270)) = box27686_14_gram1125_run0 := by decide +kernel

private def box27686_14_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1125_run0.bind (run row27686Orientation.signs 29 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a983))).map Grid.toRows)
private def box27686_14_gram1125_run32 : Option (Grid 12) := box27686_14_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1125_run32_eq : (box27686_14_gram1125_run0.bind (run row27686Orientation.signs 29 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a983)) = box27686_14_gram1125_run32 := by decide +kernel

private theorem box27686_14_gram1125_run : box27686_14_gram1124_left.bind (run row27686Orientation.signs 61 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a98397839873a27382732173a65391439043967263528741a341403192a03270a940974043a787a384938193a983a2735273914390436372a3715371437170313270) = box27686_14_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a98397839873a27382732173a65391439043967263528741a341403192a03270a940974043a787a384938193a983a2735273914390436372a3715371437170313270 box27686_14_gram1125_run0_eq (box27686_14_gram1125_run32_eq)

def box27686_14_gram1125 : Tree 12 := .close 61 0x409884a798b696a598a387a3a9839873807395718741a3414031a6218621a9409740914086b984a743a782a761a587a396a382a384938193a98397839873a27382732173a65391439043967263528741a341403192a03270a940974043a787a384938193a983a2735273914390436372a3715371437170313270
private theorem box27686_14_gram1125_checked : box27686_14_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1124_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1125_run (by decide +kernel)

private def box27686_14_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1124_right.bind (run row27686Orientation.signs 32 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a384938193827321738073a6537653984391439672635284a092a082a032a03270a940974043a787a3a9839783a2735273807390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_14_gram1126_run0 : Option (Grid 12) := box27686_14_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1126_run0_eq : (box27686_14_gram1124_right.bind (run row27686Orientation.signs 32 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a384938193827321738073a6537653984391439672635284a092a082a032a03270a940974043a787a3a9839783a2735273807390436372a37163715371437170313270)) = box27686_14_gram1126_run0 := by decide +kernel

private def box27686_14_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1126_run0.bind (run row27686Orientation.signs 19 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a38493))).map Grid.toRows)
private def box27686_14_gram1126_run32 : Option (Grid 12) := box27686_14_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1126_run32_eq : (box27686_14_gram1126_run0.bind (run row27686Orientation.signs 19 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a38493)) = box27686_14_gram1126_run32 := by decide +kernel

private theorem box27686_14_gram1126_run : box27686_14_gram1124_right.bind (run row27686Orientation.signs 51 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a384938193827321738073a6537653984391439672635284a092a082a032a03270a940974043a787a3a9839783a2735273807390436372a37163715371437170313270) = box27686_14_gram1126_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a384938193827321738073a6537653984391439672635284a092a082a032a03270a940974043a787a3a9839783a2735273807390436372a37163715371437170313270 box27686_14_gram1126_run0_eq (box27686_14_gram1126_run32_eq)

def box27686_14_gram1126 : Tree 12 := .close 51 0x409884a798b69675978398738073904387a19571874140318621762184a086b961a596a384938193827321738073a6537653984391439672635284a092a082a032a03270a940974043a787a3a9839783a2735273807390436372a37163715371437170313270
private theorem box27686_14_gram1126_checked : box27686_14_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1124_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1126_run (by decide +kernel)

def box27686_14_gram1124 : Tree 12 := .split 24 0x8471a05150314031984084a743a787a38493807376a25371a3414031984084a7a67587a380a3a27375a1a471a371a051 3 7 (68951944163208) box27686_14_gram1125 box27686_14_gram1126
private theorem box27686_14_gram1124_checked : box27686_14_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1123_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1124_run box27686_14_gram1124_left_eq box27686_14_gram1124_right_eq box27686_14_gram1125_checked box27686_14_gram1126_checked

private def box27686_14_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1123_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273807390436372a051a3415031403132a0984084a743a732a787a3a27376a253717051a34143a7a67580a3a27375a182a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram1127_run0 : Option (Grid 12) := box27686_14_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1127_run0_eq : (box27686_14_gram1123_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273807390436372a051a3415031403132a0984084a743a732a787a3a27376a253717051a34143a7a67580a3a27375a182a1a471a051a341)) = box27686_14_gram1127_run0 := by decide +kernel

private def box27686_14_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1127_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a7))).map Grid.toRows)
private def box27686_14_gram1127_run32 : Option (Grid 12) := box27686_14_gram1127_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1127_run32_eq : (box27686_14_gram1127_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a7)) = box27686_14_gram1127_run32 := by decide +kernel

private def box27686_14_gram1127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1127_run32.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a3))).map Grid.toRows)
private def box27686_14_gram1127_run64 : Option (Grid 12) := box27686_14_gram1127_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1127_run64_eq : (box27686_14_gram1127_run32.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a3)) = box27686_14_gram1127_run64 := by decide +kernel

private def box27686_14_gram1127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1127_run64.bind (run row27686Orientation.signs 17 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621))).map Grid.toRows)
private def box27686_14_gram1127_run96 : Option (Grid 12) := box27686_14_gram1127_run96Rows.map Grid.ofRows
private theorem box27686_14_gram1127_run96_eq : (box27686_14_gram1127_run64.bind (run row27686Orientation.signs 17 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621)) = box27686_14_gram1127_run96 := by decide +kernel

private theorem box27686_14_gram1127_run : box27686_14_gram1123_right.bind (run row27686Orientation.signs 113 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273807390436372a051a3415031403132a0984084a743a732a787a3a27376a253717051a34143a7a67580a3a27375a182a1a471a051a341) = box27686_14_gram1127_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273807390436372a051a3415031403132a0984084a743a732a787a3a27376a253717051a34143a7a67580a3a27375a182a1a471a051a341 box27686_14_gram1127_run0_eq (run_from_eq row27686Orientation.signs 32 49 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a7 box27686_14_gram1127_run32_eq (run_from_eq row27686Orientation.signs 32 17 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a3 box27686_14_gram1127_run64_eq (box27686_14_gram1127_run96_eq)))

def box27686_14_gram1127 : Tree 12 := .close 113 0xa283a2738273a382826132a086b996b898b661a58193a273a6719671a651a3418621762132a09840974086b984a743a732a761a587a38193a2738273217380739143904387a19671a3414031a621762132a09840974084a743a732a761a587a380a38193a273217380739143904376a287a1a3414031a62132a0984084a743a732a761a587a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273807390436372a051a3415031403132a0984084a743a732a787a3a27376a253717051a34143a7a67580a3a27375a182a1a471a051a341
private theorem box27686_14_gram1127_checked : box27686_14_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1123_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1127_run (by decide +kernel)

def box27686_14_gram1123 : Tree 12 := .split 7 0x5031327050736371537143717031 1 10 (148617386513093) box27686_14_gram1124 box27686_14_gram1127
private theorem box27686_14_gram1123_checked : box27686_14_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1123_run box27686_14_gram1123_left_eq box27686_14_gram1123_right_eq box27686_14_gram1124_checked box27686_14_gram1127_checked

def box27686_14_gram1119 : Tree 12 := .split 2 0x40314371 1 7 (-79087867400196) box27686_14_gram1120 box27686_14_gram1123
private theorem box27686_14_gram1119_checked : box27686_14_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1118_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1119_run box27686_14_gram1119_left_eq box27686_14_gram1119_right_eq box27686_14_gram1120_checked box27686_14_gram1123_checked

private def box27686_14_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1118_right.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_14_gram1128_run0 : Option (Grid 12) := box27686_14_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1128_run0_eq : (box27686_14_gram1118_right.bind (run row27686Orientation.signs 1 0x5073)) = box27686_14_gram1128_run0 := by decide +kernel

private theorem box27686_14_gram1128_run : box27686_14_gram1118_right.bind (run row27686Orientation.signs 1 0x5073) = box27686_14_gram1128_run0 :=
  box27686_14_gram1128_run0_eq

private def box27686_14_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1128_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1128_left : Option (Grid 12) := box27686_14_gram1128_leftRows.map Grid.ofRows
private theorem box27686_14_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1128_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1128_left := by decide +kernel

private def box27686_14_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1128_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1128_right : Option (Grid 12) := box27686_14_gram1128_rightRows.map Grid.ofRows
private theorem box27686_14_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1128_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1128_right := by decide +kernel

private def box27686_14_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1128_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_14_gram1129_run0 : Option (Grid 12) := box27686_14_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1129_run0_eq : (box27686_14_gram1128_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_14_gram1129_run0 := by decide +kernel

private theorem box27686_14_gram1129_run : box27686_14_gram1128_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_14_gram1129_run0 :=
  box27686_14_gram1129_run0_eq

def box27686_14_gram1129 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_14_gram1129_checked : box27686_14_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1128_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1129_run (by decide +kernel)

private def box27686_14_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1128_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1637153717031))).map Grid.toRows)
private def box27686_14_gram1130_run0 : Option (Grid 12) := box27686_14_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1130_run0_eq : (box27686_14_gram1128_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1637153717031)) = box27686_14_gram1130_run0 := by decide +kernel

private theorem box27686_14_gram1130_run : box27686_14_gram1128_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1637153717031) = box27686_14_gram1130_run0 :=
  box27686_14_gram1130_run0_eq

private def box27686_14_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1130_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1130_left : Option (Grid 12) := box27686_14_gram1130_leftRows.map Grid.ofRows
private theorem box27686_14_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1130_run0 0 0 1 10 (148617386513093) false = box27686_14_gram1130_left := by decide +kernel

private def box27686_14_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1130_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1130_right : Option (Grid 12) := box27686_14_gram1130_rightRows.map Grid.ofRows
private theorem box27686_14_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1130_run0 0 0 1 10 (148617386513093) true = box27686_14_gram1130_right := by decide +kernel

private def box27686_14_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1130_left.bind (run row27686Orientation.signs 24 0x849384a0984043a732a787a3807376536372a351a051503184a053717051403184a743a7a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1131_run0 : Option (Grid 12) := box27686_14_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1131_run0_eq : (box27686_14_gram1130_left.bind (run row27686Orientation.signs 24 0x849384a0984043a732a787a3807376536372a351a051503184a053717051403184a743a7a67587a375a1a471a371a051)) = box27686_14_gram1131_run0 := by decide +kernel

private theorem box27686_14_gram1131_run : box27686_14_gram1130_left.bind (run row27686Orientation.signs 24 0x849384a0984043a732a787a3807376536372a351a051503184a053717051403184a743a7a67587a375a1a471a371a051) = box27686_14_gram1131_run0 :=
  box27686_14_gram1131_run0_eq

private def box27686_14_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1131_run0 0 0 3 7 (80917744882973) false).map Grid.toRows)
private def box27686_14_gram1131_left : Option (Grid 12) := box27686_14_gram1131_leftRows.map Grid.ofRows
private theorem box27686_14_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1131_run0 0 0 3 7 (80917744882973) false = box27686_14_gram1131_left := by decide +kernel

private def box27686_14_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1131_run0 0 0 3 7 (80917744882973) true).map Grid.toRows)
private def box27686_14_gram1131_right : Option (Grid 12) := box27686_14_gram1131_rightRows.map Grid.ofRows
private theorem box27686_14_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1131_run0 0 0 3 7 (80917744882973) true = box27686_14_gram1131_right := by decide +kernel

private def box27686_14_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1131_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a195718621762184a082a086b982a761a596a3819397839873a27321738073a65376539143635287a187413270a940974084a743a732a787a384938193a98352739843914390436372a371437170313270))).map Grid.toRows)
private def box27686_14_gram1132_run0 : Option (Grid 12) := box27686_14_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1132_run0_eq : (box27686_14_gram1131_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a195718621762184a082a086b982a761a596a3819397839873a27321738073a65376539143635287a187413270a940974084a743a732a787a384938193a98352739843914390436372a371437170313270)) = box27686_14_gram1132_run0 := by decide +kernel

private def box27686_14_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1132_run0.bind (run row27686Orientation.signs 13 0x98b696759783984387a195718621762184a082a086b982a761a5))).map Grid.toRows)
private def box27686_14_gram1132_run32 : Option (Grid 12) := box27686_14_gram1132_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1132_run32_eq : (box27686_14_gram1132_run0.bind (run row27686Orientation.signs 13 0x98b696759783984387a195718621762184a082a086b982a761a5)) = box27686_14_gram1132_run32 := by decide +kernel

private theorem box27686_14_gram1132_run : box27686_14_gram1131_left.bind (run row27686Orientation.signs 45 0x98b696759783984387a195718621762184a082a086b982a761a596a3819397839873a27321738073a65376539143635287a187413270a940974084a743a732a787a384938193a98352739843914390436372a371437170313270) = box27686_14_gram1132_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696759783984387a195718621762184a082a086b982a761a596a3819397839873a27321738073a65376539143635287a187413270a940974084a743a732a787a384938193a98352739843914390436372a371437170313270 box27686_14_gram1132_run0_eq (box27686_14_gram1132_run32_eq)

def box27686_14_gram1132 : Tree 12 := .close 45 0x98b696759783984387a195718621762184a082a086b982a761a596a3819397839873a27321738073a65376539143635287a187413270a940974084a743a732a787a384938193a98352739843914390436372a371437170313270
private theorem box27686_14_gram1132_checked : box27686_14_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1131_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1132_run (by decide +kernel)

private def box27686_14_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1131_right.bind (run row27686Orientation.signs 32 0x21868675617575a38193857382739143a382873287a18261762187a082a0213086b943a732a761a596a38193a983a273a6539843914380436352a451a351543184a03270a94043a732a75273a0738073a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_14_gram1133_run0 : Option (Grid 12) := box27686_14_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1133_run0_eq : (box27686_14_gram1131_right.bind (run row27686Orientation.signs 32 0x21868675617575a38193857382739143a382873287a18261762187a082a0213086b943a732a761a596a38193a983a273a6539843914380436352a451a351543184a03270a94043a732a75273a0738073a3716371537132717051753170313270)) = box27686_14_gram1133_run0 := by decide +kernel

private def box27686_14_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1133_run0.bind (run row27686Orientation.signs 16 0x21868675617575a38193857382739143a382873287a18261762187a082a02130))).map Grid.toRows)
private def box27686_14_gram1133_run32 : Option (Grid 12) := box27686_14_gram1133_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1133_run32_eq : (box27686_14_gram1133_run0.bind (run row27686Orientation.signs 16 0x21868675617575a38193857382739143a382873287a18261762187a082a02130)) = box27686_14_gram1133_run32 := by decide +kernel

private theorem box27686_14_gram1133_run : box27686_14_gram1131_right.bind (run row27686Orientation.signs 48 0x21868675617575a38193857382739143a382873287a18261762187a082a0213086b943a732a761a596a38193a983a273a6539843914380436352a451a351543184a03270a94043a732a75273a0738073a3716371537132717051753170313270) = box27686_14_gram1133_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21868675617575a38193857382739143a382873287a18261762187a082a0213086b943a732a761a596a38193a983a273a6539843914380436352a451a351543184a03270a94043a732a75273a0738073a3716371537132717051753170313270 box27686_14_gram1133_run0_eq (box27686_14_gram1133_run32_eq)

def box27686_14_gram1133 : Tree 12 := .close 48 0x21868675617575a38193857382739143a382873287a18261762187a082a0213086b943a732a761a596a38193a983a273a6539843914380436352a451a351543184a03270a94043a732a75273a0738073a3716371537132717051753170313270
private theorem box27686_14_gram1133_checked : box27686_14_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1131_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1133_run (by decide +kernel)

def box27686_14_gram1131 : Tree 12 := .split 24 0x849384a0984043a732a787a3807376536372a351a051503184a053717051403184a743a7a67587a375a1a471a371a051 3 7 (80917744882973) box27686_14_gram1132 box27686_14_gram1133
private theorem box27686_14_gram1131_checked : box27686_14_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1130_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1131_run box27686_14_gram1131_left_eq box27686_14_gram1131_right_eq box27686_14_gram1132_checked box27686_14_gram1133_checked

private def box27686_14_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1130_right.bind (run row27686Orientation.signs 32 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a273527375a1a471a351a051))).map Grid.toRows)
private def box27686_14_gram1134_run0 : Option (Grid 12) := box27686_14_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1134_run0_eq : (box27686_14_gram1130_right.bind (run row27686Orientation.signs 32 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a273527375a1a471a351a051)) = box27686_14_gram1134_run0 := by decide +kernel

private def box27686_14_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1134_run0.bind (run row27686Orientation.signs 32 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a940))).map Grid.toRows)
private def box27686_14_gram1134_run32 : Option (Grid 12) := box27686_14_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1134_run32_eq : (box27686_14_gram1134_run0.bind (run row27686Orientation.signs 32 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a940)) = box27686_14_gram1134_run32 := by decide +kernel

private def box27686_14_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1134_run32.bind (run row27686Orientation.signs 26 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a27382739543))).map Grid.toRows)
private def box27686_14_gram1134_run64 : Option (Grid 12) := box27686_14_gram1134_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1134_run64_eq : (box27686_14_gram1134_run32.bind (run row27686Orientation.signs 26 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a27382739543)) = box27686_14_gram1134_run64 := by decide +kernel

private theorem box27686_14_gram1134_run : box27686_14_gram1130_right.bind (run row27686Orientation.signs 90 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a273527375a1a471a351a051) = box27686_14_gram1134_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a273527375a1a471a351a051 box27686_14_gram1134_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a940 box27686_14_gram1134_run32_eq (box27686_14_gram1134_run64_eq))

def box27686_14_gram1134 : Tree 12 := .close 90 0x98b696a595a3a953a382a372a67182618621762132a0a9409840213086b984a798b6957661a5967587a390a38193a273827395439143a372a6718621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a653914363529571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a273527375a1a471a351a051
private theorem box27686_14_gram1134_checked : box27686_14_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1130_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1134_run (by decide +kernel)

def box27686_14_gram1130 : Tree 12 := .split 9 0x3270537170515031807375a1637153717031 1 10 (148617386513093) box27686_14_gram1131 box27686_14_gram1134
private theorem box27686_14_gram1130_checked : box27686_14_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1128_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1130_run box27686_14_gram1130_left_eq box27686_14_gram1130_right_eq box27686_14_gram1131_checked box27686_14_gram1134_checked

def box27686_14_gram1128 : Tree 12 := .split 1 0x5073 1 7 (-79087867400196) box27686_14_gram1129 box27686_14_gram1130
private theorem box27686_14_gram1128_checked : box27686_14_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1118_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1128_run box27686_14_gram1128_left_eq box27686_14_gram1128_right_eq box27686_14_gram1129_checked box27686_14_gram1130_checked

def box27686_14_gram1118 : Tree 12 := .split 2 0x923075a1 3 7 (74934844523091) box27686_14_gram1119 box27686_14_gram1128
theorem box27686_14_gram1118_checked : box27686_14_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1108_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1118_run box27686_14_gram1118_left_eq box27686_14_gram1118_right_eq box27686_14_gram1119_checked box27686_14_gram1128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
