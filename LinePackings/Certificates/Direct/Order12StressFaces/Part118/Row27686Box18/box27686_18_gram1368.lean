module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1350_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_18_gram1368_run0 : Option (Grid 12) := box27686_18_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1368_run0_eq : (box27686_18_gram1350_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram1368_run0 := by decide +kernel

private theorem box27686_18_gram1368_run : box27686_18_gram1350_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram1368_run0 :=
  box27686_18_gram1368_run0_eq

private def box27686_18_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1368_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1368_left : Option (Grid 12) := box27686_18_gram1368_leftRows.map Grid.ofRows
private theorem box27686_18_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1368_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1368_left := by decide +kernel

private def box27686_18_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1368_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1368_right : Option (Grid 12) := box27686_18_gram1368_rightRows.map Grid.ofRows
private theorem box27686_18_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1368_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1368_right := by decide +kernel

private theorem box27686_18_gram1369_run : box27686_18_gram1368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1368_left

private def box27686_18_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1368_left 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1369_left : Option (Grid 12) := box27686_18_gram1369_leftRows.map Grid.ofRows
private theorem box27686_18_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1368_left 0 0 1 7 (-80811193547058) false = box27686_18_gram1369_left := by decide +kernel

private def box27686_18_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1368_left 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1369_right : Option (Grid 12) := box27686_18_gram1369_rightRows.map Grid.ofRows
private theorem box27686_18_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1368_left 0 0 1 7 (-80811193547058) true = box27686_18_gram1369_right := by decide +kernel

private def box27686_18_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1369_left.bind (run row27686Orientation.signs 29 0x807363727653637295713270974084a787a37653637253717051a341543140313270917321735073914375a1a471637153714371327175317031))).map Grid.toRows)
private def box27686_18_gram1370_run0 : Option (Grid 12) := box27686_18_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1370_run0_eq : (box27686_18_gram1369_left.bind (run row27686Orientation.signs 29 0x807363727653637295713270974084a787a37653637253717051a341543140313270917321735073914375a1a471637153714371327175317031)) = box27686_18_gram1370_run0 := by decide +kernel

private theorem box27686_18_gram1370_run : box27686_18_gram1369_left.bind (run row27686Orientation.signs 29 0x807363727653637295713270974084a787a37653637253717051a341543140313270917321735073914375a1a471637153714371327175317031) = box27686_18_gram1370_run0 :=
  box27686_18_gram1370_run0_eq

private def box27686_18_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1370_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1370_left : Option (Grid 12) := box27686_18_gram1370_leftRows.map Grid.ofRows
private theorem box27686_18_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1370_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1370_left := by decide +kernel

private def box27686_18_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1370_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1370_right : Option (Grid 12) := box27686_18_gram1370_rightRows.map Grid.ofRows
private theorem box27686_18_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1370_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1370_right := by decide +kernel

private def box27686_18_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1370_left.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a0515031a62121a03270a940974061a587a390a3a983a2735273a073a6536352547153717051a341a940984084a7a67587a384935273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_18_gram1371_run0 : Option (Grid 12) := box27686_18_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1371_run0_eq : (box27686_18_gram1370_left.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a0515031a62121a03270a940974061a587a390a3a983a2735273a073a6536352547153717051a341a940984084a7a67587a384935273a07375a1a471a051a3419840)) = box27686_18_gram1371_run0 := by decide +kernel

private def box27686_18_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1371_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a051))).map Grid.toRows)
private def box27686_18_gram1371_run32 : Option (Grid 12) := box27686_18_gram1371_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1371_run32_eq : (box27686_18_gram1371_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a051)) = box27686_18_gram1371_run32 := by decide +kernel

private def box27686_18_gram1371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1371_run32.bind (run row27686Orientation.signs 7 0x862182a086b996b882a798b661a5))).map Grid.toRows)
private def box27686_18_gram1371_run64 : Option (Grid 12) := box27686_18_gram1371_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1371_run64_eq : (box27686_18_gram1371_run32.bind (run row27686Orientation.signs 7 0x862182a086b996b882a798b661a5)) = box27686_18_gram1371_run64 := by decide +kernel

private theorem box27686_18_gram1371_run : box27686_18_gram1370_left.bind (run row27686Orientation.signs 71 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a0515031a62121a03270a940974061a587a390a3a983a2735273a073a6536352547153717051a341a940984084a7a67587a384935273a07375a1a471a051a3419840) = box27686_18_gram1371_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a0515031a62121a03270a940974061a587a390a3a983a2735273a073a6536352547153717051a341a940984084a7a67587a384935273a07375a1a471a051a3419840 box27686_18_gram1371_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a051 box27686_18_gram1371_run32_eq (box27686_18_gram1371_run64_eq))

def box27686_18_gram1371 : Tree 12 := .close 71 0x862182a086b996b882a798b661a59675a2738741a341a6218621762198a084a082a032a021a0a940954086b982a761a596a390a3879384938193a9839873a2738073765391436352a3514351a0515031a62121a03270a940974061a587a390a3a983a2735273a073a6536352547153717051a341a940984084a7a67587a384935273a07375a1a471a051a3419840
private theorem box27686_18_gram1371_checked : box27686_18_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1370_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1371_run (by decide +kernel)

private def box27686_18_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1370_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0a9409840974084a743a761a5a375a27321738073a6537653635254715371a451a3415431403132a043a7a675a37587a3a273527375a182a1a471a451a051a341))).map Grid.toRows)
private def box27686_18_gram1372_run0 : Option (Grid 12) := box27686_18_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1372_run0_eq : (box27686_18_gram1370_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0a9409840974084a743a761a5a375a27321738073a6537653635254715371a451a3415431403132a043a7a675a37587a3a273527375a182a1a471a451a051a341)) = box27686_18_gram1372_run0 := by decide +kernel

private def box27686_18_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1372_run0.bind (run row27686Orientation.signs 28 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0))).map Grid.toRows)
private def box27686_18_gram1372_run32 : Option (Grid 12) := box27686_18_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1372_run32_eq : (box27686_18_gram1372_run0.bind (run row27686Orientation.signs 28 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0)) = box27686_18_gram1372_run32 := by decide +kernel

private theorem box27686_18_gram1372_run : box27686_18_gram1370_right.bind (run row27686Orientation.signs 60 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0a9409840974084a743a761a5a375a27321738073a6537653635254715371a451a3415431403132a043a7a675a37587a3a273527375a182a1a471a451a051a341) = box27686_18_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0a9409840974084a743a761a5a375a27321738073a6537653635254715371a451a3415431403132a043a7a675a37587a3a273527375a182a1a471a451a051a341 box27686_18_gram1372_run0_eq (box27686_18_gram1372_run32_eq)

def box27686_18_gram1372 : Tree 12 := .close 60 0x98b6987396718621762182a0974086b961a5967587a396a390a380a381939873a273217395439143a351a051705150314031a621762132a0a9409840974084a743a761a5a375a27321738073a6537653635254715371a451a3415431403132a043a7a675a37587a3a273527375a182a1a471a451a051a341
private theorem box27686_18_gram1372_checked : box27686_18_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1370_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1372_run (by decide +kernel)

def box27686_18_gram1370 : Tree 12 := .split 29 0x807363727653637295713270974084a787a37653637253717051a341543140313270917321735073914375a1a471637153714371327175317031 1 10 (149803737569230) box27686_18_gram1371 box27686_18_gram1372
private theorem box27686_18_gram1370_checked : box27686_18_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1369_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1370_run box27686_18_gram1370_left_eq box27686_18_gram1370_right_eq box27686_18_gram1371_checked box27686_18_gram1372_checked

private def box27686_18_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1369_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031))).map Grid.toRows)
private def box27686_18_gram1373_run0 : Option (Grid 12) := box27686_18_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1373_run0_eq : (box27686_18_gram1369_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031)) = box27686_18_gram1373_run0 := by decide +kernel

private theorem box27686_18_gram1373_run : box27686_18_gram1369_right.bind (run row27686Orientation.signs 6 0x503132705073537143717031) = box27686_18_gram1373_run0 :=
  box27686_18_gram1373_run0_eq

private def box27686_18_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1373_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1373_left : Option (Grid 12) := box27686_18_gram1373_leftRows.map Grid.ofRows
private theorem box27686_18_gram1373_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1373_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1373_left := by decide +kernel

private def box27686_18_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1373_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1373_right : Option (Grid 12) := box27686_18_gram1373_rightRows.map Grid.ofRows
private theorem box27686_18_gram1373_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1373_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1373_right := by decide +kernel

private def box27686_18_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1373_left.bind (run row27686Orientation.signs 13 0x7653637276536372a0515031403143a753717051a34175a1a471))).map Grid.toRows)
private def box27686_18_gram1374_run0 : Option (Grid 12) := box27686_18_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1374_run0_eq : (box27686_18_gram1373_left.bind (run row27686Orientation.signs 13 0x7653637276536372a0515031403143a753717051a34175a1a471)) = box27686_18_gram1374_run0 := by decide +kernel

private theorem box27686_18_gram1374_run : box27686_18_gram1373_left.bind (run row27686Orientation.signs 13 0x7653637276536372a0515031403143a753717051a34175a1a471) = box27686_18_gram1374_run0 :=
  box27686_18_gram1374_run0_eq

private def box27686_18_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1374_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1374_left : Option (Grid 12) := box27686_18_gram1374_leftRows.map Grid.ofRows
private theorem box27686_18_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1374_run0 0 0 3 7 (70345649908121) false = box27686_18_gram1374_left := by decide +kernel

private def box27686_18_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1374_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1374_right : Option (Grid 12) := box27686_18_gram1374_rightRows.map Grid.ofRows
private theorem box27686_18_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1374_run0 0 0 3 7 (70345649908121) true = box27686_18_gram1374_right := by decide +kernel

private def box27686_18_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1374_left.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a940974043a782a761a587a38793849381939873a273827321738073a653914390436352a341403132a032709840974084a743a787a380a352736372a371537170313270))).map Grid.toRows)
private def box27686_18_gram1375_run0 : Option (Grid 12) := box27686_18_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1375_run0_eq : (box27686_18_gram1374_left.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a940974043a782a761a587a38793849381939873a273827321738073a653914390436352a341403132a032709840974084a743a787a380a352736372a371537170313270)) = box27686_18_gram1375_run0 := by decide +kernel

private def box27686_18_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1375_run0.bind (run row27686Orientation.signs 23 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a9409740))).map Grid.toRows)
private def box27686_18_gram1375_run32 : Option (Grid 12) := box27686_18_gram1375_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1375_run32_eq : (box27686_18_gram1375_run0.bind (run row27686Orientation.signs 23 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a9409740)) = box27686_18_gram1375_run32 := by decide +kernel

private theorem box27686_18_gram1375_run : box27686_18_gram1374_left.bind (run row27686Orientation.signs 55 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a940974043a782a761a587a38793849381939873a273827321738073a653914390436352a341403132a032709840974084a743a787a380a352736372a371537170313270) = box27686_18_gram1375_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a940974043a782a761a587a38793849381939873a273827321738073a653914390436352a341403132a032709840974084a743a787a380a352736372a371537170313270 box27686_18_gram1375_run0_eq (box27686_18_gram1375_run32_eq)

def box27686_18_gram1375 : Tree 12 := .close 55 0x98b6987396718621762186b996b882a796a561a587a38193a9839873827395718741a341a621862184a0a940974043a782a761a587a38793849381939873a273827321738073a653914390436352a341403132a032709840974084a743a787a380a352736372a371537170313270
private theorem box27686_18_gram1375_checked : box27686_18_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1374_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1375_run (by decide +kernel)

private def box27686_18_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1374_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a581938073a653984363529571874184a082a0a940974084938193a983a2735273217380739143904340313270984084a743a787a3a07380736372a371537132717031))).map Grid.toRows)
private def box27686_18_gram1376_run0 : Option (Grid 12) := box27686_18_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1376_run0_eq : (box27686_18_gram1374_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a581938073a653984363529571874184a082a0a940974084938193a983a2735273217380739143904340313270984084a743a787a3a07380736372a371537132717031)) = box27686_18_gram1376_run0 := by decide +kernel

private def box27686_18_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1376_run0.bind (run row27686Orientation.signs 16 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a58193))).map Grid.toRows)
private def box27686_18_gram1376_run32 : Option (Grid 12) := box27686_18_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1376_run32_eq : (box27686_18_gram1376_run0.bind (run row27686Orientation.signs 16 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a58193)) = box27686_18_gram1376_run32 := by decide +kernel

private theorem box27686_18_gram1376_run : box27686_18_gram1374_right.bind (run row27686Orientation.signs 48 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a581938073a653984363529571874184a082a0a940974084938193a983a2735273217380739143904340313270984084a743a787a3a07380736372a371537132717031) = box27686_18_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a581938073a653984363529571874184a082a0a940974084938193a983a2735273217380739143904340313270984084a743a787a3a07380736372a371537132717031 box27686_18_gram1376_run0_eq (box27686_18_gram1376_run32_eq)

def box27686_18_gram1376 : Tree 12 := .close 48 0x98b696718621762186b996b882a796a561a58741a6218621984082a761a581938073a653984363529571874184a082a0a940974084938193a983a2735273217380739143904340313270984084a743a787a3a07380736372a371537132717031
private theorem box27686_18_gram1376_checked : box27686_18_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1374_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1376_run (by decide +kernel)

def box27686_18_gram1374 : Tree 12 := .split 13 0x7653637276536372a0515031403143a753717051a34175a1a471 3 7 (70345649908121) box27686_18_gram1375 box27686_18_gram1376
private theorem box27686_18_gram1374_checked : box27686_18_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1373_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1374_run box27686_18_gram1374_left_eq box27686_18_gram1374_right_eq box27686_18_gram1375_checked box27686_18_gram1376_checked

private def box27686_18_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1373_right.bind (run row27686Orientation.signs 32 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a653635263727653637280a3a27382735273217376536372a051503132709840974032a787a38073765391439043637253717051a341403184a743a787a175a1a471a341))).map Grid.toRows)
private def box27686_18_gram1377_run0 : Option (Grid 12) := box27686_18_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1377_run0_eq : (box27686_18_gram1373_right.bind (run row27686Orientation.signs 32 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a653635263727653637280a3a27382735273217376536372a051503132709840974032a787a38073765391439043637253717051a341403184a743a787a175a1a471a341)) = box27686_18_gram1377_run0 := by decide +kernel

private def box27686_18_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1377_run0.bind (run row27686Orientation.signs 32 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a6536352))).map Grid.toRows)
private def box27686_18_gram1377_run32 : Option (Grid 12) := box27686_18_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1377_run32_eq : (box27686_18_gram1377_run0.bind (run row27686Orientation.signs 32 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a6536352)) = box27686_18_gram1377_run32 := by decide +kernel

private def box27686_18_gram1377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1377_run32.bind (run row27686Orientation.signs 4 0x86b998b661a5a671))).map Grid.toRows)
private def box27686_18_gram1377_run64 : Option (Grid 12) := box27686_18_gram1377_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1377_run64_eq : (box27686_18_gram1377_run32.bind (run row27686Orientation.signs 4 0x86b998b661a5a671)) = box27686_18_gram1377_run64 := by decide +kernel

private theorem box27686_18_gram1377_run : box27686_18_gram1373_right.bind (run row27686Orientation.signs 68 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a653635263727653637280a3a27382735273217376536372a051503132709840974032a787a38073765391439043637253717051a341403184a743a787a175a1a471a341) = box27686_18_gram1377_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a653635263727653637280a3a27382735273217376536372a051503132709840974032a787a38073765391439043637253717051a341403184a743a787a175a1a471a341 box27686_18_gram1377_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a6536352 box27686_18_gram1377_run32_eq (box27686_18_gram1377_run64_eq))

private def box27686_18_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1377_run64 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1377_left : Option (Grid 12) := box27686_18_gram1377_leftRows.map Grid.ofRows
private theorem box27686_18_gram1377_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1377_run64 0 0 3 7 (70345649908121) false = box27686_18_gram1377_left := by decide +kernel

private def box27686_18_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1377_run64 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1377_right : Option (Grid 12) := box27686_18_gram1377_rightRows.map Grid.ofRows
private theorem box27686_18_gram1377_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1377_run64 0 0 3 7 (70345649908121) true = box27686_18_gram1377_right := by decide +kernel

private def box27686_18_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1377_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a581939873827321739143873296718261a6218621762132709840974086b943a798b687a38193a2738273217391439043a3714371703186213270))).map Grid.toRows)
private def box27686_18_gram1378_run0 : Option (Grid 12) := box27686_18_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1378_run0_eq : (box27686_18_gram1377_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a581939873827321739143873296718261a6218621762132709840974086b943a798b687a38193a2738273217391439043a3714371703186213270)) = box27686_18_gram1378_run0 := by decide +kernel

private def box27686_18_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1378_run0.bind (run row27686Orientation.signs 3 0x8162826186b9))).map Grid.toRows)
private def box27686_18_gram1378_run32 : Option (Grid 12) := box27686_18_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1378_run32_eq : (box27686_18_gram1378_run0.bind (run row27686Orientation.signs 3 0x8162826186b9)) = box27686_18_gram1378_run32 := by decide +kernel

private theorem box27686_18_gram1378_run : box27686_18_gram1377_left.bind (run row27686Orientation.signs 35 0x8162826186b996b898b661a581939873827321739143873296718261a6218621762132709840974086b943a798b687a38193a2738273217391439043a3714371703186213270) = box27686_18_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8162826186b996b898b661a581939873827321739143873296718261a6218621762132709840974086b943a798b687a38193a2738273217391439043a3714371703186213270 box27686_18_gram1378_run0_eq (box27686_18_gram1378_run32_eq)

def box27686_18_gram1378 : Tree 12 := .close 35 0x8162826186b996b898b661a581939873827321739143873296718261a6218621762132709840974086b943a798b687a38193a2738273217391439043a3714371703186213270
private theorem box27686_18_gram1378_checked : box27686_18_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1377_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1378_run (by decide +kernel)

private def box27686_18_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1377_right.bind (run row27686Orientation.signs 32 0x976176219740213096b832a798b661a59873914390438732a67196718261a651a351403186217621327098409740213086b984a743a732a798b661a587a381938273a6719671a37153718261a6517031862176213270))).map Grid.toRows)
private def box27686_18_gram1379_run0 : Option (Grid 12) := box27686_18_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1379_run0_eq : (box27686_18_gram1377_right.bind (run row27686Orientation.signs 32 0x976176219740213096b832a798b661a59873914390438732a67196718261a651a351403186217621327098409740213086b984a743a732a798b661a587a381938273a6719671a37153718261a6517031862176213270)) = box27686_18_gram1379_run0 := by decide +kernel

private def box27686_18_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1379_run0.bind (run row27686Orientation.signs 11 0x976176219740213096b832a798b661a5987391439043))).map Grid.toRows)
private def box27686_18_gram1379_run32 : Option (Grid 12) := box27686_18_gram1379_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1379_run32_eq : (box27686_18_gram1379_run0.bind (run row27686Orientation.signs 11 0x976176219740213096b832a798b661a5987391439043)) = box27686_18_gram1379_run32 := by decide +kernel

private theorem box27686_18_gram1379_run : box27686_18_gram1377_right.bind (run row27686Orientation.signs 43 0x976176219740213096b832a798b661a59873914390438732a67196718261a651a351403186217621327098409740213086b984a743a732a798b661a587a381938273a6719671a37153718261a6517031862176213270) = box27686_18_gram1379_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x976176219740213096b832a798b661a59873914390438732a67196718261a651a351403186217621327098409740213086b984a743a732a798b661a587a381938273a6719671a37153718261a6517031862176213270 box27686_18_gram1379_run0_eq (box27686_18_gram1379_run32_eq)

def box27686_18_gram1379 : Tree 12 := .close 43 0x976176219740213096b832a798b661a59873914390438732a67196718261a651a351403186217621327098409740213086b984a743a732a798b661a587a381938273a6719671a37153718261a6517031862176213270
private theorem box27686_18_gram1379_checked : box27686_18_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1377_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1379_run (by decide +kernel)

def box27686_18_gram1377 : Tree 12 := .split 68 0x86b998b661a5a671967186217621984086b984a761a5807387a19671a651a621762161a58193a621984084a761a5a62161a587a1a62161a58193a621984084a761a58493a653635263727653637280a3a27382735273217376536372a051503132709840974032a787a38073765391439043637253717051a341403184a743a787a175a1a471a341 3 7 (70345649908121) box27686_18_gram1378 box27686_18_gram1379
private theorem box27686_18_gram1377_checked : box27686_18_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1373_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1377_run box27686_18_gram1377_left_eq box27686_18_gram1377_right_eq box27686_18_gram1378_checked box27686_18_gram1379_checked

def box27686_18_gram1373 : Tree 12 := .split 6 0x503132705073537143717031 1 10 (149803737569230) box27686_18_gram1374 box27686_18_gram1377
private theorem box27686_18_gram1373_checked : box27686_18_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1369_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1373_run box27686_18_gram1373_left_eq box27686_18_gram1373_right_eq box27686_18_gram1374_checked box27686_18_gram1377_checked

def box27686_18_gram1369 : Tree 12 := .split 0 0x0 1 7 (-80811193547058) box27686_18_gram1370 box27686_18_gram1373
private theorem box27686_18_gram1369_checked : box27686_18_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1368_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1369_run box27686_18_gram1369_left_eq box27686_18_gram1369_right_eq box27686_18_gram1370_checked box27686_18_gram1373_checked

private def box27686_18_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1368_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_18_gram1380_run0 : Option (Grid 12) := box27686_18_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1380_run0_eq : (box27686_18_gram1368_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_18_gram1380_run0 := by decide +kernel

private theorem box27686_18_gram1380_run : box27686_18_gram1368_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_18_gram1380_run0 :=
  box27686_18_gram1380_run0_eq

private def box27686_18_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1380_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1380_left : Option (Grid 12) := box27686_18_gram1380_leftRows.map Grid.ofRows
private theorem box27686_18_gram1380_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1380_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1380_left := by decide +kernel

private def box27686_18_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1380_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1380_right : Option (Grid 12) := box27686_18_gram1380_rightRows.map Grid.ofRows
private theorem box27686_18_gram1380_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1380_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1380_right := by decide +kernel

private def box27686_18_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1380_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_18_gram1381_run0 : Option (Grid 12) := box27686_18_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1381_run0_eq : (box27686_18_gram1380_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_18_gram1381_run0 := by decide +kernel

private theorem box27686_18_gram1381_run : box27686_18_gram1380_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_18_gram1381_run0 :=
  box27686_18_gram1381_run0_eq

def box27686_18_gram1381 : Tree 12 := .close 2 0x71a57531
private theorem box27686_18_gram1381_checked : box27686_18_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1380_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1381_run (by decide +kernel)

private def box27686_18_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1380_right.bind (run row27686Orientation.signs 14 0x63727653637254315031327043a753717051807375a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram1382_run0 : Option (Grid 12) := box27686_18_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1382_run0_eq : (box27686_18_gram1380_right.bind (run row27686Orientation.signs 14 0x63727653637254315031327043a753717051807375a1a471a3717031)) = box27686_18_gram1382_run0 := by decide +kernel

private theorem box27686_18_gram1382_run : box27686_18_gram1380_right.bind (run row27686Orientation.signs 14 0x63727653637254315031327043a753717051807375a1a471a3717031) = box27686_18_gram1382_run0 :=
  box27686_18_gram1382_run0_eq

private def box27686_18_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1382_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1382_left : Option (Grid 12) := box27686_18_gram1382_leftRows.map Grid.ofRows
private theorem box27686_18_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1382_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1382_left := by decide +kernel

private def box27686_18_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1382_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1382_right : Option (Grid 12) := box27686_18_gram1382_rightRows.map Grid.ofRows
private theorem box27686_18_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1382_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1382_right := by decide +kernel

private def box27686_18_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1382_left.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a082a043a761a58073a65391436352403121a087a38493a2735273217376536372a451a3514351a051543150313270984054715371705184a743a787a375a1a471))).map Grid.toRows)
private def box27686_18_gram1383_run0 : Option (Grid 12) := box27686_18_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1383_run0_eq : (box27686_18_gram1382_left.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a082a043a761a58073a65391436352403121a087a38493a2735273217376536372a451a3514351a051543150313270984054715371705184a743a787a375a1a471)) = box27686_18_gram1383_run0 := by decide +kernel

private def box27686_18_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1383_run0.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a0))).map Grid.toRows)
private def box27686_18_gram1383_run32 : Option (Grid 12) := box27686_18_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1383_run32_eq : (box27686_18_gram1383_run0.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a0)) = box27686_18_gram1383_run32 := by decide +kernel

private def box27686_18_gram1383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1383_run32.bind (run row27686Orientation.signs 8 0x21a7a283a273a382826186b996b898b6))).map Grid.toRows)
private def box27686_18_gram1383_run64 : Option (Grid 12) := box27686_18_gram1383_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1383_run64_eq : (box27686_18_gram1383_run32.bind (run row27686Orientation.signs 8 0x21a7a283a273a382826186b996b898b6)) = box27686_18_gram1383_run64 := by decide +kernel

private theorem box27686_18_gram1383_run : box27686_18_gram1382_left.bind (run row27686Orientation.signs 72 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a082a043a761a58073a65391436352403121a087a38493a2735273217376536372a451a3514351a051543150313270984054715371705184a743a787a375a1a471) = box27686_18_gram1383_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a082a043a761a58073a65391436352403121a087a38493a2735273217376536372a451a3514351a051543150313270984054715371705184a743a787a375a1a471 box27686_18_gram1383_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a0 box27686_18_gram1383_run32_eq (box27686_18_gram1383_run64_eq))

def box27686_18_gram1383 : Tree 12 := .close 72 0x21a7a283a273a382826186b996b898b661a581939143a6719671862176219840974086b943a796756175849381939543914396719571a4515431403176219840974043a761a5a45154314031a62184a082a043a761a58073a65391436352403121a087a38493a2735273217376536372a451a3514351a051543150313270984054715371705184a743a787a375a1a471
private theorem box27686_18_gram1383_checked : box27686_18_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1382_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1383_run (by decide +kernel)

private def box27686_18_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1382_right.bind (run row27686Orientation.signs 32 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a94098409740213043a761a5765391439043635254715371a451705154314031a62132a0213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051))).map Grid.toRows)
private def box27686_18_gram1384_run0 : Option (Grid 12) := box27686_18_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1384_run0_eq : (box27686_18_gram1382_right.bind (run row27686Orientation.signs 32 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a94098409740213043a761a5765391439043635254715371a451705154314031a62132a0213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051)) = box27686_18_gram1384_run0 := by decide +kernel

private def box27686_18_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1384_run0.bind (run row27686Orientation.signs 32 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a940))).map Grid.toRows)
private def box27686_18_gram1384_run32 : Option (Grid 12) := box27686_18_gram1384_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1384_run32_eq : (box27686_18_gram1384_run0.bind (run row27686Orientation.signs 32 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a940)) = box27686_18_gram1384_run32 := by decide +kernel

private def box27686_18_gram1384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1384_run32.bind (run row27686Orientation.signs 9 0x976176219740213096b898b661a5967590a3))).map Grid.toRows)
private def box27686_18_gram1384_run64 : Option (Grid 12) := box27686_18_gram1384_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1384_run64_eq : (box27686_18_gram1384_run32.bind (run row27686Orientation.signs 9 0x976176219740213096b898b661a5967590a3)) = box27686_18_gram1384_run64 := by decide +kernel

private theorem box27686_18_gram1384_run : box27686_18_gram1382_right.bind (run row27686Orientation.signs 73 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a94098409740213043a761a5765391439043635254715371a451705154314031a62132a0213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051) = box27686_18_gram1384_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a94098409740213043a761a5765391439043635254715371a451705154314031a62132a0213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051 box27686_18_gram1384_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a940 box27686_18_gram1384_run32_eq (box27686_18_gram1384_run64_eq))

def box27686_18_gram1384 : Tree 12 := .close 73 0x976176219740213096b898b661a5967590a3a671a6218621762132a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a3514351a0515031403176213270a94098409740213043a761a5765391439043635254715371a451705154314031a62132a0213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051
private theorem box27686_18_gram1384_checked : box27686_18_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1382_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1384_run (by decide +kernel)

def box27686_18_gram1382 : Tree 12 := .split 14 0x63727653637254315031327043a753717051807375a1a471a3717031 1 10 (149803737569230) box27686_18_gram1383 box27686_18_gram1384
private theorem box27686_18_gram1382_checked : box27686_18_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1380_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1382_run box27686_18_gram1382_left_eq box27686_18_gram1382_right_eq box27686_18_gram1383_checked box27686_18_gram1384_checked

def box27686_18_gram1380 : Tree 12 := .split 3 0x507332717531 1 7 (-80811193547058) box27686_18_gram1381 box27686_18_gram1382
private theorem box27686_18_gram1380_checked : box27686_18_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1368_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1380_run box27686_18_gram1380_left_eq box27686_18_gram1380_right_eq box27686_18_gram1381_checked box27686_18_gram1382_checked

def box27686_18_gram1368 : Tree 12 := .split 1 0x75a1 3 7 (76300079227523) box27686_18_gram1369 box27686_18_gram1380
theorem box27686_18_gram1368_checked : box27686_18_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1368_run box27686_18_gram1368_left_eq box27686_18_gram1368_right_eq box27686_18_gram1369_checked box27686_18_gram1380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
