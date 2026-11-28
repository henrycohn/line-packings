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
private def box27686_21_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1588_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_21_gram1589_run0 : Option (Grid 12) := box27686_21_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1589_run0_eq : (box27686_21_gram1588_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_21_gram1589_run0 := by decide +kernel

private theorem box27686_21_gram1589_run : box27686_21_gram1588_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_21_gram1589_run0 :=
  box27686_21_gram1589_run0_eq

private def box27686_21_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1589_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1589_left : Option (Grid 12) := box27686_21_gram1589_leftRows.map Grid.ofRows
private theorem box27686_21_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1589_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1589_left := by decide +kernel

private def box27686_21_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1589_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1589_right : Option (Grid 12) := box27686_21_gram1589_rightRows.map Grid.ofRows
private theorem box27686_21_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1589_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1589_right := by decide +kernel

private def box27686_21_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1589_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_21_gram1590_run0 : Option (Grid 12) := box27686_21_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1590_run0_eq : (box27686_21_gram1589_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_21_gram1590_run0 := by decide +kernel

private theorem box27686_21_gram1590_run : box27686_21_gram1589_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_21_gram1590_run0 :=
  box27686_21_gram1590_run0_eq

private def box27686_21_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1590_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1590_left : Option (Grid 12) := box27686_21_gram1590_leftRows.map Grid.ofRows
private theorem box27686_21_gram1590_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1590_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1590_left := by decide +kernel

private def box27686_21_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1590_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1590_right : Option (Grid 12) := box27686_21_gram1590_rightRows.map Grid.ofRows
private theorem box27686_21_gram1590_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1590_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1590_right := by decide +kernel

private def box27686_21_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1590_left.bind (run row27686Orientation.signs 24 0x81939840849384a09840849380736372327084a787a3a34140319173a07350739143a471a37163714371327175317031))).map Grid.toRows)
private def box27686_21_gram1591_run0 : Option (Grid 12) := box27686_21_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1591_run0_eq : (box27686_21_gram1590_left.bind (run row27686Orientation.signs 24 0x81939840849384a09840849380736372327084a787a3a34140319173a07350739143a471a37163714371327175317031)) = box27686_21_gram1591_run0 := by decide +kernel

private theorem box27686_21_gram1591_run : box27686_21_gram1590_left.bind (run row27686Orientation.signs 24 0x81939840849384a09840849380736372327084a787a3a34140319173a07350739143a471a37163714371327175317031) = box27686_21_gram1591_run0 :=
  box27686_21_gram1591_run0_eq

private def box27686_21_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1591_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1591_left : Option (Grid 12) := box27686_21_gram1591_leftRows.map Grid.ofRows
private theorem box27686_21_gram1591_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1591_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1591_left := by decide +kernel

private def box27686_21_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1591_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1591_right : Option (Grid 12) := box27686_21_gram1591_rightRows.map Grid.ofRows
private theorem box27686_21_gram1591_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1591_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1591_right := by decide +kernel

private def box27686_21_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1591_left.bind (run row27686Orientation.signs 14 0x90a890a4a983807387a1a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_21_gram1592_run0 : Option (Grid 12) := box27686_21_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1592_run0_eq : (box27686_21_gram1591_left.bind (run row27686Orientation.signs 14 0x90a890a4a983807387a1a341a490a94087a3a983a073a471a051a341)) = box27686_21_gram1592_run0 := by decide +kernel

private theorem box27686_21_gram1592_run : box27686_21_gram1591_left.bind (run row27686Orientation.signs 14 0x90a890a4a983807387a1a341a490a94087a3a983a073a471a051a341) = box27686_21_gram1592_run0 :=
  box27686_21_gram1592_run0_eq

def box27686_21_gram1592 : Tree 12 := .close 14 0x90a890a4a983807387a1a341a490a94087a3a983a073a471a051a341
private theorem box27686_21_gram1592_checked : box27686_21_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1591_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1592_run (by decide +kernel)

private def box27686_21_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1591_right.bind (run row27686Orientation.signs 32 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a084a0a940213090a384938193978352738073914363724351a051503198a03270a94087a3a983a07380737653547153717051a341a67587a375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1593_run0 : Option (Grid 12) := box27686_21_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1593_run0_eq : (box27686_21_gram1591_right.bind (run row27686Orientation.signs 32 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a084a0a940213090a384938193978352738073914363724351a051503198a03270a94087a3a983a07380737653547153717051a341a67587a375a1a471a051a341)) = box27686_21_gram1593_run0 := by decide +kernel

private def box27686_21_gram1593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1593_run0.bind (run row27686Orientation.signs 32 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a0))).map Grid.toRows)
private def box27686_21_gram1593_run32 : Option (Grid 12) := box27686_21_gram1593_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1593_run32_eq : (box27686_21_gram1593_run0.bind (run row27686Orientation.signs 32 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a0)) = box27686_21_gram1593_run32 := by decide +kernel

private def box27686_21_gram1593_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1593_run32.bind (run row27686Orientation.signs 21 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b9))).map Grid.toRows)
private def box27686_21_gram1593_run64 : Option (Grid 12) := box27686_21_gram1593_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1593_run64_eq : (box27686_21_gram1593_run32.bind (run row27686Orientation.signs 21 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b9)) = box27686_21_gram1593_run64 := by decide +kernel

private theorem box27686_21_gram1593_run : box27686_21_gram1591_right.bind (run row27686Orientation.signs 85 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a084a0a940213090a384938193978352738073914363724351a051503198a03270a94087a3a983a07380737653547153717051a341a67587a375a1a471a051a341) = box27686_21_gram1593_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a084a0a940213090a384938193978352738073914363724351a051503198a03270a94087a3a983a07380737653547153717051a341a67587a375a1a471a051a341 box27686_21_gram1593_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a0 box27686_21_gram1593_run32_eq (box27686_21_gram1593_run64_eq))

def box27686_21_gram1593 : Tree 12 := .close 85 0x926596a395a35263a653a382956295718261632186b963a996b861a5a621862192a082a0a940984086b996b861a581939173807387a1a621862184a082a0984086b961a580a498a396a392a390a38193a9839783a27391738073a653635287a182718741a341403187a084a0a940213090a384938193978352738073914363724351a051503198a03270a94087a3a983a07380737653547153717051a341a67587a375a1a471a051a341
private theorem box27686_21_gram1593_checked : box27686_21_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1591_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1593_run (by decide +kernel)

def box27686_21_gram1591 : Tree 12 := .split 24 0x81939840849384a09840849380736372327084a787a3a34140319173a07350739143a471a37163714371327175317031 1 10 (127832457398717) box27686_21_gram1592 box27686_21_gram1593
private theorem box27686_21_gram1591_checked : box27686_21_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1590_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1591_run box27686_21_gram1591_left_eq box27686_21_gram1591_right_eq box27686_21_gram1592_checked box27686_21_gram1593_checked

private def box27686_21_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1590_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031))).map Grid.toRows)
private def box27686_21_gram1594_run0 : Option (Grid 12) := box27686_21_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1594_run0_eq : (box27686_21_gram1590_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031)) = box27686_21_gram1594_run0 := by decide +kernel

private theorem box27686_21_gram1594_run : box27686_21_gram1590_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031) = box27686_21_gram1594_run0 :=
  box27686_21_gram1594_run0_eq

private def box27686_21_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1594_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1594_left : Option (Grid 12) := box27686_21_gram1594_leftRows.map Grid.ofRows
private theorem box27686_21_gram1594_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1594_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1594_left := by decide +kernel

private def box27686_21_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1594_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1594_right : Option (Grid 12) := box27686_21_gram1594_rightRows.map Grid.ofRows
private theorem box27686_21_gram1594_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1594_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1594_right := by decide +kernel

private def box27686_21_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1594_left.bind (run row27686Orientation.signs 32 0x8174817387a1849098408193987391739731903184a0918091749783807387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_21_gram1595_run0 : Option (Grid 12) := box27686_21_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1595_run0_eq : (box27686_21_gram1594_left.bind (run row27686Orientation.signs 32 0x8174817387a1849098408193987391739731903184a0918091749783807387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051)) = box27686_21_gram1595_run0 := by decide +kernel

private def box27686_21_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1595_run0.bind (run row27686Orientation.signs 1 0x8174))).map Grid.toRows)
private def box27686_21_gram1595_run32 : Option (Grid 12) := box27686_21_gram1595_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1595_run32_eq : (box27686_21_gram1595_run0.bind (run row27686Orientation.signs 1 0x8174)) = box27686_21_gram1595_run32 := by decide +kernel

private theorem box27686_21_gram1595_run : box27686_21_gram1594_left.bind (run row27686Orientation.signs 33 0x8174817387a1849098408193987391739731903184a0918091749783807387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051) = box27686_21_gram1595_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8174817387a1849098408193987391739731903184a0918091749783807387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051 box27686_21_gram1595_run0_eq (box27686_21_gram1595_run32_eq)

def box27686_21_gram1595 : Tree 12 := .close 33 0x8174817387a1849098408193987391739731903184a0918091749783807387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051
private theorem box27686_21_gram1595_checked : box27686_21_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1594_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1595_run (by decide +kernel)

private def box27686_21_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1594_right.bind (run row27686Orientation.signs 23 0x87a19840819384a0984084938073a051503198a084a0a94084a787a3a07380735371a341a67587a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1596_run0 : Option (Grid 12) := box27686_21_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1596_run0_eq : (box27686_21_gram1594_right.bind (run row27686Orientation.signs 23 0x87a19840819384a0984084938073a051503198a084a0a94084a787a3a07380735371a341a67587a375a1a471a371)) = box27686_21_gram1596_run0 := by decide +kernel

private theorem box27686_21_gram1596_run : box27686_21_gram1594_right.bind (run row27686Orientation.signs 23 0x87a19840819384a0984084938073a051503198a084a0a94084a787a3a07380735371a341a67587a375a1a471a371) = box27686_21_gram1596_run0 :=
  box27686_21_gram1596_run0_eq

private def box27686_21_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1596_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1596_left : Option (Grid 12) := box27686_21_gram1596_leftRows.map Grid.ofRows
private theorem box27686_21_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1596_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1596_left := by decide +kernel

private def box27686_21_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1596_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1596_right : Option (Grid 12) := box27686_21_gram1596_rightRows.map Grid.ofRows
private theorem box27686_21_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1596_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1596_right := by decide +kernel

private def box27686_21_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1596_left.bind (run row27686Orientation.signs 32 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a092a032a0a9409840974084a79783a27382735273217380739043637287a1a05187415031403132a0327084938193a983765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1597_run0 : Option (Grid 12) := box27686_21_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1597_run0_eq : (box27686_21_gram1596_left.bind (run row27686Orientation.signs 32 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a092a032a0a9409840974084a79783a27382735273217380739043637287a1a05187415031403132a0327084938193a983765391436372a3715371437170313270)) = box27686_21_gram1597_run0 := by decide +kernel

private def box27686_21_gram1597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1597_run0.bind (run row27686Orientation.signs 27 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a0))).map Grid.toRows)
private def box27686_21_gram1597_run32 : Option (Grid 12) := box27686_21_gram1597_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1597_run32_eq : (box27686_21_gram1597_run0.bind (run row27686Orientation.signs 27 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a0)) = box27686_21_gram1597_run32 := by decide +kernel

private theorem box27686_21_gram1597_run : box27686_21_gram1596_left.bind (run row27686Orientation.signs 59 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a092a032a0a9409840974084a79783a27382735273217380739043637287a1a05187415031403132a0327084938193a983765391436372a3715371437170313270) = box27686_21_gram1597_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a092a032a0a9409840974084a79783a27382735273217380739043637287a1a05187415031403132a0327084938193a983765391436372a3715371437170313270 box27686_21_gram1597_run0_eq (box27686_21_gram1597_run32_eq)

def box27686_21_gram1597 : Tree 12 := .close 59 0x52969675956296719571762196b861a591749783769287a1a6218621984086b982a761a596a392a3819391738073a6536352874184a092a032a0a9409840974084a79783a27382735273217380739043637287a1a05187415031403132a0327084938193a983765391436372a3715371437170313270
private theorem box27686_21_gram1597_checked : box27686_21_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1596_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1597_run (by decide +kernel)

private def box27686_21_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1596_right.bind (run row27686Orientation.signs 32 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0a980a9409840974091749783a27382735273217380739043637287a18741403184a0327084938193a0738073765391436372a371637153714371327170313270))).map Grid.toRows)
private def box27686_21_gram1598_run0 : Option (Grid 12) := box27686_21_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1598_run0_eq : (box27686_21_gram1596_right.bind (run row27686Orientation.signs 32 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0a980a9409840974091749783a27382735273217380739043637287a18741403184a0327084938193a0738073765391436372a371637153714371327170313270)) = box27686_21_gram1598_run0 := by decide +kernel

private def box27686_21_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1598_run0.bind (run row27686Orientation.signs 28 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0))).map Grid.toRows)
private def box27686_21_gram1598_run32 : Option (Grid 12) := box27686_21_gram1598_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1598_run32_eq : (box27686_21_gram1598_run0.bind (run row27686Orientation.signs 28 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0)) = box27686_21_gram1598_run32 := by decide +kernel

private theorem box27686_21_gram1598_run : box27686_21_gram1596_right.bind (run row27686Orientation.signs 60 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0a980a9409840974091749783a27382735273217380739043637287a18741403184a0327084938193a0738073765391436372a371637153714371327170313270) = box27686_21_gram1598_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0a980a9409840974091749783a27382735273217380739043637287a18741403184a0327084938193a0738073765391436372a371637153714371327170313270 box27686_21_gram1598_run0_eq (box27686_21_gram1598_run32_eq)

def box27686_21_gram1598 : Tree 12 := .close 60 0x529696759765956296719571762196b861a591749783769287a1a621862192a0984086b982a761a596a392a381939173a6536352874184a0a980a9409840974091749783a27382735273217380739043637287a18741403184a0327084938193a0738073765391436372a371637153714371327170313270
private theorem box27686_21_gram1598_checked : box27686_21_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1596_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1598_run (by decide +kernel)

def box27686_21_gram1596 : Tree 12 := .split 23 0x87a19840819384a0984084938073a051503198a084a0a94084a787a3a07380735371a341a67587a375a1a471a371 3 7 (71398999615279) box27686_21_gram1597 box27686_21_gram1598
private theorem box27686_21_gram1596_checked : box27686_21_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1594_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1596_run box27686_21_gram1596_left_eq box27686_21_gram1596_right_eq box27686_21_gram1597_checked box27686_21_gram1598_checked

def box27686_21_gram1594 : Tree 12 := .split 6 0x403184939143637143717031 1 10 (127832457398717) box27686_21_gram1595 box27686_21_gram1596
private theorem box27686_21_gram1594_checked : box27686_21_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1590_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1594_run box27686_21_gram1594_left_eq box27686_21_gram1594_right_eq box27686_21_gram1595_checked box27686_21_gram1596_checked

def box27686_21_gram1590 : Tree 12 := .split 3 0x923032707031 1 7 (-82107188418115) box27686_21_gram1591 box27686_21_gram1594
private theorem box27686_21_gram1590_checked : box27686_21_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1589_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1590_run box27686_21_gram1590_left_eq box27686_21_gram1590_right_eq box27686_21_gram1591_checked box27686_21_gram1594_checked

private def box27686_21_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1589_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_21_gram1599_run0 : Option (Grid 12) := box27686_21_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1599_run0_eq : (box27686_21_gram1589_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_21_gram1599_run0 := by decide +kernel

private theorem box27686_21_gram1599_run : box27686_21_gram1589_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_21_gram1599_run0 :=
  box27686_21_gram1599_run0_eq

private def box27686_21_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1599_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1599_left : Option (Grid 12) := box27686_21_gram1599_leftRows.map Grid.ofRows
private theorem box27686_21_gram1599_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1599_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1599_left := by decide +kernel

private def box27686_21_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1599_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1599_right : Option (Grid 12) := box27686_21_gram1599_rightRows.map Grid.ofRows
private theorem box27686_21_gram1599_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1599_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1599_right := by decide +kernel

private def box27686_21_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1599_left.bind (run row27686Orientation.signs 32 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493807375a1a47154714351a051403198a084a0a9409840a17587a3a073807375a154714351403184a7a375a175849375a1a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_21_gram1600_run0 : Option (Grid 12) := box27686_21_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1600_run0_eq : (box27686_21_gram1599_left.bind (run row27686Orientation.signs 32 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493807375a1a47154714351a051403198a084a0a9409840a17587a3a073807375a154714351403184a7a375a175849375a1a4715471a37153714371873175317031)) = box27686_21_gram1600_run0 := by decide +kernel

private def box27686_21_gram1600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1600_run0.bind (run row27686Orientation.signs 21 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493))).map Grid.toRows)
private def box27686_21_gram1600_run32 : Option (Grid 12) := box27686_21_gram1600_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1600_run32_eq : (box27686_21_gram1600_run0.bind (run row27686Orientation.signs 21 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493)) = box27686_21_gram1600_run32 := by decide +kernel

private theorem box27686_21_gram1600_run : box27686_21_gram1599_left.bind (run row27686Orientation.signs 53 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493807375a1a47154714351a051403198a084a0a9409840a17587a3a073807375a154714351403184a7a375a175849375a1a4715471a37153714371873175317031) = box27686_21_gram1600_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493807375a1a47154714351a051403198a084a0a9409840a17587a3a073807375a154714351403184a7a375a175849375a1a4715471a37153714371873175317031 box27686_21_gram1600_run0_eq (box27686_21_gram1600_run32_eq)

def box27686_21_gram1600 : Tree 12 := .close 53 0x71a5a174a490a980984090a880a4a0848493a98380734351a051403187a084a0a480a940a175a0848493807375a1a47154714351a051403198a084a0a9409840a17587a3a073807375a154714351403184a7a375a175849375a1a4715471a37153714371873175317031
private theorem box27686_21_gram1600_checked : box27686_21_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1599_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1600_run (by decide +kernel)

private def box27686_21_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1599_right.bind (run row27686Orientation.signs 20 0x81939840849384a0984097405031403184a084a787a3a07380739143a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1601_run0 : Option (Grid 12) := box27686_21_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1601_run0_eq : (box27686_21_gram1599_right.bind (run row27686Orientation.signs 20 0x81939840849384a0984097405031403184a084a787a3a07380739143a471a3716371537143717031)) = box27686_21_gram1601_run0 := by decide +kernel

private theorem box27686_21_gram1601_run : box27686_21_gram1599_right.bind (run row27686Orientation.signs 20 0x81939840849384a0984097405031403184a084a787a3a07380739143a471a3716371537143717031) = box27686_21_gram1601_run0 :=
  box27686_21_gram1601_run0_eq

private def box27686_21_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1601_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1601_left : Option (Grid 12) := box27686_21_gram1601_leftRows.map Grid.ofRows
private theorem box27686_21_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1601_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1601_left := by decide +kernel

private def box27686_21_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1601_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1601_right : Option (Grid 12) := box27686_21_gram1601_rightRows.map Grid.ofRows
private theorem box27686_21_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1601_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1601_right := by decide +kernel

private def box27686_21_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1601_left.bind (run row27686Orientation.signs 32 0x81a787a4719481749783917387a1a481874184a08490984090a8a084819397839173807387a1874184a08490a480a940a084917498a384938193a98397839873807387a198a084a0a94087a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_21_gram1602_run0 : Option (Grid 12) := box27686_21_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1602_run0_eq : (box27686_21_gram1601_left.bind (run row27686Orientation.signs 32 0x81a787a4719481749783917387a1a481874184a08490984090a8a084819397839173807387a1874184a08490a480a940a084917498a384938193a98397839873807387a198a084a0a94087a380a3a073a471a371a051)) = box27686_21_gram1602_run0 := by decide +kernel

private def box27686_21_gram1602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1602_run0.bind (run row27686Orientation.signs 11 0x81a787a4719481749783917387a1a481874184a08490))).map Grid.toRows)
private def box27686_21_gram1602_run32 : Option (Grid 12) := box27686_21_gram1602_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1602_run32_eq : (box27686_21_gram1602_run0.bind (run row27686Orientation.signs 11 0x81a787a4719481749783917387a1a481874184a08490)) = box27686_21_gram1602_run32 := by decide +kernel

private theorem box27686_21_gram1602_run : box27686_21_gram1601_left.bind (run row27686Orientation.signs 43 0x81a787a4719481749783917387a1a481874184a08490984090a8a084819397839173807387a1874184a08490a480a940a084917498a384938193a98397839873807387a198a084a0a94087a380a3a073a471a371a051) = box27686_21_gram1602_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81a787a4719481749783917387a1a481874184a08490984090a8a084819397839173807387a1874184a08490a480a940a084917498a384938193a98397839873807387a198a084a0a94087a380a3a073a471a371a051 box27686_21_gram1602_run0_eq (box27686_21_gram1602_run32_eq)

def box27686_21_gram1602 : Tree 12 := .close 43 0x81a787a4719481749783917387a1a481874184a08490984090a8a084819397839173807387a1874184a08490a480a940a084917498a384938193a98397839873807387a198a084a0a94087a380a3a073a471a371a051
private theorem box27686_21_gram1602_checked : box27686_21_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1601_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1602_run (by decide +kernel)

private def box27686_21_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1601_right.bind (run row27686Orientation.signs 15 0x6372527376536372327098408073547153717051a67587a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1603_run0 : Option (Grid 12) := box27686_21_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1603_run0_eq : (box27686_21_gram1601_right.bind (run row27686Orientation.signs 15 0x6372527376536372327098408073547153717051a67587a375a1a471a371)) = box27686_21_gram1603_run0 := by decide +kernel

private theorem box27686_21_gram1603_run : box27686_21_gram1601_right.bind (run row27686Orientation.signs 15 0x6372527376536372327098408073547153717051a67587a375a1a471a371) = box27686_21_gram1603_run0 :=
  box27686_21_gram1603_run0_eq

private def box27686_21_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1603_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1603_left : Option (Grid 12) := box27686_21_gram1603_leftRows.map Grid.ofRows
private theorem box27686_21_gram1603_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1603_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1603_left := by decide +kernel

private def box27686_21_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1603_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1603_right : Option (Grid 12) := box27686_21_gram1603_rightRows.map Grid.ofRows
private theorem box27686_21_gram1603_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1603_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1603_right := by decide +kernel

private def box27686_21_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1603_left.bind (run row27686Orientation.signs 32 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940974061a58193827321738073a6537653984395439143635287a1957187415431403184a0327043a787a3849381935273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1604_run0 : Option (Grid 12) := box27686_21_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1604_run0_eq : (box27686_21_gram1603_left.bind (run row27686Orientation.signs 32 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940974061a58193827321738073a6537653984395439143635287a1957187415431403184a0327043a787a3849381935273a07380739143a3715371437170313270)) = box27686_21_gram1604_run0 := by decide +kernel

private def box27686_21_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1604_run0.bind (run row27686Orientation.signs 17 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940))).map Grid.toRows)
private def box27686_21_gram1604_run32 : Option (Grid 12) := box27686_21_gram1604_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1604_run32_eq : (box27686_21_gram1604_run0.bind (run row27686Orientation.signs 17 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940)) = box27686_21_gram1604_run32 := by decide +kernel

private theorem box27686_21_gram1604_run : box27686_21_gram1603_left.bind (run row27686Orientation.signs 49 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940974061a58193827321738073a6537653984395439143635287a1957187415431403184a0327043a787a3849381935273a07380739143a3715371437170313270) = box27686_21_gram1604_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940974061a58193827321738073a6537653984395439143635287a1957187415431403184a0327043a787a3849381935273a07380739143a3715371437170313270 box27686_21_gram1604_run0_eq (box27686_21_gram1604_run32_eq)

def box27686_21_gram1604 : Tree 12 := .close 49 0x862186b996b882a79675617596a397838273984387a1957187418621762184a0a940974061a58193827321738073a6537653984395439143635287a1957187415431403184a0327043a787a3849381935273a07380739143a3715371437170313270
private theorem box27686_21_gram1604_checked : box27686_21_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1603_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1604_run (by decide +kernel)

private def box27686_21_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1603_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143635287a19571a3514351762184a03270a940213043a761a5a37587a381935273a0738073a6537653914363525471a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_21_gram1605_run0 : Option (Grid 12) := box27686_21_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1605_run0_eq : (box27686_21_gram1603_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143635287a19571a3514351762184a03270a940213043a761a5a37587a381935273a0738073a6537653914363525471a37163715371437132717051753170313270)) = box27686_21_gram1605_run0 := by decide +kernel

private def box27686_21_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1605_run0.bind (run row27686Orientation.signs 19 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143))).map Grid.toRows)
private def box27686_21_gram1605_run32 : Option (Grid 12) := box27686_21_gram1605_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1605_run32_eq : (box27686_21_gram1605_run0.bind (run row27686Orientation.signs 19 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143)) = box27686_21_gram1605_run32 := by decide +kernel

private theorem box27686_21_gram1605_run : box27686_21_gram1603_right.bind (run row27686Orientation.signs 51 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143635287a19571a3514351762184a03270a940213043a761a5a37587a381935273a0738073a6537653914363525471a37163715371437132717051753170313270) = box27686_21_gram1605_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143635287a19571a3514351762184a03270a940213043a761a5a37587a381935273a0738073a6537653914363525471a37163715371437132717051753170313270 box27686_21_gram1605_run0_eq (box27686_21_gram1605_run32_eq)

def box27686_21_gram1605 : Tree 12 := .close 51 0x862182a0213086b996b89675617598a396a38193a98397838673a273a0738073984395439143635287a19571a3514351762184a03270a940213043a761a5a37587a381935273a0738073a6537653914363525471a37163715371437132717051753170313270
private theorem box27686_21_gram1605_checked : box27686_21_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1603_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1605_run (by decide +kernel)

def box27686_21_gram1603 : Tree 12 := .split 15 0x6372527376536372327098408073547153717051a67587a375a1a471a371 3 7 (83264449919583) box27686_21_gram1604 box27686_21_gram1605
private theorem box27686_21_gram1603_checked : box27686_21_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1601_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1603_run box27686_21_gram1603_left_eq box27686_21_gram1603_right_eq box27686_21_gram1604_checked box27686_21_gram1605_checked

def box27686_21_gram1601 : Tree 12 := .split 20 0x81939840849384a0984097405031403184a084a787a3a07380739143a471a3716371537143717031 1 10 (127832457398717) box27686_21_gram1602 box27686_21_gram1603
private theorem box27686_21_gram1601_checked : box27686_21_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1599_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1601_run box27686_21_gram1601_left_eq box27686_21_gram1601_right_eq box27686_21_gram1602_checked box27686_21_gram1603_checked

def box27686_21_gram1599 : Tree 12 := .split 2 0x32717531 1 7 (-82107188418115) box27686_21_gram1600 box27686_21_gram1601
private theorem box27686_21_gram1599_checked : box27686_21_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1589_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1599_run box27686_21_gram1599_left_eq box27686_21_gram1599_right_eq box27686_21_gram1600_checked box27686_21_gram1601_checked

def box27686_21_gram1589 : Tree 12 := .split 3 0xa051507375a1 3 7 (77331724767431) box27686_21_gram1590 box27686_21_gram1599
theorem box27686_21_gram1589_checked : box27686_21_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1588_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1589_run box27686_21_gram1589_left_eq box27686_21_gram1589_right_eq box27686_21_gram1590_checked box27686_21_gram1599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
