module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram5_left.bind (run row36647Orientation.signs 8 0xa2654265216565a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_13_gram6_run0 : Option (Grid 11) := box36647_13_gram6_run0Rows.map Grid.ofRows
private theorem box36647_13_gram6_run0_eq : (box36647_13_gram5_left.bind (run row36647Orientation.signs 8 0xa2654265216565a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_13_gram6_run0 := by decide +kernel

private def box36647_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram6_run0.bind (run row36647Orientation.signs 6 0xa2654265216565a2a26565a2))).map Grid.toRows)
private def box36647_13_gram6_run8 : Option (Grid 11) := box36647_13_gram6_run8Rows.map Grid.ofRows
private theorem box36647_13_gram6_run8_eq : (box36647_13_gram6_run0.bind (run row36647Orientation.signs 6 0xa2654265216565a2a26565a2)) = box36647_13_gram6_run8 := by decide +kernel

private theorem box36647_13_gram6_run : box36647_13_gram5_left.bind (run row36647Orientation.signs 14 0xa2654265216565a2a26565a221a6a2656194915465a261a5a2659564) = box36647_13_gram6_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa2654265216565a2a26565a221a6a2656194915465a261a5a2659564 box36647_13_gram6_run0_eq (box36647_13_gram6_run8_eq)

private def box36647_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram6_run8 0 0 4 5 (26946558760064) false).map Grid.toRows)
private def box36647_13_gram6_left : Option (Grid 11) := box36647_13_gram6_leftRows.map Grid.ofRows
private theorem box36647_13_gram6_left_eq : splitChild? row36647Orientation.signs box36647_13_gram6_run8 0 0 4 5 (26946558760064) false = box36647_13_gram6_left := by decide +kernel

private def box36647_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram6_run8 0 0 4 5 (26946558760064) true).map Grid.toRows)
private def box36647_13_gram6_right : Option (Grid 11) := box36647_13_gram6_rightRows.map Grid.ofRows
private theorem box36647_13_gram6_right_eq : splitChild? row36647Orientation.signs box36647_13_gram6_run8 0 0 4 5 (26946558760064) true = box36647_13_gram6_right := by decide +kernel

private def box36647_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram6_left.bind (run row36647Orientation.signs 7 0xa465915465a2a26565a2a4524251))).map Grid.toRows)
private def box36647_13_gram7_run0 : Option (Grid 11) := box36647_13_gram7_run0Rows.map Grid.ofRows
private theorem box36647_13_gram7_run0_eq : (box36647_13_gram6_left.bind (run row36647Orientation.signs 7 0xa465915465a2a26565a2a4524251)) = box36647_13_gram7_run0 := by decide +kernel

private theorem box36647_13_gram7_run : box36647_13_gram6_left.bind (run row36647Orientation.signs 7 0xa465915465a2a26565a2a4524251) = box36647_13_gram7_run0 :=
  box36647_13_gram7_run0_eq

private def box36647_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram7_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram7_left : Option (Grid 11) := box36647_13_gram7_leftRows.map Grid.ofRows
private theorem box36647_13_gram7_left_eq : splitChild? row36647Orientation.signs box36647_13_gram7_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram7_left := by decide +kernel

private def box36647_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram7_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram7_right : Option (Grid 11) := box36647_13_gram7_rightRows.map Grid.ofRows
private theorem box36647_13_gram7_right_eq : splitChild? row36647Orientation.signs box36647_13_gram7_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram7_right := by decide +kernel

private def box36647_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram7_left.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6a4654265216586a48694619495646154))).map Grid.toRows)
private def box36647_13_gram8_run0 : Option (Grid 11) := box36647_13_gram8_run0Rows.map Grid.ofRows
private theorem box36647_13_gram8_run0_eq : (box36647_13_gram7_left.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6a4654265216586a48694619495646154)) = box36647_13_gram8_run0 := by decide +kernel

private def box36647_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run0.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6))).map Grid.toRows)
private def box36647_13_gram8_run8 : Option (Grid 11) := box36647_13_gram8_run8Rows.map Grid.ofRows
private theorem box36647_13_gram8_run8_eq : (box36647_13_gram8_run0.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6)) = box36647_13_gram8_run8 := by decide +kernel

private def box36647_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run8.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a964))).map Grid.toRows)
private def box36647_13_gram8_run16 : Option (Grid 11) := box36647_13_gram8_run16Rows.map Grid.ofRows
private theorem box36647_13_gram8_run16_eq : (box36647_13_gram8_run8.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a964)) = box36647_13_gram8_run16 := by decide +kernel

private def box36647_13_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run16.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864))).map Grid.toRows)
private def box36647_13_gram8_run24 : Option (Grid 11) := box36647_13_gram8_run24Rows.map Grid.ofRows
private theorem box36647_13_gram8_run24_eq : (box36647_13_gram8_run16.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864)) = box36647_13_gram8_run24 := by decide +kernel

private def box36647_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run24.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654))).map Grid.toRows)
private def box36647_13_gram8_run32 : Option (Grid 11) := box36647_13_gram8_run32Rows.map Grid.ofRows
private theorem box36647_13_gram8_run32_eq : (box36647_13_gram8_run24.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654)) = box36647_13_gram8_run32 := by decide +kernel

private def box36647_13_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run32.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742))).map Grid.toRows)
private def box36647_13_gram8_run40 : Option (Grid 11) := box36647_13_gram8_run40Rows.map Grid.ofRows
private theorem box36647_13_gram8_run40_eq : (box36647_13_gram8_run32.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742)) = box36647_13_gram8_run40 := by decide +kernel

private def box36647_13_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run40.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a692767694))).map Grid.toRows)
private def box36647_13_gram8_run48 : Option (Grid 11) := box36647_13_gram8_run48Rows.map Grid.ofRows
private theorem box36647_13_gram8_run48_eq : (box36647_13_gram8_run40.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a692767694)) = box36647_13_gram8_run48 := by decide +kernel

private def box36647_13_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run48.bind (run row36647Orientation.signs 8 0x7210716576947083807374928072874292767694765472547083827380737492))).map Grid.toRows)
private def box36647_13_gram8_run56 : Option (Grid 11) := box36647_13_gram8_run56Rows.map Grid.ofRows
private theorem box36647_13_gram8_run56_eq : (box36647_13_gram8_run48.bind (run row36647Orientation.signs 8 0x7210716576947083807374928072874292767694765472547083827380737492)) = box36647_13_gram8_run56 := by decide +kernel

private def box36647_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram8_run56.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742))).map Grid.toRows)
private def box36647_13_gram8_run64 : Option (Grid 11) := box36647_13_gram8_run64Rows.map Grid.ofRows
private theorem box36647_13_gram8_run64_eq : (box36647_13_gram8_run56.bind (run row36647Orientation.signs 8 0x72107165769470838073749280728742)) = box36647_13_gram8_run64 := by decide +kernel

private theorem box36647_13_gram8_run : box36647_13_gram7_left.bind (run row36647Orientation.signs 72 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6a4654265216586a48694619495646154) = box36647_13_gram8_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6a4654265216586a48694619495646154 box36647_13_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6 box36647_13_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a964 box36647_13_gram8_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864 box36647_13_gram8_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654 box36647_13_gram8_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742 box36647_13_gram8_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a692767694 box36647_13_gram8_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x7210716576947083807374928072874292767694765472547083827380737492 box36647_13_gram8_run56_eq (box36647_13_gram8_run64_eq))))))))

def box36647_13_gram8 : Tree 11 := .close 72 0x72107165769470838073749280728742927676947654725470838273807374928092907298428742327082a69276769486547654725470838273749280928742327085a682a692767694986486547654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240524051502185a6a4654265216586a48694619495646154
private theorem box36647_13_gram8_checked : box36647_13_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram8_run (by decide +kernel)

private def box36647_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram7_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496765476927492904186a492549154a062605240515021a4654265216561949564))).map Grid.toRows)
private def box36647_13_gram9_run0 : Option (Grid 11) := box36647_13_gram9_run0Rows.map Grid.ofRows
private theorem box36647_13_gram9_run0_eq : (box36647_13_gram7_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496765476927492904186a492549154a062605240515021a4654265216561949564)) = box36647_13_gram9_run0 := by decide +kernel

private def box36647_13_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram9_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496765476927492904186a492549154a062))).map Grid.toRows)
private def box36647_13_gram9_run8 : Option (Grid 11) := box36647_13_gram9_run8Rows.map Grid.ofRows
private theorem box36647_13_gram9_run8_eq : (box36647_13_gram9_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496765476927492904186a492549154a062)) = box36647_13_gram9_run8 := by decide +kernel

private def box36647_13_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram9_run8.bind (run row36647Orientation.signs 7 0x7496765476927496765472547496))).map Grid.toRows)
private def box36647_13_gram9_run16 : Option (Grid 11) := box36647_13_gram9_run16Rows.map Grid.ofRows
private theorem box36647_13_gram9_run16_eq : (box36647_13_gram9_run8.bind (run row36647Orientation.signs 7 0x7496765476927496765472547496)) = box36647_13_gram9_run16 := by decide +kernel

private theorem box36647_13_gram9_run : box36647_13_gram7_right.bind (run row36647Orientation.signs 23 0x7496765476927496765472547496765476927492904186a492549154a062605240515021a4654265216561949564) = box36647_13_gram9_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x7496765476927496765472547496765476927492904186a492549154a062605240515021a4654265216561949564 box36647_13_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x7496765476927496765472547496765476927492904186a492549154a062 box36647_13_gram9_run8_eq (box36647_13_gram9_run16_eq))

private def box36647_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram9_run16 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram9_left : Option (Grid 11) := box36647_13_gram9_leftRows.map Grid.ofRows
private theorem box36647_13_gram9_left_eq : splitChild? row36647Orientation.signs box36647_13_gram9_run16 0 0 4 6 (-163102426405526) false = box36647_13_gram9_left := by decide +kernel

private def box36647_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram9_run16 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram9_right : Option (Grid 11) := box36647_13_gram9_rightRows.map Grid.ofRows
private theorem box36647_13_gram9_right_eq : splitChild? row36647Orientation.signs box36647_13_gram9_run16 0 0 4 6 (-163102426405526) true = box36647_13_gram9_right := by decide +kernel

private def box36647_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram9_left.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a4654265216586a486946194a9649864956476547254))).map Grid.toRows)
private def box36647_13_gram10_run0 : Option (Grid 11) := box36647_13_gram10_run0Rows.map Grid.ofRows
private theorem box36647_13_gram10_run0_eq : (box36647_13_gram9_left.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a4654265216586a486946194a9649864956476547254)) = box36647_13_gram10_run0 := by decide +kernel

private def box36647_13_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram10_run0.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a46542652165))).map Grid.toRows)
private def box36647_13_gram10_run8 : Option (Grid 11) := box36647_13_gram10_run8Rows.map Grid.ofRows
private theorem box36647_13_gram10_run8_eq : (box36647_13_gram10_run0.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a46542652165)) = box36647_13_gram10_run8 := by decide +kernel

private def box36647_13_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram10_run8.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051))).map Grid.toRows)
private def box36647_13_gram10_run16 : Option (Grid 11) := box36647_13_gram10_run16Rows.map Grid.ofRows
private theorem box36647_13_gram10_run16_eq : (box36647_13_gram10_run8.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051)) = box36647_13_gram10_run16 := by decide +kernel

private def box36647_13_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram10_run16.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a9649864))).map Grid.toRows)
private def box36647_13_gram10_run24 : Option (Grid 11) := box36647_13_gram10_run24Rows.map Grid.ofRows
private theorem box36647_13_gram10_run24_eq : (box36647_13_gram10_run16.bind (run row36647Orientation.signs 8 0x5097708380738092907298428742904182a974967694a9849574a9649864)) = box36647_13_gram10_run24 := by decide +kernel

private def box36647_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram10_run24.bind (run row36647Orientation.signs 7 0x5097708380738092907298428742))).map Grid.toRows)
private def box36647_13_gram10_run32 : Option (Grid 11) := box36647_13_gram10_run32Rows.map Grid.ofRows
private theorem box36647_13_gram10_run32_eq : (box36647_13_gram10_run24.bind (run row36647Orientation.signs 7 0x5097708380738092907298428742)) = box36647_13_gram10_run32 := by decide +kernel

private theorem box36647_13_gram10_run : box36647_13_gram9_left.bind (run row36647Orientation.signs 39 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a4654265216586a486946194a9649864956476547254) = box36647_13_gram10_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a4654265216586a486946194a9649864956476547254 box36647_13_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a46542652165 box36647_13_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051 box36647_13_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x5097708380738092907298428742904182a974967694a9849574a9649864 box36647_13_gram10_run24_eq (box36647_13_gram10_run32_eq))))

def box36647_13_gram10 : Tree 11 := .close 39 0x5097708380738092907298428742904182a974967694a9849574a964986492647654725491547083827387424051502182a980a982a67496a4654265216586a486946194a9649864956476547254
private theorem box36647_13_gram10_checked : box36647_13_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram10_run (by decide +kernel)

private def box36647_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram9_right.bind (run row36647Orientation.signs 8 0x605260515097957470838073809298428742904182a9749682a542656194a9649864956485649264916476546154))).map Grid.toRows)
private def box36647_13_gram11_run0 : Option (Grid 11) := box36647_13_gram11_run0Rows.map Grid.ofRows
private theorem box36647_13_gram11_run0_eq : (box36647_13_gram9_right.bind (run row36647Orientation.signs 8 0x605260515097957470838073809298428742904182a9749682a542656194a9649864956485649264916476546154)) = box36647_13_gram11_run0 := by decide +kernel

private def box36647_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram11_run0.bind (run row36647Orientation.signs 8 0x605260515097957470838073809298428742904182a9749682a542656194))).map Grid.toRows)
private def box36647_13_gram11_run8 : Option (Grid 11) := box36647_13_gram11_run8Rows.map Grid.ofRows
private theorem box36647_13_gram11_run8_eq : (box36647_13_gram11_run0.bind (run row36647Orientation.signs 8 0x605260515097957470838073809298428742904182a9749682a542656194)) = box36647_13_gram11_run8 := by decide +kernel

private def box36647_13_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram11_run8.bind (run row36647Orientation.signs 7 0x6052605150979574708380738092))).map Grid.toRows)
private def box36647_13_gram11_run16 : Option (Grid 11) := box36647_13_gram11_run16Rows.map Grid.ofRows
private theorem box36647_13_gram11_run16_eq : (box36647_13_gram11_run8.bind (run row36647Orientation.signs 7 0x6052605150979574708380738092)) = box36647_13_gram11_run16 := by decide +kernel

private theorem box36647_13_gram11_run : box36647_13_gram9_right.bind (run row36647Orientation.signs 23 0x605260515097957470838073809298428742904182a9749682a542656194a9649864956485649264916476546154) = box36647_13_gram11_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x605260515097957470838073809298428742904182a9749682a542656194a9649864956485649264916476546154 box36647_13_gram11_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x605260515097957470838073809298428742904182a9749682a542656194 box36647_13_gram11_run8_eq (box36647_13_gram11_run16_eq))

def box36647_13_gram11 : Tree 11 := .close 23 0x605260515097957470838073809298428742904182a9749682a542656194a9649864956485649264916476546154
private theorem box36647_13_gram11_checked : box36647_13_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram11_run (by decide +kernel)

def box36647_13_gram9 : Tree 11 := .split 23 0x7496765476927496765472547496765476927492904186a492549154a062605240515021a4654265216561949564 4 6 (-163102426405526) box36647_13_gram10 box36647_13_gram11
private theorem box36647_13_gram9_checked : box36647_13_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram9_run box36647_13_gram9_left_eq box36647_13_gram9_right_eq box36647_13_gram10_checked box36647_13_gram11_checked

def box36647_13_gram7 : Tree 11 := .split 7 0xa465915465a2a26565a2a4524251 4 6 (-175480232555113) box36647_13_gram8 box36647_13_gram9
private theorem box36647_13_gram7_checked : box36647_13_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram7_run box36647_13_gram7_left_eq box36647_13_gram7_right_eq box36647_13_gram8_checked box36647_13_gram9_checked

private def box36647_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251))).map Grid.toRows)
private def box36647_13_gram12_run0 : Option (Grid 11) := box36647_13_gram12_run0Rows.map Grid.ofRows
private theorem box36647_13_gram12_run0_eq : (box36647_13_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251)) = box36647_13_gram12_run0 := by decide +kernel

private theorem box36647_13_gram12_run : box36647_13_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251) = box36647_13_gram12_run0 :=
  box36647_13_gram12_run0_eq

private def box36647_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram12_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram12_left : Option (Grid 11) := box36647_13_gram12_leftRows.map Grid.ofRows
private theorem box36647_13_gram12_left_eq : splitChild? row36647Orientation.signs box36647_13_gram12_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram12_left := by decide +kernel

private def box36647_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram12_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram12_right : Option (Grid 11) := box36647_13_gram12_rightRows.map Grid.ofRows
private theorem box36647_13_gram12_right_eq : splitChild? row36647Orientation.signs box36647_13_gram12_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram12_right := by decide +kernel

private def box36647_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram12_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_13_gram13_run0 : Option (Grid 11) := box36647_13_gram13_run0Rows.map Grid.ofRows
private theorem box36647_13_gram13_run0_eq : (box36647_13_gram12_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_13_gram13_run0 := by decide +kernel

private theorem box36647_13_gram13_run : box36647_13_gram12_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_13_gram13_run0 :=
  box36647_13_gram13_run0_eq

private def box36647_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram13_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram13_left : Option (Grid 11) := box36647_13_gram13_leftRows.map Grid.ofRows
private theorem box36647_13_gram13_left_eq : splitChild? row36647Orientation.signs box36647_13_gram13_run0 0 0 4 5 (39324364909651) false = box36647_13_gram13_left := by decide +kernel

private def box36647_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram13_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram13_right : Option (Grid 11) := box36647_13_gram13_rightRows.map Grid.ofRows
private theorem box36647_13_gram13_right_eq : splitChild? row36647Orientation.signs box36647_13_gram13_run0 0 0 4 5 (39324364909651) true = box36647_13_gram13_right := by decide +kernel

private def box36647_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram13_left.bind (run row36647Orientation.signs 8 0x725474927254749292547495a46542659564))).map Grid.toRows)
private def box36647_13_gram14_run0 : Option (Grid 11) := box36647_13_gram14_run0Rows.map Grid.ofRows
private theorem box36647_13_gram14_run0_eq : (box36647_13_gram13_left.bind (run row36647Orientation.signs 8 0x725474927254749292547495a46542659564)) = box36647_13_gram14_run0 := by decide +kernel

private def box36647_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram14_run0.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_13_gram14_run8 : Option (Grid 11) := box36647_13_gram14_run8Rows.map Grid.ofRows
private theorem box36647_13_gram14_run8_eq : (box36647_13_gram14_run0.bind (run row36647Orientation.signs 1 0x7254)) = box36647_13_gram14_run8 := by decide +kernel

private theorem box36647_13_gram14_run : box36647_13_gram13_left.bind (run row36647Orientation.signs 9 0x725474927254749292547495a46542659564) = box36647_13_gram14_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x725474927254749292547495a46542659564 box36647_13_gram14_run0_eq (box36647_13_gram14_run8_eq)

private def box36647_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram14_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram14_left : Option (Grid 11) := box36647_13_gram14_leftRows.map Grid.ofRows
private theorem box36647_13_gram14_left_eq : splitChild? row36647Orientation.signs box36647_13_gram14_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram14_left := by decide +kernel

private def box36647_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram14_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram14_right : Option (Grid 11) := box36647_13_gram14_rightRows.map Grid.ofRows
private theorem box36647_13_gram14_right_eq : splitChild? row36647Orientation.signs box36647_13_gram14_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram14_right := by decide +kernel

private def box36647_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram14_left.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a4654265216586a486947694765461544372))).map Grid.toRows)
private def box36647_13_gram15_run0 : Option (Grid 11) := box36647_13_gram15_run0Rows.map Grid.ofRows
private theorem box36647_13_gram15_run0_eq : (box36647_13_gram14_left.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a4654265216586a486947694765461544372)) = box36647_13_gram15_run0 := by decide +kernel

private def box36647_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram15_run0.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a465))).map Grid.toRows)
private def box36647_13_gram15_run8 : Option (Grid 11) := box36647_13_gram15_run8Rows.map Grid.ofRows
private theorem box36647_13_gram15_run8_eq : (box36647_13_gram15_run0.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a465)) = box36647_13_gram15_run8 := by decide +kernel

private def box36647_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram15_run8.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964))).map Grid.toRows)
private def box36647_13_gram15_run16 : Option (Grid 11) := box36647_13_gram15_run16Rows.map Grid.ofRows
private theorem box36647_13_gram15_run16_eq : (box36647_13_gram15_run8.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964)) = box36647_13_gram15_run16 := by decide +kernel

private def box36647_13_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram15_run16.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372))).map Grid.toRows)
private def box36647_13_gram15_run24 : Option (Grid 11) := box36647_13_gram15_run24Rows.map Grid.ofRows
private theorem box36647_13_gram15_run24_eq : (box36647_13_gram15_run16.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372)) = box36647_13_gram15_run24 := by decide +kernel

private theorem box36647_13_gram15_run : box36647_13_gram14_left.bind (run row36647Orientation.signs 32 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a4654265216586a486947694765461544372) = box36647_13_gram15_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a4654265216586a486947694765461544372 box36647_13_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a465 box36647_13_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964 box36647_13_gram15_run16_eq (box36647_13_gram15_run24_eq)))

def box36647_13_gram15 : Tree 11 := .close 32 0x32103274317472547154749243824372312082a943a892a682a6a984a384a964986486547254749243a885a69276a4654265216586a486947694765461544372
private theorem box36647_13_gram15_checked : box36647_13_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram15_run (by decide +kernel)

private def box36647_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram14_right.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492437243a8a4654265216586a495646154))).map Grid.toRows)
private def box36647_13_gram16_run0 : Option (Grid 11) := box36647_13_gram16_run0Rows.map Grid.ofRows
private theorem box36647_13_gram16_run0_eq : (box36647_13_gram14_right.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492437243a8a4654265216586a495646154)) = box36647_13_gram16_run0 := by decide +kernel

private def box36647_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram16_run0.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492))).map Grid.toRows)
private def box36647_13_gram16_run8 : Option (Grid 11) := box36647_13_gram16_run8Rows.map Grid.ofRows
private theorem box36647_13_gram16_run8_eq : (box36647_13_gram16_run0.bind (run row36647Orientation.signs 8 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492)) = box36647_13_gram16_run8 := by decide +kernel

private def box36647_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram16_run8.bind (run row36647Orientation.signs 8 0x321032743174725471547492438243723120))).map Grid.toRows)
private def box36647_13_gram16_run16 : Option (Grid 11) := box36647_13_gram16_run16Rows.map Grid.ofRows
private theorem box36647_13_gram16_run16_eq : (box36647_13_gram16_run8.bind (run row36647Orientation.signs 8 0x321032743174725471547492438243723120)) = box36647_13_gram16_run16 := by decide +kernel

private def box36647_13_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram16_run16.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_13_gram16_run24 : Option (Grid 11) := box36647_13_gram16_run24Rows.map Grid.ofRows
private theorem box36647_13_gram16_run24_eq : (box36647_13_gram16_run16.bind (run row36647Orientation.signs 1 0x3210)) = box36647_13_gram16_run24 := by decide +kernel

private theorem box36647_13_gram16_run : box36647_13_gram14_right.bind (run row36647Orientation.signs 25 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492437243a8a4654265216586a495646154) = box36647_13_gram16_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492437243a8a4654265216586a495646154 box36647_13_gram16_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492 box36647_13_gram16_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x321032743174725471547492438243723120 box36647_13_gram16_run16_eq (box36647_13_gram16_run24_eq)))

def box36647_13_gram16 : Tree 11 := .close 25 0x32103274317472547154749243824372312082a943a8a384a9649864925472547492437243a8a4654265216586a495646154
private theorem box36647_13_gram16_checked : box36647_13_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram16_run (by decide +kernel)

def box36647_13_gram14 : Tree 11 := .split 9 0x725474927254749292547495a46542659564 4 6 (-187858038704700) box36647_13_gram15 box36647_13_gram16
private theorem box36647_13_gram14_checked : box36647_13_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram14_run box36647_13_gram14_left_eq box36647_13_gram14_right_eq box36647_13_gram15_checked box36647_13_gram16_checked

private theorem box36647_13_gram17_run : box36647_13_gram13_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram13_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram13_right

private def box36647_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram13_right 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram17_left : Option (Grid 11) := box36647_13_gram17_leftRows.map Grid.ofRows
private theorem box36647_13_gram17_left_eq : splitChild? row36647Orientation.signs box36647_13_gram13_right 0 0 4 6 (-187858038704700) false = box36647_13_gram17_left := by decide +kernel

private def box36647_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram13_right 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram17_right : Option (Grid 11) := box36647_13_gram17_rightRows.map Grid.ofRows
private theorem box36647_13_gram17_right_eq : splitChild? row36647Orientation.signs box36647_13_gram13_right 0 0 4 6 (-187858038704700) true = box36647_13_gram17_right := by decide +kernel

private def box36647_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram17_left.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a062605240515021a465926542652165869495646154))).map Grid.toRows)
private def box36647_13_gram18_run0 : Option (Grid 11) := box36647_13_gram18_run0Rows.map Grid.ofRows
private theorem box36647_13_gram18_run0_eq : (box36647_13_gram17_left.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a062605240515021a465926542652165869495646154)) = box36647_13_gram18_run0 := by decide +kernel

private def box36647_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram18_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a06260524051))).map Grid.toRows)
private def box36647_13_gram18_run8 : Option (Grid 11) := box36647_13_gram18_run8Rows.map Grid.ofRows
private theorem box36647_13_gram18_run8_eq : (box36647_13_gram18_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a06260524051)) = box36647_13_gram18_run8 := by decide +kernel

private def box36647_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram18_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a964))).map Grid.toRows)
private def box36647_13_gram18_run16 : Option (Grid 11) := box36647_13_gram18_run16Rows.map Grid.ofRows
private theorem box36647_13_gram18_run16_eq : (box36647_13_gram18_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a982a686a4a964)) = box36647_13_gram18_run16 := by decide +kernel

private def box36647_13_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram18_run16.bind (run row36647Orientation.signs 5 0x72107154708374928092))).map Grid.toRows)
private def box36647_13_gram18_run24 : Option (Grid 11) := box36647_13_gram18_run24Rows.map Grid.ofRows
private theorem box36647_13_gram18_run24_eq : (box36647_13_gram18_run16.bind (run row36647Orientation.signs 5 0x72107154708374928092)) = box36647_13_gram18_run24 := by decide +kernel

private theorem box36647_13_gram18_run : box36647_13_gram17_left.bind (run row36647Orientation.signs 29 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a062605240515021a465926542652165869495646154) = box36647_13_gram18_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a062605240515021a465926542652165869495646154 box36647_13_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a06260524051 box36647_13_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x721071547083749280929842874290a1904182a982a686a4a964 box36647_13_gram18_run16_eq (box36647_13_gram18_run24_eq)))

def box36647_13_gram18 : Tree 11 := .close 29 0x721071547083749280929842874290a1904182a982a686a4a96498649254725491547492a062605240515021a465926542652165869495646154
private theorem box36647_13_gram18_checked : box36647_13_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram18_run (by decide +kernel)

private def box36647_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram17_right.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a062605240515021a46592654265216595646154))).map Grid.toRows)
private def box36647_13_gram19_run0 : Option (Grid 11) := box36647_13_gram19_run0Rows.map Grid.ofRows
private theorem box36647_13_gram19_run0_eq : (box36647_13_gram17_right.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a062605240515021a46592654265216595646154)) = box36647_13_gram19_run0 := by decide +kernel

private def box36647_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram19_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a0626052))).map Grid.toRows)
private def box36647_13_gram19_run8 : Option (Grid 11) := box36647_13_gram19_run8Rows.map Grid.ofRows
private theorem box36647_13_gram19_run8_eq : (box36647_13_gram19_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a0626052)) = box36647_13_gram19_run8 := by decide +kernel

private def box36647_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram19_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a19041))).map Grid.toRows)
private def box36647_13_gram19_run16 : Option (Grid 11) := box36647_13_gram19_run16Rows.map Grid.ofRows
private theorem box36647_13_gram19_run16_eq : (box36647_13_gram19_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a19041)) = box36647_13_gram19_run16 := by decide +kernel

private def box36647_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram19_run16.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_13_gram19_run24 : Option (Grid 11) := box36647_13_gram19_run24Rows.map Grid.ofRows
private theorem box36647_13_gram19_run24_eq : (box36647_13_gram19_run16.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_13_gram19_run24 := by decide +kernel

private theorem box36647_13_gram19_run : box36647_13_gram17_right.bind (run row36647Orientation.signs 26 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a062605240515021a46592654265216595646154) = box36647_13_gram19_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a062605240515021a46592654265216595646154 box36647_13_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a0626052 box36647_13_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7210725471547083749280929842874290a19041 box36647_13_gram19_run16_eq (box36647_13_gram19_run24_eq)))

def box36647_13_gram19 : Tree 11 := .close 26 0x7210725471547083749280929842874290a1904182a9a9649864925491547492a062605240515021a46592654265216595646154
private theorem box36647_13_gram19_checked : box36647_13_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram19_run (by decide +kernel)

def box36647_13_gram17 : Tree 11 := .split 0 0x0 4 6 (-187858038704700) box36647_13_gram18 box36647_13_gram19
private theorem box36647_13_gram17_checked : box36647_13_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram17_run box36647_13_gram17_left_eq box36647_13_gram17_right_eq box36647_13_gram18_checked box36647_13_gram19_checked

def box36647_13_gram13 : Tree 11 := .split 1 0x8694 4 5 (39324364909651) box36647_13_gram14 box36647_13_gram17
private theorem box36647_13_gram13_checked : box36647_13_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram13_run box36647_13_gram13_left_eq box36647_13_gram13_right_eq box36647_13_gram14_checked box36647_13_gram17_checked

private def box36647_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram12_right.bind (run row36647Orientation.signs 8 0x74967654749676547496986476547692749282a6749586a49254a4654265956491646154))).map Grid.toRows)
private def box36647_13_gram20_run0 : Option (Grid 11) := box36647_13_gram20_run0Rows.map Grid.ofRows
private theorem box36647_13_gram20_run0_eq : (box36647_13_gram12_right.bind (run row36647Orientation.signs 8 0x74967654749676547496986476547692749282a6749586a49254a4654265956491646154)) = box36647_13_gram20_run0 := by decide +kernel

private def box36647_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram20_run0.bind (run row36647Orientation.signs 8 0x74967654749676547496986476547692749282a6))).map Grid.toRows)
private def box36647_13_gram20_run8 : Option (Grid 11) := box36647_13_gram20_run8Rows.map Grid.ofRows
private theorem box36647_13_gram20_run8_eq : (box36647_13_gram20_run0.bind (run row36647Orientation.signs 8 0x74967654749676547496986476547692749282a6)) = box36647_13_gram20_run8 := by decide +kernel

private def box36647_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram20_run8.bind (run row36647Orientation.signs 2 0x74967654))).map Grid.toRows)
private def box36647_13_gram20_run16 : Option (Grid 11) := box36647_13_gram20_run16Rows.map Grid.ofRows
private theorem box36647_13_gram20_run16_eq : (box36647_13_gram20_run8.bind (run row36647Orientation.signs 2 0x74967654)) = box36647_13_gram20_run16 := by decide +kernel

private theorem box36647_13_gram20_run : box36647_13_gram12_right.bind (run row36647Orientation.signs 18 0x74967654749676547496986476547692749282a6749586a49254a4654265956491646154) = box36647_13_gram20_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x74967654749676547496986476547692749282a6749586a49254a4654265956491646154 box36647_13_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x74967654749676547496986476547692749282a6 box36647_13_gram20_run8_eq (box36647_13_gram20_run16_eq))

private def box36647_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram20_run16 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram20_left : Option (Grid 11) := box36647_13_gram20_leftRows.map Grid.ofRows
private theorem box36647_13_gram20_left_eq : splitChild? row36647Orientation.signs box36647_13_gram20_run16 0 0 4 5 (39324364909651) false = box36647_13_gram20_left := by decide +kernel

private def box36647_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram20_run16 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram20_right : Option (Grid 11) := box36647_13_gram20_rightRows.map Grid.ofRows
private theorem box36647_13_gram20_right_eq : splitChild? row36647Orientation.signs box36647_13_gram20_run16 0 0 4 5 (39324364909651) true = box36647_13_gram20_right := by decide +kernel

private def box36647_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram20_left.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_13_gram21_run0 : Option (Grid 11) := box36647_13_gram21_run0Rows.map Grid.ofRows
private theorem box36647_13_gram21_run0_eq : (box36647_13_gram20_left.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251)) = box36647_13_gram21_run0 := by decide +kernel

private def box36647_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run0.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a465))).map Grid.toRows)
private def box36647_13_gram21_run8 : Option (Grid 11) := box36647_13_gram21_run8Rows.map Grid.ofRows
private theorem box36647_13_gram21_run8_eq : (box36647_13_gram21_run0.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a465)) = box36647_13_gram21_run8 := by decide +kernel

private def box36647_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run8.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a96492547254))).map Grid.toRows)
private def box36647_13_gram21_run16 : Option (Grid 11) := box36647_13_gram21_run16Rows.map Grid.ofRows
private theorem box36647_13_gram21_run16_eq : (box36647_13_gram21_run8.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a96492547254)) = box36647_13_gram21_run16 := by decide +kernel

private def box36647_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run16.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654))).map Grid.toRows)
private def box36647_13_gram21_run24 : Option (Grid 11) := box36647_13_gram21_run24Rows.map Grid.ofRows
private theorem box36647_13_gram21_run24_eq : (box36647_13_gram21_run16.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654)) = box36647_13_gram21_run24 := by decide +kernel

private def box36647_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run24.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a7657654725471547083827380737492))).map Grid.toRows)
private def box36647_13_gram21_run32 : Option (Grid 11) := box36647_13_gram21_run32Rows.map Grid.ofRows
private theorem box36647_13_gram21_run32_eq : (box36647_13_gram21_run24.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a7657654725471547083827380737492)) = box36647_13_gram21_run32 := by decide +kernel

private def box36647_13_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run32.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098))).map Grid.toRows)
private def box36647_13_gram21_run40 : Option (Grid 11) := box36647_13_gram21_run40Rows.map Grid.ofRows
private theorem box36647_13_gram21_run40_eq : (box36647_13_gram21_run32.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098)) = box36647_13_gram21_run40 := by decide +kernel

private def box36647_13_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run40.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072))).map Grid.toRows)
private def box36647_13_gram21_run48 : Option (Grid 11) := box36647_13_gram21_run48Rows.map Grid.ofRows
private theorem box36647_13_gram21_run48_eq : (box36647_13_gram21_run40.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072)) = box36647_13_gram21_run48 := by decide +kernel

private def box36647_13_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run48.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9))).map Grid.toRows)
private def box36647_13_gram21_run56 : Option (Grid 11) := box36647_13_gram21_run56Rows.map Grid.ofRows
private theorem box36647_13_gram21_run56_eq : (box36647_13_gram21_run48.bind (run row36647Orientation.signs 8 0x90a880739072a0626052874290a170a160a150a180a9)) = box36647_13_gram21_run56 := by decide +kernel

private def box36647_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram21_run56.bind (run row36647Orientation.signs 3 0x90a880739072))).map Grid.toRows)
private def box36647_13_gram21_run64 : Option (Grid 11) := box36647_13_gram21_run64Rows.map Grid.ofRows
private theorem box36647_13_gram21_run64_eq : (box36647_13_gram21_run56.bind (run row36647Orientation.signs 3 0x90a880739072)) = box36647_13_gram21_run64 := by decide +kernel

private theorem box36647_13_gram21_run : box36647_13_gram20_left.bind (run row36647Orientation.signs 67 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251) = box36647_13_gram21_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251 box36647_13_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a465 box36647_13_gram21_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a96492547254 box36647_13_gram21_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654 box36647_13_gram21_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a7657654725471547083827380737492 box36647_13_gram21_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098 box36647_13_gram21_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072 box36647_13_gram21_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x90a880739072a0626052874290a170a160a150a180a9 box36647_13_gram21_run56_eq (box36647_13_gram21_run64_eq))))))))

def box36647_13_gram21 : Tree 11 := .close 67 0x90a880739072a0626052874290a170a160a150a180a9a0987254715470838273807374929072a06260529842874270a150a182a9a098a76576547254715470838273807374929842874270a182a980a9a76598647654725471547492904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251
private theorem box36647_13_gram21_checked : box36647_13_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram21_run (by decide +kernel)

private def box36647_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram20_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_13_gram22_run0 : Option (Grid 11) := box36647_13_gram22_run0Rows.map Grid.ofRows
private theorem box36647_13_gram22_run0_eq : (box36647_13_gram20_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251)) = box36647_13_gram22_run0 := by decide +kernel

private def box36647_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram22_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a465))).map Grid.toRows)
private def box36647_13_gram22_run8 : Option (Grid 11) := box36647_13_gram22_run8Rows.map Grid.ofRows
private theorem box36647_13_gram22_run8_eq : (box36647_13_gram22_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a465)) = box36647_13_gram22_run8 := by decide +kernel

private def box36647_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram22_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a9649254))).map Grid.toRows)
private def box36647_13_gram22_run16 : Option (Grid 11) := box36647_13_gram22_run16Rows.map Grid.ofRows
private theorem box36647_13_gram22_run16_eq : (box36647_13_gram22_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a9649254)) = box36647_13_gram22_run16 := by decide +kernel

private def box36647_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram22_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a765765472547154))).map Grid.toRows)
private def box36647_13_gram22_run24 : Option (Grid 11) := box36647_13_gram22_run24Rows.map Grid.ofRows
private theorem box36647_13_gram22_run24_eq : (box36647_13_gram22_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742704290a170a182a980a9a765765472547154)) = box36647_13_gram22_run24 := by decide +kernel

private def box36647_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram22_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073984287427042))).map Grid.toRows)
private def box36647_13_gram22_run32 : Option (Grid 11) := box36647_13_gram22_run32Rows.map Grid.ofRows
private theorem box36647_13_gram22_run32_eq : (box36647_13_gram22_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073984287427042)) = box36647_13_gram22_run32 := by decide +kernel

private theorem box36647_13_gram22_run : box36647_13_gram20_right.bind (run row36647Orientation.signs 40 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251) = box36647_13_gram22_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251 box36647_13_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a465 box36647_13_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a9649254 box36647_13_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a990a840a8a098807398428742704290a170a182a980a9a765765472547154 box36647_13_gram22_run24_eq (box36647_13_gram22_run32_eq))))

def box36647_13_gram22 : Tree 11 := .close 40 0x40a990a840a8a098807398428742704290a170a182a980a9a7657654725471547492a062984260a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251
private theorem box36647_13_gram22_checked : box36647_13_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram22_run (by decide +kernel)

def box36647_13_gram20 : Tree 11 := .split 18 0x74967654749676547496986476547692749282a6749586a49254a4654265956491646154 4 5 (39324364909651) box36647_13_gram21 box36647_13_gram22
private theorem box36647_13_gram20_checked : box36647_13_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram20_run box36647_13_gram20_left_eq box36647_13_gram20_right_eq box36647_13_gram21_checked box36647_13_gram22_checked

def box36647_13_gram12 : Tree 11 := .split 8 0x915465a2a452a2654265956465a24251 4 6 (-175480232555113) box36647_13_gram13 box36647_13_gram20
private theorem box36647_13_gram12_checked : box36647_13_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram12_run box36647_13_gram12_left_eq box36647_13_gram12_right_eq box36647_13_gram13_checked box36647_13_gram20_checked

def box36647_13_gram6 : Tree 11 := .split 14 0xa2654265216565a2a26565a221a6a2656194915465a261a5a2659564 4 5 (26946558760064) box36647_13_gram7 box36647_13_gram12
theorem box36647_13_gram6_checked : box36647_13_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram6_run box36647_13_gram6_left_eq box36647_13_gram6_right_eq box36647_13_gram7_checked box36647_13_gram12_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
