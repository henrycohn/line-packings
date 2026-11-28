module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram4_run : box36647_2_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram3_left

private def box36647_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_left 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram4_left : Option (Grid 11) := box36647_2_gram4_leftRows.map Grid.ofRows
private theorem box36647_2_gram4_left_eq : splitChild? row36647Orientation.signs box36647_2_gram3_left 0 0 4 6 (-143861397634744) false = box36647_2_gram4_left := by decide +kernel

private def box36647_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_left 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram4_right : Option (Grid 11) := box36647_2_gram4_rightRows.map Grid.ofRows
private theorem box36647_2_gram4_right_eq : splitChild? row36647Orientation.signs box36647_2_gram3_left 0 0 4 6 (-143861397634744) true = box36647_2_gram4_right := by decide +kernel

private def box36647_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_2_gram5_run0 : Option (Grid 11) := box36647_2_gram5_run0Rows.map Grid.ofRows
private theorem box36647_2_gram5_run0_eq : (box36647_2_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_2_gram5_run0 := by decide +kernel

private theorem box36647_2_gram5_run : box36647_2_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_2_gram5_run0 :=
  box36647_2_gram5_run0_eq

private def box36647_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram5_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram5_left : Option (Grid 11) := box36647_2_gram5_leftRows.map Grid.ofRows
private theorem box36647_2_gram5_left_eq : splitChild? row36647Orientation.signs box36647_2_gram5_run0 0 0 5 6 (40569534647557) false = box36647_2_gram5_left := by decide +kernel

private def box36647_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram5_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram5_right : Option (Grid 11) := box36647_2_gram5_rightRows.map Grid.ofRows
private theorem box36647_2_gram5_right_eq : splitChild? row36647Orientation.signs box36647_2_gram5_run0 0 0 5 6 (40569534647557) true = box36647_2_gram5_right := by decide +kernel

private def box36647_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram5_left.bind (run row36647Orientation.signs 8 0x321065a231203210a265216565a2a45242a6a2656194915465a2a452312061a5a26542659564))).map Grid.toRows)
private def box36647_2_gram6_run0 : Option (Grid 11) := box36647_2_gram6_run0Rows.map Grid.ofRows
private theorem box36647_2_gram6_run0_eq : (box36647_2_gram5_left.bind (run row36647Orientation.signs 8 0x321065a231203210a265216565a2a45242a6a2656194915465a2a452312061a5a26542659564)) = box36647_2_gram6_run0 := by decide +kernel

private def box36647_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram6_run0.bind (run row36647Orientation.signs 8 0x321065a231203210a265216565a2a45242a6a2656194))).map Grid.toRows)
private def box36647_2_gram6_run8 : Option (Grid 11) := box36647_2_gram6_run8Rows.map Grid.ofRows
private theorem box36647_2_gram6_run8_eq : (box36647_2_gram6_run0.bind (run row36647Orientation.signs 8 0x321065a231203210a265216565a2a45242a6a2656194)) = box36647_2_gram6_run8 := by decide +kernel

private def box36647_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram6_run8.bind (run row36647Orientation.signs 3 0x321065a23120))).map Grid.toRows)
private def box36647_2_gram6_run16 : Option (Grid 11) := box36647_2_gram6_run16Rows.map Grid.ofRows
private theorem box36647_2_gram6_run16_eq : (box36647_2_gram6_run8.bind (run row36647Orientation.signs 3 0x321065a23120)) = box36647_2_gram6_run16 := by decide +kernel

private theorem box36647_2_gram6_run : box36647_2_gram5_left.bind (run row36647Orientation.signs 19 0x321065a231203210a265216565a2a45242a6a2656194915465a2a452312061a5a26542659564) = box36647_2_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x321065a231203210a265216565a2a45242a6a2656194915465a2a452312061a5a26542659564 box36647_2_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x321065a231203210a265216565a2a45242a6a2656194 box36647_2_gram6_run8_eq (box36647_2_gram6_run16_eq))

private def box36647_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram6_run16 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram6_left : Option (Grid 11) := box36647_2_gram6_leftRows.map Grid.ofRows
private theorem box36647_2_gram6_left_eq : splitChild? row36647Orientation.signs box36647_2_gram6_run16 0 0 4 5 (14746568900760) false = box36647_2_gram6_left := by decide +kernel

private def box36647_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram6_run16 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram6_right : Option (Grid 11) := box36647_2_gram6_rightRows.map Grid.ofRows
private theorem box36647_2_gram6_right_eq : splitChild? row36647Orientation.signs box36647_2_gram6_run16 0 0 4 5 (14746568900760) true = box36647_2_gram6_right := by decide +kernel

private def box36647_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram6_left.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243a892767694a3847492437276547254749292a6a984a964a4654265))).map Grid.toRows)
private def box36647_2_gram7_run0 : Option (Grid 11) := box36647_2_gram7_run0Rows.map Grid.ofRows
private theorem box36647_2_gram7_run0_eq : (box36647_2_gram6_left.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243a892767694a3847492437276547254749292a6a984a964a4654265)) = box36647_2_gram7_run0 := by decide +kernel

private def box36647_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram7_run0.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243a892767694a38474924372))).map Grid.toRows)
private def box36647_2_gram7_run8 : Option (Grid 11) := box36647_2_gram7_run8Rows.map Grid.ofRows
private theorem box36647_2_gram7_run8_eq : (box36647_2_gram7_run0.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243a892767694a38474924372)) = box36647_2_gram7_run8 := by decide +kernel

private def box36647_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram7_run8.bind (run row36647Orientation.signs 5 0x321032a53165a3845374))).map Grid.toRows)
private def box36647_2_gram7_run16 : Option (Grid 11) := box36647_2_gram7_run16Rows.map Grid.ofRows
private theorem box36647_2_gram7_run16_eq : (box36647_2_gram7_run8.bind (run row36647Orientation.signs 5 0x321032a53165a3845374)) = box36647_2_gram7_run16 := by decide +kernel

private theorem box36647_2_gram7_run : box36647_2_gram6_left.bind (run row36647Orientation.signs 21 0x321032a53165a38453747492637243a892767694a3847492437276547254749292a6a984a964a4654265) = box36647_2_gram7_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x321032a53165a38453747492637243a892767694a3847492437276547254749292a6a984a964a4654265 box36647_2_gram7_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x321032a53165a38453747492637243a892767694a38474924372 box36647_2_gram7_run8_eq (box36647_2_gram7_run16_eq))

def box36647_2_gram7 : Tree 11 := .close 21 0x321032a53165a38453747492637243a892767694a3847492437276547254749292a6a984a964a4654265
private theorem box36647_2_gram7_checked : box36647_2_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram7_run (by decide +kernel)

private def box36647_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram6_right.bind (run row36647Orientation.signs 4 0x9154a46595644251))).map Grid.toRows)
private def box36647_2_gram8_run0 : Option (Grid 11) := box36647_2_gram8_run0Rows.map Grid.ofRows
private theorem box36647_2_gram8_run0_eq : (box36647_2_gram6_right.bind (run row36647Orientation.signs 4 0x9154a46595644251)) = box36647_2_gram8_run0 := by decide +kernel

private theorem box36647_2_gram8_run : box36647_2_gram6_right.bind (run row36647Orientation.signs 4 0x9154a46595644251) = box36647_2_gram8_run0 :=
  box36647_2_gram8_run0_eq

private def box36647_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram8_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram8_left : Option (Grid 11) := box36647_2_gram8_leftRows.map Grid.ofRows
private theorem box36647_2_gram8_left_eq : splitChild? row36647Orientation.signs box36647_2_gram8_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram8_left := by decide +kernel

private def box36647_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram8_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram8_right : Option (Grid 11) := box36647_2_gram8_rightRows.map Grid.ofRows
private theorem box36647_2_gram8_right_eq : splitChild? row36647Orientation.signs box36647_2_gram8_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram8_right := by decide +kernel

private def box36647_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram8_left.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495a4654265216586a486946194a9649564))).map Grid.toRows)
private def box36647_2_gram9_run0 : Option (Grid 11) := box36647_2_gram9_run0Rows.map Grid.ofRows
private theorem box36647_2_gram9_run0_eq : (box36647_2_gram8_left.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495a4654265216586a486946194a9649564)) = box36647_2_gram9_run0 := by decide +kernel

private def box36647_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram9_run0.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495))).map Grid.toRows)
private def box36647_2_gram9_run8 : Option (Grid 11) := box36647_2_gram9_run8Rows.map Grid.ofRows
private theorem box36647_2_gram9_run8_eq : (box36647_2_gram9_run0.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495)) = box36647_2_gram9_run8 := by decide +kernel

private def box36647_2_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram9_run8.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a9649864))).map Grid.toRows)
private def box36647_2_gram9_run16 : Option (Grid 11) := box36647_2_gram9_run16Rows.map Grid.ofRows
private theorem box36647_2_gram9_run16_eq : (box36647_2_gram9_run8.bind (run row36647Orientation.signs 8 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a9649864)) = box36647_2_gram9_run16 := by decide +kernel

private def box36647_2_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram9_run16.bind (run row36647Orientation.signs 8 0x7231327071203120329882a6927671657694986486547654725470547083827387927492937298428041))).map Grid.toRows)
private def box36647_2_gram9_run24 : Option (Grid 11) := box36647_2_gram9_run24Rows.map Grid.ofRows
private theorem box36647_2_gram9_run24_eq : (box36647_2_gram9_run16.bind (run row36647Orientation.signs 8 0x7231327071203120329882a6927671657694986486547654725470547083827387927492937298428041)) = box36647_2_gram9_run24 := by decide +kernel

private def box36647_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram9_run24.bind (run row36647Orientation.signs 8 0x7231327071203120329882a69276716576949864865476547254))).map Grid.toRows)
private def box36647_2_gram9_run32 : Option (Grid 11) := box36647_2_gram9_run32Rows.map Grid.ofRows
private theorem box36647_2_gram9_run32_eq : (box36647_2_gram9_run24.bind (run row36647Orientation.signs 8 0x7231327071203120329882a69276716576949864865476547254)) = box36647_2_gram9_run32 := by decide +kernel

private def box36647_2_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram9_run32.bind (run row36647Orientation.signs 5 0x72313270712031203298))).map Grid.toRows)
private def box36647_2_gram9_run40 : Option (Grid 11) := box36647_2_gram9_run40Rows.map Grid.ofRows
private theorem box36647_2_gram9_run40_eq : (box36647_2_gram9_run32.bind (run row36647Orientation.signs 5 0x72313270712031203298)) = box36647_2_gram9_run40 := by decide +kernel

private theorem box36647_2_gram9_run : box36647_2_gram8_left.bind (run row36647Orientation.signs 45 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495a4654265216586a486946194a9649564) = box36647_2_gram9_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495a4654265216586a486946194a9649564 box36647_2_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495 box36647_2_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a9649864 box36647_2_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x7231327071203120329882a6927671657694986486547654725470547083827387927492937298428041 box36647_2_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x7231327071203120329882a69276716576949864865476547254 box36647_2_gram9_run32_eq (box36647_2_gram9_run40_eq)))))

def box36647_2_gram9 : Tree 11 := .close 45 0x7231327071203120329882a692767165769498648654765472547054708382738792749293729842804182a985a692a682a681a6a984a96498648654725474924051502185a692a67495a4654265216586a486946194a9649564
private theorem box36647_2_gram9_checked : box36647_2_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram9_run (by decide +kernel)

private def box36647_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram8_right.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265a165216581946194a964986495649164))).map Grid.toRows)
private def box36647_2_gram10_run0 : Option (Grid 11) := box36647_2_gram10_run0Rows.map Grid.ofRows
private theorem box36647_2_gram10_run0_eq : (box36647_2_gram8_right.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265a165216581946194a964986495649164)) = box36647_2_gram10_run0 := by decide +kernel

private def box36647_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram10_run0.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265))).map Grid.toRows)
private def box36647_2_gram10_run8 : Option (Grid 11) := box36647_2_gram10_run8Rows.map Grid.ofRows
private theorem box36647_2_gram10_run8_eq : (box36647_2_gram10_run0.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265)) = box36647_2_gram10_run8 := by decide +kernel

private def box36647_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram10_run8.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a7659864926476547154))).map Grid.toRows)
private def box36647_2_gram10_run16 : Option (Grid 11) := box36647_2_gram10_run16Rows.map Grid.ofRows
private theorem box36647_2_gram10_run16_eq : (box36647_2_gram10_run8.bind (run row36647Orientation.signs 8 0x807380929842874290a170a1904182a9a7659864926476547154)) = box36647_2_gram10_run16 := by decide +kernel

private def box36647_2_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram10_run16.bind (run row36647Orientation.signs 5 0x807380929842874290a1))).map Grid.toRows)
private def box36647_2_gram10_run24 : Option (Grid 11) := box36647_2_gram10_run24Rows.map Grid.ofRows
private theorem box36647_2_gram10_run24_eq : (box36647_2_gram10_run16.bind (run row36647Orientation.signs 5 0x807380929842874290a1)) = box36647_2_gram10_run24 := by decide +kernel

private theorem box36647_2_gram10_run : box36647_2_gram8_right.bind (run row36647Orientation.signs 29 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265a165216581946194a964986495649164) = box36647_2_gram10_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265a165216581946194a964986495649164 box36647_2_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265 box36647_2_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x807380929842874290a170a1904182a9a7659864926476547154 box36647_2_gram10_run16_eq (box36647_2_gram10_run24_eq)))

def box36647_2_gram10 : Tree 11 := .close 29 0x807380929842874290a170a1904182a9a76598649264765471547492a062605286a1a961925150214265a165216581946194a964986495649164
private theorem box36647_2_gram10_checked : box36647_2_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram10_run (by decide +kernel)

def box36647_2_gram8 : Tree 11 := .split 4 0x9154a46595644251 4 6 (-169684363381541) box36647_2_gram9 box36647_2_gram10
private theorem box36647_2_gram8_checked : box36647_2_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram8_run box36647_2_gram8_left_eq box36647_2_gram8_right_eq box36647_2_gram9_checked box36647_2_gram10_checked

def box36647_2_gram6 : Tree 11 := .split 19 0x321065a231203210a265216565a2a45242a6a2656194915465a2a452312061a5a26542659564 4 5 (14746568900760) box36647_2_gram7 box36647_2_gram8
private theorem box36647_2_gram6_checked : box36647_2_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram6_run box36647_2_gram6_left_eq box36647_2_gram6_right_eq box36647_2_gram7_checked box36647_2_gram8_checked

private def box36647_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram5_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_2_gram11_run0 : Option (Grid 11) := box36647_2_gram11_run0Rows.map Grid.ofRows
private theorem box36647_2_gram11_run0_eq : (box36647_2_gram5_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_2_gram11_run0 := by decide +kernel

private theorem box36647_2_gram11_run : box36647_2_gram5_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_2_gram11_run0 :=
  box36647_2_gram11_run0_eq

private def box36647_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram11_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram11_left : Option (Grid 11) := box36647_2_gram11_leftRows.map Grid.ofRows
private theorem box36647_2_gram11_left_eq : splitChild? row36647Orientation.signs box36647_2_gram11_run0 0 0 4 5 (14746568900760) false = box36647_2_gram11_left := by decide +kernel

private def box36647_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram11_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram11_right : Option (Grid 11) := box36647_2_gram11_rightRows.map Grid.ofRows
private theorem box36647_2_gram11_right_eq : splitChild? row36647Orientation.signs box36647_2_gram11_run0 0 0 4 5 (14746568900760) true = box36647_2_gram11_right := by decide +kernel

private def box36647_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_2_gram12_run0 : Option (Grid 11) := box36647_2_gram12_run0Rows.map Grid.ofRows
private theorem box36647_2_gram12_run0_eq : (box36647_2_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_2_gram12_run0 := by decide +kernel

private theorem box36647_2_gram12_run : box36647_2_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_2_gram12_run0 :=
  box36647_2_gram12_run0_eq

private def box36647_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram12_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram12_left : Option (Grid 11) := box36647_2_gram12_leftRows.map Grid.ofRows
private theorem box36647_2_gram12_left_eq : splitChild? row36647Orientation.signs box36647_2_gram12_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram12_left := by decide +kernel

private def box36647_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram12_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram12_right : Option (Grid 11) := box36647_2_gram12_rightRows.map Grid.ofRows
private theorem box36647_2_gram12_right_eq : splitChild? row36647Orientation.signs box36647_2_gram12_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram12_right := by decide +kernel

private def box36647_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram12_left.bind (run row36647Orientation.signs 7 0x85a686a58564a45242a686946194))).map Grid.toRows)
private def box36647_2_gram13_run0 : Option (Grid 11) := box36647_2_gram13_run0Rows.map Grid.ofRows
private theorem box36647_2_gram13_run0_eq : (box36647_2_gram12_left.bind (run row36647Orientation.signs 7 0x85a686a58564a45242a686946194)) = box36647_2_gram13_run0 := by decide +kernel

private theorem box36647_2_gram13_run : box36647_2_gram12_left.bind (run row36647Orientation.signs 7 0x85a686a58564a45242a686946194) = box36647_2_gram13_run0 :=
  box36647_2_gram13_run0_eq

private def box36647_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram13_run0 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram13_left : Option (Grid 11) := box36647_2_gram13_leftRows.map Grid.ofRows
private theorem box36647_2_gram13_left_eq : splitChild? row36647Orientation.signs box36647_2_gram13_run0 0 0 5 6 (66392500394353) false = box36647_2_gram13_left := by decide +kernel

private def box36647_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram13_run0 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram13_right : Option (Grid 11) := box36647_2_gram13_rightRows.map Grid.ofRows
private theorem box36647_2_gram13_right_eq : splitChild? row36647Orientation.signs box36647_2_gram13_run0 0 0 5 6 (66392500394353) true = box36647_2_gram13_right := by decide +kernel

private def box36647_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram13_left.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a98498648654915440515021312085a6a465a26542652165956485648654))).map Grid.toRows)
private def box36647_2_gram14_run0 : Option (Grid 11) := box36647_2_gram14_run0Rows.map Grid.ofRows
private theorem box36647_2_gram14_run0_eq : (box36647_2_gram13_left.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a98498648654915440515021312085a6a465a26542652165956485648654)) = box36647_2_gram14_run0 := by decide +kernel

private def box36647_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram14_run0.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a984986486549154405150213120))).map Grid.toRows)
private def box36647_2_gram14_run8 : Option (Grid 11) := box36647_2_gram14_run8Rows.map Grid.ofRows
private theorem box36647_2_gram14_run8_eq : (box36647_2_gram14_run0.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a984986486549154405150213120)) = box36647_2_gram14_run8 := by decide +kernel

private def box36647_2_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram14_run8.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a986))).map Grid.toRows)
private def box36647_2_gram14_run16 : Option (Grid 11) := box36647_2_gram14_run16Rows.map Grid.ofRows
private theorem box36647_2_gram14_run16_eq : (box36647_2_gram14_run8.bind (run row36647Orientation.signs 8 0x9075957450749083708380738792749280927092938293729041321092a682a6a986)) = box36647_2_gram14_run16 := by decide +kernel

private def box36647_2_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram14_run16.bind (run row36647Orientation.signs 8 0x907595745074908370838073879274928092))).map Grid.toRows)
private def box36647_2_gram14_run24 : Option (Grid 11) := box36647_2_gram14_run24Rows.map Grid.ofRows
private theorem box36647_2_gram14_run24_eq : (box36647_2_gram14_run16.bind (run row36647Orientation.signs 8 0x907595745074908370838073879274928092)) = box36647_2_gram14_run24 := by decide +kernel

private def box36647_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram14_run24.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_2_gram14_run32 : Option (Grid 11) := box36647_2_gram14_run32Rows.map Grid.ofRows
private theorem box36647_2_gram14_run32_eq : (box36647_2_gram14_run24.bind (run row36647Orientation.signs 1 0x9075)) = box36647_2_gram14_run32 := by decide +kernel

private theorem box36647_2_gram14_run : box36647_2_gram13_left.bind (run row36647Orientation.signs 33 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a98498648654915440515021312085a6a465a26542652165956485648654) = box36647_2_gram14_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a98498648654915440515021312085a6a465a26542652165956485648654 box36647_2_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a984986486549154405150213120 box36647_2_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x9075957450749083708380738792749280927092938293729041321092a682a6a986 box36647_2_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x907595745074908370838073879274928092 box36647_2_gram14_run24_eq (box36647_2_gram14_run32_eq))))

def box36647_2_gram14 : Tree 11 := .close 33 0x9075957450749083708380738792749280927092938293729041321092a682a6a9869586a98498648654915440515021312085a6a465a26542652165956485648654
private theorem box36647_2_gram14_checked : box36647_2_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram14_run (by decide +kernel)

private def box36647_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram13_right.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a9849864865440515021312085a681a6a465a2654265216586546152))).map Grid.toRows)
private def box36647_2_gram15_run0 : Option (Grid 11) := box36647_2_gram15_run0Rows.map Grid.ofRows
private theorem box36647_2_gram15_run0_eq : (box36647_2_gram13_right.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a9849864865440515021312085a681a6a465a2654265216586546152)) = box36647_2_gram15_run0 := by decide +kernel

private def box36647_2_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram15_run0.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a98498648654405150213120))).map Grid.toRows)
private def box36647_2_gram15_run8 : Option (Grid 11) := box36647_2_gram15_run8Rows.map Grid.ofRows
private theorem box36647_2_gram15_run8_eq : (box36647_2_gram15_run0.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a98498648654405150213120)) = box36647_2_gram15_run8 := by decide +kernel

private def box36647_2_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram15_run8.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a6))).map Grid.toRows)
private def box36647_2_gram15_run16 : Option (Grid 11) := box36647_2_gram15_run16Rows.map Grid.ofRows
private theorem box36647_2_gram15_run16_eq : (box36647_2_gram15_run8.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054827387927492938293728041321085a6)) = box36647_2_gram15_run16 := by decide +kernel

private def box36647_2_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram15_run16.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054))).map Grid.toRows)
private def box36647_2_gram15_run24 : Option (Grid 11) := box36647_2_gram15_run24Rows.map Grid.ofRows
private theorem box36647_2_gram15_run24_eq : (box36647_2_gram15_run16.bind (run row36647Orientation.signs 8 0x82303298329782a69864865472548054)) = box36647_2_gram15_run24 := by decide +kernel

private theorem box36647_2_gram15_run : box36647_2_gram13_right.bind (run row36647Orientation.signs 32 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a9849864865440515021312085a681a6a465a2654265216586546152) = box36647_2_gram15_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a9849864865440515021312085a681a6a465a2654265216586546152 box36647_2_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a98498648654405150213120 box36647_2_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x82303298329782a69864865472548054827387927492938293728041321085a6 box36647_2_gram15_run16_eq (box36647_2_gram15_run24_eq)))

def box36647_2_gram15 : Tree 11 := .close 32 0x82303298329782a69864865472548054827387927492938293728041321085a692a682a6a9849864865440515021312085a681a6a465a2654265216586546152
private theorem box36647_2_gram15_checked : box36647_2_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram15_run (by decide +kernel)

def box36647_2_gram13 : Tree 11 := .split 7 0x85a686a58564a45242a686946194 5 6 (66392500394353) box36647_2_gram14 box36647_2_gram15
private theorem box36647_2_gram13_checked : box36647_2_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram13_run box36647_2_gram13_left_eq box36647_2_gram13_right_eq box36647_2_gram14_checked box36647_2_gram15_checked

private def box36647_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram12_right.bind (run row36647Orientation.signs 8 0x3210986486a1312021a686a5819461949864956485649164))).map Grid.toRows)
private def box36647_2_gram16_run0 : Option (Grid 11) := box36647_2_gram16_run0Rows.map Grid.ofRows
private theorem box36647_2_gram16_run0_eq : (box36647_2_gram12_right.bind (run row36647Orientation.signs 8 0x3210986486a1312021a686a5819461949864956485649164)) = box36647_2_gram16_run0 := by decide +kernel

private def box36647_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram16_run0.bind (run row36647Orientation.signs 4 0x3210986486a13120))).map Grid.toRows)
private def box36647_2_gram16_run8 : Option (Grid 11) := box36647_2_gram16_run8Rows.map Grid.ofRows
private theorem box36647_2_gram16_run8_eq : (box36647_2_gram16_run0.bind (run row36647Orientation.signs 4 0x3210986486a13120)) = box36647_2_gram16_run8 := by decide +kernel

private theorem box36647_2_gram16_run : box36647_2_gram12_right.bind (run row36647Orientation.signs 12 0x3210986486a1312021a686a5819461949864956485649164) = box36647_2_gram16_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x3210986486a1312021a686a5819461949864956485649164 box36647_2_gram16_run0_eq (box36647_2_gram16_run8_eq)

private def box36647_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram16_run8 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram16_left : Option (Grid 11) := box36647_2_gram16_leftRows.map Grid.ofRows
private theorem box36647_2_gram16_left_eq : splitChild? row36647Orientation.signs box36647_2_gram16_run8 0 0 5 6 (66392500394353) false = box36647_2_gram16_left := by decide +kernel

private def box36647_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram16_run8 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram16_right : Option (Grid 11) := box36647_2_gram16_rightRows.map Grid.ofRows
private theorem box36647_2_gram16_right_eq : splitChild? row36647Orientation.signs box36647_2_gram16_run8 0 0 5 6 (66392500394353) true = box36647_2_gram16_right := by decide +kernel

private def box36647_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram16_left.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a984a96440519541502182a5a465a26521659564856491646152))).map Grid.toRows)
private def box36647_2_gram17_run0 : Option (Grid 11) := box36647_2_gram17_run0Rows.map Grid.ofRows
private theorem box36647_2_gram17_run0_eq : (box36647_2_gram16_left.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a984a96440519541502182a5a465a26521659564856491646152)) = box36647_2_gram17_run0 := by decide +kernel

private def box36647_2_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram17_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a984a964405195415021))).map Grid.toRows)
private def box36647_2_gram17_run8 : Option (Grid 11) := box36647_2_gram17_run8Rows.map Grid.ofRows
private theorem box36647_2_gram17_run8_eq : (box36647_2_gram17_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a984a964405195415021)) = box36647_2_gram17_run8 := by decide +kernel

private def box36647_2_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram17_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092))).map Grid.toRows)
private def box36647_2_gram17_run16 : Option (Grid 11) := box36647_2_gram17_run16Rows.map Grid.ofRows
private theorem box36647_2_gram17_run16_eq : (box36647_2_gram17_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092)) = box36647_2_gram17_run16 := by decide +kernel

private theorem box36647_2_gram17_run : box36647_2_gram16_left.bind (run row36647Orientation.signs 21 0x52105097708387928092904182a992a6a984a96440519541502182a5a465a26521659564856491646152) = box36647_2_gram17_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x52105097708387928092904182a992a6a984a96440519541502182a5a465a26521659564856491646152 box36647_2_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x52105097708387928092904182a992a6a984a964405195415021 box36647_2_gram17_run8_eq (box36647_2_gram17_run16_eq))

def box36647_2_gram17 : Tree 11 := .close 21 0x52105097708387928092904182a992a6a984a96440519541502182a5a465a26521659564856491646152
private theorem box36647_2_gram17_checked : box36647_2_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram17_run (by decide +kernel)

private def box36647_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram16_right.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a160514051502185a642a621a6a465a265819491646152))).map Grid.toRows)
private def box36647_2_gram18_run0 : Option (Grid 11) := box36647_2_gram18_run0Rows.map Grid.ofRows
private theorem box36647_2_gram18_run0_eq : (box36647_2_gram16_right.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a160514051502185a642a621a6a465a265819491646152)) = box36647_2_gram18_run0 := by decide +kernel

private def box36647_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram18_run0.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a1605140515021))).map Grid.toRows)
private def box36647_2_gram18_run8 : Option (Grid 11) := box36647_2_gram18_run8Rows.map Grid.ofRows
private theorem box36647_2_gram18_run8_eq : (box36647_2_gram18_run0.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a1605140515021)) = box36647_2_gram18_run8 := by decide +kernel

private def box36647_2_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram18_run8.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194))).map Grid.toRows)
private def box36647_2_gram18_run16 : Option (Grid 11) := box36647_2_gram18_run16Rows.map Grid.ofRows
private theorem box36647_2_gram18_run16_eq : (box36647_2_gram18_run8.bind (run row36647Orientation.signs 8 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194)) = box36647_2_gram18_run16 := by decide +kernel

private def box36647_2_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram18_run16.bind (run row36647Orientation.signs 8 0x9075708380925062874260515097708382738792749280929041))).map Grid.toRows)
private def box36647_2_gram18_run24 : Option (Grid 11) := box36647_2_gram18_run24Rows.map Grid.ofRows
private theorem box36647_2_gram18_run24_eq : (box36647_2_gram18_run16.bind (run row36647Orientation.signs 8 0x9075708380925062874260515097708382738792749280929041)) = box36647_2_gram18_run24 := by decide +kernel

private def box36647_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram18_run24.bind (run row36647Orientation.signs 5 0x90757083809250628742))).map Grid.toRows)
private def box36647_2_gram18_run32 : Option (Grid 11) := box36647_2_gram18_run32Rows.map Grid.ofRows
private theorem box36647_2_gram18_run32_eq : (box36647_2_gram18_run24.bind (run row36647Orientation.signs 5 0x90757083809250628742)) = box36647_2_gram18_run32 := by decide +kernel

private theorem box36647_2_gram18_run : box36647_2_gram16_right.bind (run row36647Orientation.signs 37 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a160514051502185a642a621a6a465a265819491646152) = box36647_2_gram18_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a160514051502185a642a621a6a465a265819491646152 box36647_2_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a1605140515021 box36647_2_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194 box36647_2_gram18_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x9075708380925062874260515097708382738792749280929041 box36647_2_gram18_run24_eq (box36647_2_gram18_run32_eq))))

def box36647_2_gram18 : Tree 11 := .close 37 0x90757083809250628742605150977083827387927492809290418210421082a992a682a681a680658194a984a9649864605286a160514051502185a642a621a6a465a265819491646152
private theorem box36647_2_gram18_checked : box36647_2_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram18_run (by decide +kernel)

def box36647_2_gram16 : Tree 11 := .split 12 0x3210986486a1312021a686a5819461949864956485649164 5 6 (66392500394353) box36647_2_gram17 box36647_2_gram18
private theorem box36647_2_gram16_checked : box36647_2_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram16_run box36647_2_gram16_left_eq box36647_2_gram16_right_eq box36647_2_gram17_checked box36647_2_gram18_checked

def box36647_2_gram12 : Tree 11 := .split 2 0x9154a451 4 6 (-169684363381541) box36647_2_gram13 box36647_2_gram16
private theorem box36647_2_gram12_checked : box36647_2_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram12_run box36647_2_gram12_left_eq box36647_2_gram12_right_eq box36647_2_gram13_checked box36647_2_gram16_checked

private def box36647_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram11_right.bind (run row36647Orientation.signs 8 0xa45242a6a45242a6a45242a6a45242a6a4524251))).map Grid.toRows)
private def box36647_2_gram19_run0 : Option (Grid 11) := box36647_2_gram19_run0Rows.map Grid.ofRows
private theorem box36647_2_gram19_run0_eq : (box36647_2_gram11_right.bind (run row36647Orientation.signs 8 0xa45242a6a45242a6a45242a6a45242a6a4524251)) = box36647_2_gram19_run0 := by decide +kernel

private def box36647_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram19_run0.bind (run row36647Orientation.signs 2 0xa45242a6))).map Grid.toRows)
private def box36647_2_gram19_run8 : Option (Grid 11) := box36647_2_gram19_run8Rows.map Grid.ofRows
private theorem box36647_2_gram19_run8_eq : (box36647_2_gram19_run0.bind (run row36647Orientation.signs 2 0xa45242a6)) = box36647_2_gram19_run8 := by decide +kernel

private theorem box36647_2_gram19_run : box36647_2_gram11_right.bind (run row36647Orientation.signs 10 0xa45242a6a45242a6a45242a6a45242a6a4524251) = box36647_2_gram19_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa45242a6a45242a6a45242a6a45242a6a4524251 box36647_2_gram19_run0_eq (box36647_2_gram19_run8_eq)

private def box36647_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram19_run8 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram19_left : Option (Grid 11) := box36647_2_gram19_leftRows.map Grid.ofRows
private theorem box36647_2_gram19_left_eq : splitChild? row36647Orientation.signs box36647_2_gram19_run8 0 0 4 6 (-169684363381541) false = box36647_2_gram19_left := by decide +kernel

private def box36647_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram19_run8 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram19_right : Option (Grid 11) := box36647_2_gram19_rightRows.map Grid.ofRows
private theorem box36647_2_gram19_right_eq : splitChild? row36647Orientation.signs box36647_2_gram19_run8 0 0 4 6 (-169684363381541) true = box36647_2_gram19_right := by decide +kernel

private def box36647_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram19_left.bind (run row36647Orientation.signs 4 0x6194915486949564))).map Grid.toRows)
private def box36647_2_gram20_run0 : Option (Grid 11) := box36647_2_gram20_run0Rows.map Grid.ofRows
private theorem box36647_2_gram20_run0_eq : (box36647_2_gram19_left.bind (run row36647Orientation.signs 4 0x6194915486949564)) = box36647_2_gram20_run0 := by decide +kernel

private theorem box36647_2_gram20_run : box36647_2_gram19_left.bind (run row36647Orientation.signs 4 0x6194915486949564) = box36647_2_gram20_run0 :=
  box36647_2_gram20_run0_eq

private def box36647_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram20_run0 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram20_left : Option (Grid 11) := box36647_2_gram20_leftRows.map Grid.ofRows
private theorem box36647_2_gram20_left_eq : splitChild? row36647Orientation.signs box36647_2_gram20_run0 0 0 5 6 (66392500394353) false = box36647_2_gram20_left := by decide +kernel

private def box36647_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram20_run0 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram20_right : Option (Grid 11) := box36647_2_gram20_rightRows.map Grid.ofRows
private theorem box36647_2_gram20_right_eq : splitChild? row36647Orientation.signs box36647_2_gram20_run0 0 0 5 6 (66392500394353) true = box36647_2_gram20_right := by decide +kernel

private def box36647_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram20_left.bind (run row36647Orientation.signs 8 0x321085a6312032103120321092a6a9645021312086a57495a465a26542652165956485646152))).map Grid.toRows)
private def box36647_2_gram21_run0 : Option (Grid 11) := box36647_2_gram21_run0Rows.map Grid.ofRows
private theorem box36647_2_gram21_run0_eq : (box36647_2_gram20_left.bind (run row36647Orientation.signs 8 0x321085a6312032103120321092a6a9645021312086a57495a465a26542652165956485646152)) = box36647_2_gram21_run0 := by decide +kernel

private def box36647_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram21_run0.bind (run row36647Orientation.signs 8 0x321085a6312032103120321092a6a9645021312086a5))).map Grid.toRows)
private def box36647_2_gram21_run8 : Option (Grid 11) := box36647_2_gram21_run8Rows.map Grid.ofRows
private theorem box36647_2_gram21_run8_eq : (box36647_2_gram21_run0.bind (run row36647Orientation.signs 8 0x321085a6312032103120321092a6a9645021312086a5)) = box36647_2_gram21_run8 := by decide +kernel

private def box36647_2_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram21_run8.bind (run row36647Orientation.signs 3 0x321085a63120))).map Grid.toRows)
private def box36647_2_gram21_run16 : Option (Grid 11) := box36647_2_gram21_run16Rows.map Grid.ofRows
private theorem box36647_2_gram21_run16_eq : (box36647_2_gram21_run8.bind (run row36647Orientation.signs 3 0x321085a63120)) = box36647_2_gram21_run16 := by decide +kernel

private theorem box36647_2_gram21_run : box36647_2_gram20_left.bind (run row36647Orientation.signs 19 0x321085a6312032103120321092a6a9645021312086a57495a465a26542652165956485646152) = box36647_2_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x321085a6312032103120321092a6a9645021312086a57495a465a26542652165956485646152 box36647_2_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x321085a6312032103120321092a6a9645021312086a5 box36647_2_gram21_run8_eq (box36647_2_gram21_run16_eq))

private def box36647_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram21_run16 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram21_left : Option (Grid 11) := box36647_2_gram21_leftRows.map Grid.ofRows
private theorem box36647_2_gram21_left_eq : splitChild? row36647Orientation.signs box36647_2_gram21_run16 0 0 4 5 (27658051774158) false = box36647_2_gram21_left := by decide +kernel

private def box36647_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram21_run16 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram21_right : Option (Grid 11) := box36647_2_gram21_rightRows.map Grid.ofRows
private theorem box36647_2_gram21_right_eq : splitChild? row36647Orientation.signs box36647_2_gram21_run16 0 0 4 5 (27658051774158) true = box36647_2_gram21_right := by decide +kernel

private def box36647_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram21_left.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492804192a682a6a984986486547254749285a681a6a4658654925442514051))).map Grid.toRows)
private def box36647_2_gram22_run0 : Option (Grid 11) := box36647_2_gram22_run0Rows.map Grid.ofRows
private theorem box36647_2_gram22_run0_eq : (box36647_2_gram21_left.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492804192a682a6a984986486547254749285a681a6a4658654925442514051)) = box36647_2_gram22_run0 := by decide +kernel

private def box36647_2_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram22_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492804192a682a6a984986486547254))).map Grid.toRows)
private def box36647_2_gram22_run8 : Option (Grid 11) := box36647_2_gram22_run8Rows.map Grid.ofRows
private theorem box36647_2_gram22_run8_eq : (box36647_2_gram22_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492804192a682a6a984986486547254)) = box36647_2_gram22_run8 := by decide +kernel

private def box36647_2_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram22_run8.bind (run row36647Orientation.signs 6 0x721072547154705470838792))).map Grid.toRows)
private def box36647_2_gram22_run16 : Option (Grid 11) := box36647_2_gram22_run16Rows.map Grid.ofRows
private theorem box36647_2_gram22_run16_eq : (box36647_2_gram22_run8.bind (run row36647Orientation.signs 6 0x721072547154705470838792)) = box36647_2_gram22_run16 := by decide +kernel

private theorem box36647_2_gram22_run : box36647_2_gram21_left.bind (run row36647Orientation.signs 22 0x7210725471547054708387927492804192a682a6a984986486547254749285a681a6a4658654925442514051) = box36647_2_gram22_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7210725471547054708387927492804192a682a6a984986486547254749285a681a6a4658654925442514051 box36647_2_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7210725471547054708387927492804192a682a6a984986486547254 box36647_2_gram22_run8_eq (box36647_2_gram22_run16_eq))

def box36647_2_gram22 : Tree 11 := .close 22 0x7210725471547054708387927492804192a682a6a984986486547254749285a681a6a4658654925442514051
private theorem box36647_2_gram22_checked : box36647_2_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram22_run (by decide +kernel)

private def box36647_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram21_right.bind (run row36647Orientation.signs 8 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a642659564865492547254615474924251))).map Grid.toRows)
private def box36647_2_gram23_run0 : Option (Grid 11) := box36647_2_gram23_run0Rows.map Grid.ofRows
private theorem box36647_2_gram23_run0_eq : (box36647_2_gram21_right.bind (run row36647Orientation.signs 8 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a642659564865492547254615474924251)) = box36647_2_gram23_run0 := by decide +kernel

private def box36647_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram23_run0.bind (run row36647Orientation.signs 8 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a6))).map Grid.toRows)
private def box36647_2_gram23_run8 : Option (Grid 11) := box36647_2_gram23_run8Rows.map Grid.ofRows
private theorem box36647_2_gram23_run8_eq : (box36647_2_gram23_run0.bind (run row36647Orientation.signs 8 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a6)) = box36647_2_gram23_run8 := by decide +kernel

private def box36647_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram23_run8.bind (run row36647Orientation.signs 8 0x43824372321043a882a63184865472548273749243728742))).map Grid.toRows)
private def box36647_2_gram23_run16 : Option (Grid 11) := box36647_2_gram23_run16Rows.map Grid.ofRows
private theorem box36647_2_gram23_run16_eq : (box36647_2_gram23_run8.bind (run row36647Orientation.signs 8 0x43824372321043a882a63184865472548273749243728742)) = box36647_2_gram23_run16 := by decide +kernel

private def box36647_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram23_run16.bind (run row36647Orientation.signs 4 0x43824372321043a8))).map Grid.toRows)
private def box36647_2_gram23_run24 : Option (Grid 11) := box36647_2_gram23_run24Rows.map Grid.ofRows
private theorem box36647_2_gram23_run24_eq : (box36647_2_gram23_run16.bind (run row36647Orientation.signs 4 0x43824372321043a8)) = box36647_2_gram23_run24 := by decide +kernel

private theorem box36647_2_gram23_run : box36647_2_gram21_right.bind (run row36647Orientation.signs 28 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a642659564865492547254615474924251) = box36647_2_gram23_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a642659564865492547254615474924251 box36647_2_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a6 box36647_2_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x43824372321043a882a63184865472548273749243728742 box36647_2_gram23_run16_eq (box36647_2_gram23_run24_eq)))

def box36647_2_gram23 : Tree 11 := .close 28 0x43824372321043a882a6318486547254827374924372874285a682a681a6865492547254749285a642659564865492547254615474924251
private theorem box36647_2_gram23_checked : box36647_2_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram23_run (by decide +kernel)

def box36647_2_gram21 : Tree 11 := .split 19 0x321085a6312032103120321092a6a9645021312086a57495a465a26542652165956485646152 4 5 (27658051774158) box36647_2_gram22 box36647_2_gram23
private theorem box36647_2_gram21_checked : box36647_2_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram21_run box36647_2_gram21_left_eq box36647_2_gram21_right_eq box36647_2_gram22_checked box36647_2_gram23_checked

private def box36647_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram20_right.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a63120321086a4312043a842a6a465a26521656152))).map Grid.toRows)
private def box36647_2_gram24_run0 : Option (Grid 11) := box36647_2_gram24_run0Rows.map Grid.ofRows
private theorem box36647_2_gram24_run0_eq : (box36647_2_gram20_right.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a63120321086a4312043a842a6a465a26521656152)) = box36647_2_gram24_run0 := by decide +kernel

private def box36647_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram24_run0.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a631203210))).map Grid.toRows)
private def box36647_2_gram24_run8 : Option (Grid 11) := box36647_2_gram24_run8Rows.map Grid.ofRows
private theorem box36647_2_gram24_run8_eq : (box36647_2_gram24_run0.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a631203210)) = box36647_2_gram24_run8 := by decide +kernel

private theorem box36647_2_gram24_run : box36647_2_gram20_right.bind (run row36647Orientation.signs 16 0x85a6321086543120321085a63120321086a4312043a842a6a465a26521656152) = box36647_2_gram24_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a6321086543120321085a63120321086a4312043a842a6a465a26521656152 box36647_2_gram24_run0_eq (box36647_2_gram24_run8_eq)

private def box36647_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram24_run8 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram24_left : Option (Grid 11) := box36647_2_gram24_leftRows.map Grid.ofRows
private theorem box36647_2_gram24_left_eq : splitChild? row36647Orientation.signs box36647_2_gram24_run8 0 0 4 5 (27658051774158) false = box36647_2_gram24_left := by decide +kernel

private def box36647_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram24_run8 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram24_right : Option (Grid 11) := box36647_2_gram24_rightRows.map Grid.ofRows
private theorem box36647_2_gram24_right_eq : splitChild? row36647Orientation.signs box36647_2_gram24_run8 0 0 4 5 (27658051774158) true = box36647_2_gram24_right := by decide +kernel

private def box36647_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram24_left.bind (run row36647Orientation.signs 8 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a67495a4654265a98495646154a4524251))).map Grid.toRows)
private def box36647_2_gram25_run0 : Option (Grid 11) := box36647_2_gram25_run0Rows.map Grid.ofRows
private theorem box36647_2_gram25_run0_eq : (box36647_2_gram24_left.bind (run row36647Orientation.signs 8 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a67495a4654265a98495646154a4524251)) = box36647_2_gram25_run0 := by decide +kernel

private def box36647_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram25_run0.bind (run row36647Orientation.signs 8 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a6))).map Grid.toRows)
private def box36647_2_gram25_run8 : Option (Grid 11) := box36647_2_gram25_run8Rows.map Grid.ofRows
private theorem box36647_2_gram25_run8_eq : (box36647_2_gram25_run0.bind (run row36647Orientation.signs 8 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a6)) = box36647_2_gram25_run8 := by decide +kernel

private def box36647_2_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram25_run8.bind (run row36647Orientation.signs 8 0x321032a9a398a986a38431849864865493724372))).map Grid.toRows)
private def box36647_2_gram25_run16 : Option (Grid 11) := box36647_2_gram25_run16Rows.map Grid.ofRows
private theorem box36647_2_gram25_run16_eq : (box36647_2_gram25_run8.bind (run row36647Orientation.signs 8 0x321032a9a398a986a38431849864865493724372)) = box36647_2_gram25_run16 := by decide +kernel

private def box36647_2_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram25_run16.bind (run row36647Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box36647_2_gram25_run24 : Option (Grid 11) := box36647_2_gram25_run24Rows.map Grid.ofRows
private theorem box36647_2_gram25_run24_eq : (box36647_2_gram25_run16.bind (run row36647Orientation.signs 2 0x321032a9)) = box36647_2_gram25_run24 := by decide +kernel

private theorem box36647_2_gram25_run : box36647_2_gram24_left.bind (run row36647Orientation.signs 26 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a67495a4654265a98495646154a4524251) = box36647_2_gram25_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a67495a4654265a98495646154a4524251 box36647_2_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a6 box36647_2_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x321032a9a398a986a38431849864865493724372 box36647_2_gram25_run16_eq (box36647_2_gram25_run24_eq)))

def box36647_2_gram25 : Tree 11 := .close 26 0x321032a9a398a986a3843184986486549372437285a692a6a98486547254749292a681a67495a4654265a98495646154a4524251
private theorem box36647_2_gram25_checked : box36647_2_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram25_run (by decide +kernel)

private def box36647_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram24_right.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a642658194956491648654615421544251))).map Grid.toRows)
private def box36647_2_gram26_run0 : Option (Grid 11) := box36647_2_gram26_run0Rows.map Grid.ofRows
private theorem box36647_2_gram26_run0_eq : (box36647_2_gram24_right.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a642658194956491648654615421544251)) = box36647_2_gram26_run0 := by decide +kernel

private def box36647_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram26_run0.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a6))).map Grid.toRows)
private def box36647_2_gram26_run8 : Option (Grid 11) := box36647_2_gram26_run8Rows.map Grid.ofRows
private theorem box36647_2_gram26_run8_eq : (box36647_2_gram26_run0.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a6)) = box36647_2_gram26_run8 := by decide +kernel

private def box36647_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram26_run8.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a69184))).map Grid.toRows)
private def box36647_2_gram26_run16 : Option (Grid 11) := box36647_2_gram26_run16Rows.map Grid.ofRows
private theorem box36647_2_gram26_run16_eq : (box36647_2_gram26_run8.bind (run row36647Orientation.signs 8 0x7342435153413120539732747254749293824382821082a67495986486549541804185a69184)) = box36647_2_gram26_run16 := by decide +kernel

private def box36647_2_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram26_run16.bind (run row36647Orientation.signs 8 0x73424351534131205397327472547492938243828210))).map Grid.toRows)
private def box36647_2_gram26_run24 : Option (Grid 11) := box36647_2_gram26_run24Rows.map Grid.ofRows
private theorem box36647_2_gram26_run24_eq : (box36647_2_gram26_run16.bind (run row36647Orientation.signs 8 0x73424351534131205397327472547492938243828210)) = box36647_2_gram26_run24 := by decide +kernel

private def box36647_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram26_run24.bind (run row36647Orientation.signs 3 0x734243515341))).map Grid.toRows)
private def box36647_2_gram26_run32 : Option (Grid 11) := box36647_2_gram26_run32Rows.map Grid.ofRows
private theorem box36647_2_gram26_run32_eq : (box36647_2_gram26_run24.bind (run row36647Orientation.signs 3 0x734243515341)) = box36647_2_gram26_run32 := by decide +kernel

private theorem box36647_2_gram26_run : box36647_2_gram24_right.bind (run row36647Orientation.signs 35 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a642658194956491648654615421544251) = box36647_2_gram26_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a642658194956491648654615421544251 box36647_2_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a6 box36647_2_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x7342435153413120539732747254749293824382821082a67495986486549541804185a69184 box36647_2_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x73424351534131205397327472547492938243828210 box36647_2_gram26_run24_eq (box36647_2_gram26_run32_eq))))

def box36647_2_gram26 : Tree 11 := .close 35 0x7342435153413120539732747254749293824382821082a67495986486549541804185a6918486549254815440518541502185a681a642658194956491648654615421544251
private theorem box36647_2_gram26_checked : box36647_2_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram26_run (by decide +kernel)

def box36647_2_gram24 : Tree 11 := .split 16 0x85a6321086543120321085a63120321086a4312043a842a6a465a26521656152 4 5 (27658051774158) box36647_2_gram25 box36647_2_gram26
private theorem box36647_2_gram24_checked : box36647_2_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram24_run box36647_2_gram24_left_eq box36647_2_gram24_right_eq box36647_2_gram25_checked box36647_2_gram26_checked

def box36647_2_gram20 : Tree 11 := .split 4 0x6194915486949564 5 6 (66392500394353) box36647_2_gram21 box36647_2_gram24
private theorem box36647_2_gram20_checked : box36647_2_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram20_run box36647_2_gram20_left_eq box36647_2_gram20_right_eq box36647_2_gram21_checked box36647_2_gram24_checked

private def box36647_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram19_right.bind (run row36647Orientation.signs 8 0x6542321043a861949154312042a621a6a465986495646154))).map Grid.toRows)
private def box36647_2_gram27_run0 : Option (Grid 11) := box36647_2_gram27_run0Rows.map Grid.ofRows
private theorem box36647_2_gram27_run0_eq : (box36647_2_gram19_right.bind (run row36647Orientation.signs 8 0x6542321043a861949154312042a621a6a465986495646154)) = box36647_2_gram27_run0 := by decide +kernel

private def box36647_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram27_run0.bind (run row36647Orientation.signs 4 0x6542321043a86194))).map Grid.toRows)
private def box36647_2_gram27_run8 : Option (Grid 11) := box36647_2_gram27_run8Rows.map Grid.ofRows
private theorem box36647_2_gram27_run8_eq : (box36647_2_gram27_run0.bind (run row36647Orientation.signs 4 0x6542321043a86194)) = box36647_2_gram27_run8 := by decide +kernel

private theorem box36647_2_gram27_run : box36647_2_gram19_right.bind (run row36647Orientation.signs 12 0x6542321043a861949154312042a621a6a465986495646154) = box36647_2_gram27_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6542321043a861949154312042a621a6a465986495646154 box36647_2_gram27_run0_eq (box36647_2_gram27_run8_eq)

private def box36647_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram27_run8 0 0 5 6 (63757155153253) false).map Grid.toRows)
private def box36647_2_gram27_left : Option (Grid 11) := box36647_2_gram27_leftRows.map Grid.ofRows
private theorem box36647_2_gram27_left_eq : splitChild? row36647Orientation.signs box36647_2_gram27_run8 0 0 5 6 (63757155153253) false = box36647_2_gram27_left := by decide +kernel

private def box36647_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram27_run8 0 0 5 6 (63757155153253) true).map Grid.toRows)
private def box36647_2_gram27_right : Option (Grid 11) := box36647_2_gram27_rightRows.map Grid.ofRows
private theorem box36647_2_gram27_right_eq : splitChild? row36647Orientation.signs box36647_2_gram27_run8 0 0 5 6 (63757155153253) true = box36647_2_gram27_right := by decide +kernel

private def box36647_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram27_left.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021a465a265426521658194956491646152))).map Grid.toRows)
private def box36647_2_gram28_run0 : Option (Grid 11) := box36647_2_gram28_run0Rows.map Grid.ofRows
private theorem box36647_2_gram28_run0_eq : (box36647_2_gram27_left.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021a465a265426521658194956491646152)) = box36647_2_gram28_run0 := by decide +kernel

private def box36647_2_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram28_run0.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021))).map Grid.toRows)
private def box36647_2_gram28_run8 : Option (Grid 11) := box36647_2_gram28_run8Rows.map Grid.ofRows
private theorem box36647_2_gram28_run8_eq : (box36647_2_gram28_run0.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021)) = box36647_2_gram28_run8 := by decide +kernel

private def box36647_2_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram28_run8.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864))).map Grid.toRows)
private def box36647_2_gram28_run16 : Option (Grid 11) := box36647_2_gram28_run16Rows.map Grid.ofRows
private theorem box36647_2_gram28_run16_eq : (box36647_2_gram28_run8.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864)) = box36647_2_gram28_run16 := by decide +kernel

private def box36647_2_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram28_run16.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492))).map Grid.toRows)
private def box36647_2_gram28_run24 : Option (Grid 11) := box36647_2_gram28_run24Rows.map Grid.ofRows
private theorem box36647_2_gram28_run24_eq : (box36647_2_gram28_run16.bind (run row36647Orientation.signs 8 0x8073809270929842874282a99286725482737492)) = box36647_2_gram28_run24 := by decide +kernel

private def box36647_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram28_run24.bind (run row36647Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36647_2_gram28_run32 : Option (Grid 11) := box36647_2_gram28_run32Rows.map Grid.ofRows
private theorem box36647_2_gram28_run32_eq : (box36647_2_gram28_run24.bind (run row36647Orientation.signs 2 0x80738092)) = box36647_2_gram28_run32 := by decide +kernel

private theorem box36647_2_gram28_run : box36647_2_gram27_left.bind (run row36647Orientation.signs 34 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021a465a265426521658194956491646152) = box36647_2_gram28_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021a465a265426521658194956491646152 box36647_2_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021 box36647_2_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864 box36647_2_gram28_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8073809270929842874282a99286725482737492 box36647_2_gram28_run24_eq (box36647_2_gram28_run32_eq))))

def box36647_2_gram28 : Tree 11 := .close 34 0x8073809270929842874282a99286725482737492874286a1904182a674968194a9649864765492547254749286a1925140515021a465a265426521658194956491646152
private theorem box36647_2_gram28_checked : box36647_2_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram28_run (by decide +kernel)

private def box36647_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram27_right.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6a2654265a16581949164615464526152))).map Grid.toRows)
private def box36647_2_gram29_run0 : Option (Grid 11) := box36647_2_gram29_run0Rows.map Grid.ofRows
private theorem box36647_2_gram29_run0_eq : (box36647_2_gram27_right.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6a2654265a16581949164615464526152)) = box36647_2_gram29_run0 := by decide +kernel

private def box36647_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram29_run0.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6))).map Grid.toRows)
private def box36647_2_gram29_run8 : Option (Grid 11) := box36647_2_gram29_run8Rows.map Grid.ofRows
private theorem box36647_2_gram29_run8_eq : (box36647_2_gram29_run0.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6)) = box36647_2_gram29_run8 := by decide +kernel

private def box36647_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram29_run8.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a452))).map Grid.toRows)
private def box36647_2_gram29_run16 : Option (Grid 11) := box36647_2_gram29_run16Rows.map Grid.ofRows
private theorem box36647_2_gram29_run16_eq : (box36647_2_gram29_run8.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a452)) = box36647_2_gram29_run16 := by decide +kernel

private def box36647_2_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram29_run16.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194))).map Grid.toRows)
private def box36647_2_gram29_run24 : Option (Grid 11) := box36647_2_gram29_run24Rows.map Grid.ofRows
private theorem box36647_2_gram29_run24_eq : (box36647_2_gram29_run16.bind (run row36647Orientation.signs 8 0x438243723270821082a982a681a6806586948194)) = box36647_2_gram29_run24 := by decide +kernel

private def box36647_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram29_run24.bind (run row36647Orientation.signs 2 0x43824372))).map Grid.toRows)
private def box36647_2_gram29_run32 : Option (Grid 11) := box36647_2_gram29_run32Rows.map Grid.ofRows
private theorem box36647_2_gram29_run32_eq : (box36647_2_gram29_run24.bind (run row36647Orientation.signs 2 0x43824372)) = box36647_2_gram29_run32 := by decide +kernel

private theorem box36647_2_gram29_run : box36647_2_gram27_right.bind (run row36647Orientation.signs 34 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6a2654265a16581949164615464526152) = box36647_2_gram29_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6a2654265a16581949164615464526152 box36647_2_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6 box36647_2_gram29_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a452 box36647_2_gram29_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x438243723270821082a982a681a6806586948194 box36647_2_gram29_run24_eq (box36647_2_gram29_run32_eq))))

def box36647_2_gram29 : Tree 11 := .close 34 0x438243723270821082a982a681a6806586948194a964986492649164725470547492a4526452605286a1925140519541502121a6a2654265a16581949164615464526152
private theorem box36647_2_gram29_checked : box36647_2_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram29_run (by decide +kernel)

def box36647_2_gram27 : Tree 11 := .split 12 0x6542321043a861949154312042a621a6a465986495646154 5 6 (63757155153253) box36647_2_gram28 box36647_2_gram29
private theorem box36647_2_gram27_checked : box36647_2_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram27_run box36647_2_gram27_left_eq box36647_2_gram27_right_eq box36647_2_gram28_checked box36647_2_gram29_checked

def box36647_2_gram19 : Tree 11 := .split 10 0xa45242a6a45242a6a45242a6a45242a6a4524251 4 6 (-169684363381541) box36647_2_gram20 box36647_2_gram27
private theorem box36647_2_gram19_checked : box36647_2_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram19_run box36647_2_gram19_left_eq box36647_2_gram19_right_eq box36647_2_gram20_checked box36647_2_gram27_checked

def box36647_2_gram11 : Tree 11 := .split 2 0xa2656152 4 5 (14746568900760) box36647_2_gram12 box36647_2_gram19
private theorem box36647_2_gram11_checked : box36647_2_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram11_run box36647_2_gram11_left_eq box36647_2_gram11_right_eq box36647_2_gram12_checked box36647_2_gram19_checked

def box36647_2_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (40569534647557) box36647_2_gram6 box36647_2_gram11
private theorem box36647_2_gram5_checked : box36647_2_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram5_run box36647_2_gram5_left_eq box36647_2_gram5_right_eq box36647_2_gram6_checked box36647_2_gram11_checked

private def box36647_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564))).map Grid.toRows)
private def box36647_2_gram30_run0 : Option (Grid 11) := box36647_2_gram30_run0Rows.map Grid.ofRows
private theorem box36647_2_gram30_run0_eq : (box36647_2_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564)) = box36647_2_gram30_run0 := by decide +kernel

private theorem box36647_2_gram30_run : box36647_2_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564) = box36647_2_gram30_run0 :=
  box36647_2_gram30_run0_eq

private def box36647_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram30_run0 0 0 5 6 (45727919923554) false).map Grid.toRows)
private def box36647_2_gram30_left : Option (Grid 11) := box36647_2_gram30_leftRows.map Grid.ofRows
private theorem box36647_2_gram30_left_eq : splitChild? row36647Orientation.signs box36647_2_gram30_run0 0 0 5 6 (45727919923554) false = box36647_2_gram30_left := by decide +kernel

private def box36647_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram30_run0 0 0 5 6 (45727919923554) true).map Grid.toRows)
private def box36647_2_gram30_right : Option (Grid 11) := box36647_2_gram30_rightRows.map Grid.ofRows
private theorem box36647_2_gram30_right_eq : splitChild? row36647Orientation.signs box36647_2_gram30_run0 0 0 5 6 (45727919923554) true = box36647_2_gram30_right := by decide +kernel

private def box36647_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram30_left.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165819461949164915465a261a5a2659564))).map Grid.toRows)
private def box36647_2_gram31_run0 : Option (Grid 11) := box36647_2_gram31_run0Rows.map Grid.ofRows
private theorem box36647_2_gram31_run0_eq : (box36647_2_gram30_left.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165819461949164915465a261a5a2659564)) = box36647_2_gram31_run0 := by decide +kernel

private def box36647_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram31_run0.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165))).map Grid.toRows)
private def box36647_2_gram31_run8 : Option (Grid 11) := box36647_2_gram31_run8Rows.map Grid.ofRows
private theorem box36647_2_gram31_run8_eq : (box36647_2_gram31_run0.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165)) = box36647_2_gram31_run8 := by decide +kernel

private def box36647_2_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram31_run8.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561))).map Grid.toRows)
private def box36647_2_gram31_run16 : Option (Grid 11) := box36647_2_gram31_run16Rows.map Grid.ofRows
private theorem box36647_2_gram31_run16_eq : (box36647_2_gram31_run8.bind (run row36647Orientation.signs 8 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561)) = box36647_2_gram31_run16 := by decide +kernel

private def box36647_2_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram31_run16.bind (run row36647Orientation.signs 8 0x8073809270929072904192864075708382738792749280929041))).map Grid.toRows)
private def box36647_2_gram31_run24 : Option (Grid 11) := box36647_2_gram31_run24Rows.map Grid.ofRows
private theorem box36647_2_gram31_run24_eq : (box36647_2_gram31_run16.bind (run row36647Orientation.signs 8 0x8073809270929072904192864075708382738792749280929041)) = box36647_2_gram31_run24 := by decide +kernel

private def box36647_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram31_run24.bind (run row36647Orientation.signs 5 0x80738092709290729041))).map Grid.toRows)
private def box36647_2_gram31_run32 : Option (Grid 11) := box36647_2_gram31_run32Rows.map Grid.ofRows
private theorem box36647_2_gram31_run32_eq : (box36647_2_gram31_run24.bind (run row36647Orientation.signs 5 0x80738092709290729041)) = box36647_2_gram31_run32 := by decide +kernel

private theorem box36647_2_gram31_run : box36647_2_gram30_left.bind (run row36647Orientation.signs 37 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165819461949164915465a261a5a2659564) = box36647_2_gram31_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165819461949164915465a261a5a2659564 box36647_2_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165 box36647_2_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561 box36647_2_gram31_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8073809270929072904192864075708382738792749280929041 box36647_2_gram31_run24_eq (box36647_2_gram31_run32_eq))))

def box36647_2_gram31 : Tree 11 := .close 37 0x80738092709290729041928640757083827387927492809290415021321021a6928682a5986486a18561405150213120816486a14265a1652165819461949164915465a261a5a2659564
private theorem box36647_2_gram31_checked : box36647_2_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram31_run (by decide +kernel)

private def box36647_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram30_right.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_2_gram32_run0 : Option (Grid 11) := box36647_2_gram32_run0Rows.map Grid.ofRows
private theorem box36647_2_gram32_run0_eq : (box36647_2_gram30_right.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_2_gram32_run0 := by decide +kernel

private theorem box36647_2_gram32_run : box36647_2_gram30_right.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_2_gram32_run0 :=
  box36647_2_gram32_run0_eq

private def box36647_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram32_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram32_left : Option (Grid 11) := box36647_2_gram32_leftRows.map Grid.ofRows
private theorem box36647_2_gram32_left_eq : splitChild? row36647Orientation.signs box36647_2_gram32_run0 0 0 4 5 (14746568900760) false = box36647_2_gram32_left := by decide +kernel

private def box36647_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram32_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram32_right : Option (Grid 11) := box36647_2_gram32_rightRows.map Grid.ofRows
private theorem box36647_2_gram32_right_eq : splitChild? row36647Orientation.signs box36647_2_gram32_run0 0 0 4 5 (14746568900760) true = box36647_2_gram32_right := by decide +kernel

private def box36647_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram32_left.bind (run row36647Orientation.signs 8 0x321086a18164925440515021312021a686a581946194856491649154))).map Grid.toRows)
private def box36647_2_gram33_run0 : Option (Grid 11) := box36647_2_gram33_run0Rows.map Grid.ofRows
private theorem box36647_2_gram33_run0_eq : (box36647_2_gram32_left.bind (run row36647Orientation.signs 8 0x321086a18164925440515021312021a686a581946194856491649154)) = box36647_2_gram33_run0 := by decide +kernel

private def box36647_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram33_run0.bind (run row36647Orientation.signs 6 0x321086a18164925440515021))).map Grid.toRows)
private def box36647_2_gram33_run8 : Option (Grid 11) := box36647_2_gram33_run8Rows.map Grid.ofRows
private theorem box36647_2_gram33_run8_eq : (box36647_2_gram33_run0.bind (run row36647Orientation.signs 6 0x321086a18164925440515021)) = box36647_2_gram33_run8 := by decide +kernel

private theorem box36647_2_gram33_run : box36647_2_gram32_left.bind (run row36647Orientation.signs 14 0x321086a18164925440515021312021a686a581946194856491649154) = box36647_2_gram33_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x321086a18164925440515021312021a686a581946194856491649154 box36647_2_gram33_run0_eq (box36647_2_gram33_run8_eq)

private def box36647_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram33_run8 0 0 4 6 (-118038431887948) false).map Grid.toRows)
private def box36647_2_gram33_left : Option (Grid 11) := box36647_2_gram33_leftRows.map Grid.ofRows
private theorem box36647_2_gram33_left_eq : splitChild? row36647Orientation.signs box36647_2_gram33_run8 0 0 4 6 (-118038431887948) false = box36647_2_gram33_left := by decide +kernel

private def box36647_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram33_run8 0 0 4 6 (-118038431887948) true).map Grid.toRows)
private def box36647_2_gram33_right : Option (Grid 11) := box36647_2_gram33_rightRows.map Grid.ofRows
private theorem box36647_2_gram33_right_eq : splitChild? row36647Orientation.signs box36647_2_gram33_run8 0 0 4 6 (-118038431887948) true = box36647_2_gram33_right := by decide +kernel

private def box36647_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram33_left.bind (run row36647Orientation.signs 8 0x8073879280927092829092868273879280929041928680659864605286a14051502121a682a56194856491648164))).map Grid.toRows)
private def box36647_2_gram34_run0 : Option (Grid 11) := box36647_2_gram34_run0Rows.map Grid.ofRows
private theorem box36647_2_gram34_run0_eq : (box36647_2_gram33_left.bind (run row36647Orientation.signs 8 0x8073879280927092829092868273879280929041928680659864605286a14051502121a682a56194856491648164)) = box36647_2_gram34_run0 := by decide +kernel

private def box36647_2_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram34_run0.bind (run row36647Orientation.signs 8 0x8073879280927092829092868273879280929041928680659864605286a1))).map Grid.toRows)
private def box36647_2_gram34_run8 : Option (Grid 11) := box36647_2_gram34_run8Rows.map Grid.ofRows
private theorem box36647_2_gram34_run8_eq : (box36647_2_gram34_run0.bind (run row36647Orientation.signs 8 0x8073879280927092829092868273879280929041928680659864605286a1)) = box36647_2_gram34_run8 := by decide +kernel

private def box36647_2_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram34_run8.bind (run row36647Orientation.signs 7 0x8073879280927092829092868273))).map Grid.toRows)
private def box36647_2_gram34_run16 : Option (Grid 11) := box36647_2_gram34_run16Rows.map Grid.ofRows
private theorem box36647_2_gram34_run16_eq : (box36647_2_gram34_run8.bind (run row36647Orientation.signs 7 0x8073879280927092829092868273)) = box36647_2_gram34_run16 := by decide +kernel

private theorem box36647_2_gram34_run : box36647_2_gram33_left.bind (run row36647Orientation.signs 23 0x8073879280927092829092868273879280929041928680659864605286a14051502121a682a56194856491648164) = box36647_2_gram34_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x8073879280927092829092868273879280929041928680659864605286a14051502121a682a56194856491648164 box36647_2_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x8073879280927092829092868273879280929041928680659864605286a1 box36647_2_gram34_run8_eq (box36647_2_gram34_run16_eq))

def box36647_2_gram34 : Tree 11 := .close 23 0x8073879280927092829092868273879280929041928680659864605286a14051502121a682a56194856491648164
private theorem box36647_2_gram34_checked : box36647_2_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram34_run (by decide +kernel)

private def box36647_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram33_right.bind (run row36647Orientation.signs 8 0x90757083879280625062605286a1506190416041928682a5619498649564856491648164))).map Grid.toRows)
private def box36647_2_gram35_run0 : Option (Grid 11) := box36647_2_gram35_run0Rows.map Grid.ofRows
private theorem box36647_2_gram35_run0_eq : (box36647_2_gram33_right.bind (run row36647Orientation.signs 8 0x90757083879280625062605286a1506190416041928682a5619498649564856491648164)) = box36647_2_gram35_run0 := by decide +kernel

private def box36647_2_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram35_run0.bind (run row36647Orientation.signs 8 0x90757083879280625062605286a1506190416041))).map Grid.toRows)
private def box36647_2_gram35_run8 : Option (Grid 11) := box36647_2_gram35_run8Rows.map Grid.ofRows
private theorem box36647_2_gram35_run8_eq : (box36647_2_gram35_run0.bind (run row36647Orientation.signs 8 0x90757083879280625062605286a1506190416041)) = box36647_2_gram35_run8 := by decide +kernel

private def box36647_2_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram35_run8.bind (run row36647Orientation.signs 2 0x90757083))).map Grid.toRows)
private def box36647_2_gram35_run16 : Option (Grid 11) := box36647_2_gram35_run16Rows.map Grid.ofRows
private theorem box36647_2_gram35_run16_eq : (box36647_2_gram35_run8.bind (run row36647Orientation.signs 2 0x90757083)) = box36647_2_gram35_run16 := by decide +kernel

private theorem box36647_2_gram35_run : box36647_2_gram33_right.bind (run row36647Orientation.signs 18 0x90757083879280625062605286a1506190416041928682a5619498649564856491648164) = box36647_2_gram35_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90757083879280625062605286a1506190416041928682a5619498649564856491648164 box36647_2_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90757083879280625062605286a1506190416041 box36647_2_gram35_run8_eq (box36647_2_gram35_run16_eq))

def box36647_2_gram35 : Tree 11 := .close 18 0x90757083879280625062605286a1506190416041928682a5619498649564856491648164
private theorem box36647_2_gram35_checked : box36647_2_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram35_run (by decide +kernel)

def box36647_2_gram33 : Tree 11 := .split 14 0x321086a18164925440515021312021a686a581946194856491649154 4 6 (-118038431887948) box36647_2_gram34 box36647_2_gram35
private theorem box36647_2_gram33_checked : box36647_2_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram33_run box36647_2_gram33_left_eq box36647_2_gram33_right_eq box36647_2_gram34_checked box36647_2_gram35_checked

private def box36647_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram32_right.bind (run row36647Orientation.signs 5 0x61545462615265424251))).map Grid.toRows)
private def box36647_2_gram36_run0 : Option (Grid 11) := box36647_2_gram36_run0Rows.map Grid.ofRows
private theorem box36647_2_gram36_run0_eq : (box36647_2_gram32_right.bind (run row36647Orientation.signs 5 0x61545462615265424251)) = box36647_2_gram36_run0 := by decide +kernel

private theorem box36647_2_gram36_run : box36647_2_gram32_right.bind (run row36647Orientation.signs 5 0x61545462615265424251) = box36647_2_gram36_run0 :=
  box36647_2_gram36_run0_eq

def box36647_2_gram36 : Tree 11 := .close 5 0x61545462615265424251
private theorem box36647_2_gram36_checked : box36647_2_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram36_run (by decide +kernel)

def box36647_2_gram32 : Tree 11 := .split 3 0xa26542656152 4 5 (14746568900760) box36647_2_gram33 box36647_2_gram36
private theorem box36647_2_gram32_checked : box36647_2_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram32_run box36647_2_gram32_left_eq box36647_2_gram32_right_eq box36647_2_gram33_checked box36647_2_gram36_checked

def box36647_2_gram30 : Tree 11 := .split 6 0x21a66194915442a698649564 5 6 (45727919923554) box36647_2_gram31 box36647_2_gram32
private theorem box36647_2_gram30_checked : box36647_2_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram30_run box36647_2_gram30_left_eq box36647_2_gram30_right_eq box36647_2_gram31_checked box36647_2_gram32_checked

def box36647_2_gram4 : Tree 11 := .split 0 0x0 4 6 (-143861397634744) box36647_2_gram5 box36647_2_gram30
theorem box36647_2_gram4_checked : box36647_2_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram4_run box36647_2_gram4_left_eq box36647_2_gram4_right_eq box36647_2_gram5_checked box36647_2_gram30_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
