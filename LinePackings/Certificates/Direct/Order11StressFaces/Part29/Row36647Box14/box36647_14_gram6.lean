module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a265426565a2a265216565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_14_gram6_run0 : Option (Grid 11) := box36647_14_gram6_run0Rows.map Grid.ofRows
private theorem box36647_14_gram6_run0_eq : (box36647_14_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a265426565a2a265216565a221a6a2656194915465a261a5a2659564)) = box36647_14_gram6_run0 := by decide +kernel

private def box36647_14_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram6_run0.bind (run row36647Orientation.signs 8 0xa26565a2a265426565a2a265216565a2))).map Grid.toRows)
private def box36647_14_gram6_run8 : Option (Grid 11) := box36647_14_gram6_run8Rows.map Grid.ofRows
private theorem box36647_14_gram6_run8_eq : (box36647_14_gram6_run0.bind (run row36647Orientation.signs 8 0xa26565a2a265426565a2a265216565a2)) = box36647_14_gram6_run8 := by decide +kernel

private theorem box36647_14_gram6_run : box36647_14_gram5_left.bind (run row36647Orientation.signs 16 0xa26565a2a265426565a2a265216565a221a6a2656194915465a261a5a2659564) = box36647_14_gram6_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa26565a2a265426565a2a265216565a221a6a2656194915465a261a5a2659564 box36647_14_gram6_run0_eq (box36647_14_gram6_run8_eq)

private def box36647_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram6_run8 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram6_left : Option (Grid 11) := box36647_14_gram6_leftRows.map Grid.ofRows
private theorem box36647_14_gram6_left_eq : splitChild? row36647Orientation.signs box36647_14_gram6_run8 0 0 4 5 (28069434922940) false = box36647_14_gram6_left := by decide +kernel

private def box36647_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram6_run8 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram6_right : Option (Grid 11) := box36647_14_gram6_rightRows.map Grid.ofRows
private theorem box36647_14_gram6_right_eq : splitChild? row36647Orientation.signs box36647_14_gram6_run8 0 0 4 5 (28069434922940) true = box36647_14_gram6_right := by decide +kernel

private def box36647_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram6_left.bind (run row36647Orientation.signs 7 0x65a2a265915465a2a45274514251))).map Grid.toRows)
private def box36647_14_gram7_run0 : Option (Grid 11) := box36647_14_gram7_run0Rows.map Grid.ofRows
private theorem box36647_14_gram7_run0_eq : (box36647_14_gram6_left.bind (run row36647Orientation.signs 7 0x65a2a265915465a2a45274514251)) = box36647_14_gram7_run0 := by decide +kernel

private theorem box36647_14_gram7_run : box36647_14_gram6_left.bind (run row36647Orientation.signs 7 0x65a2a265915465a2a45274514251) = box36647_14_gram7_run0 :=
  box36647_14_gram7_run0_eq

private def box36647_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram7_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram7_left : Option (Grid 11) := box36647_14_gram7_leftRows.map Grid.ofRows
private theorem box36647_14_gram7_left_eq : splitChild? row36647Orientation.signs box36647_14_gram7_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram7_left := by decide +kernel

private def box36647_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram7_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram7_right : Option (Grid 11) := box36647_14_gram7_rightRows.map Grid.ofRows
private theorem box36647_14_gram7_right_eq : splitChild? row36647Orientation.signs box36647_14_gram7_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram7_right := by decide +kernel

private def box36647_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram7_left.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a06260524052605140515021a465426521658694619495646154))).map Grid.toRows)
private def box36647_14_gram8_run0 : Option (Grid 11) := box36647_14_gram8_run0Rows.map Grid.ofRows
private theorem box36647_14_gram8_run0_eq : (box36647_14_gram7_left.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a06260524052605140515021a465426521658694619495646154)) = box36647_14_gram8_run0 := by decide +kernel

private def box36647_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_run0.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a0626052405260514051))).map Grid.toRows)
private def box36647_14_gram8_run8 : Option (Grid 11) := box36647_14_gram8_run8Rows.map Grid.ofRows
private theorem box36647_14_gram8_run8_eq : (box36647_14_gram8_run0.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a0626052405260514051)) = box36647_14_gram8_run8 := by decide +kernel

private def box36647_14_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_run8.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4))).map Grid.toRows)
private def box36647_14_gram8_run16 : Option (Grid 11) := box36647_14_gram8_run16Rows.map Grid.ofRows
private theorem box36647_14_gram8_run16_eq : (box36647_14_gram8_run8.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4)) = box36647_14_gram8_run16 := by decide +kernel

private def box36647_14_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_run16.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a6))).map Grid.toRows)
private def box36647_14_gram8_run24 : Option (Grid 11) := box36647_14_gram8_run24Rows.map Grid.ofRows
private theorem box36647_14_gram8_run24_eq : (box36647_14_gram8_run16.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a6)) = box36647_14_gram8_run24 := by decide +kernel

private def box36647_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_run24.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a698648654725470837492))).map Grid.toRows)
private def box36647_14_gram8_run32 : Option (Grid 11) := box36647_14_gram8_run32Rows.map Grid.ofRows
private theorem box36647_14_gram8_run32_eq : (box36647_14_gram8_run24.bind (run row36647Orientation.signs 8 0x72547083827374928742327080a985a682a698648654725470837492)) = box36647_14_gram8_run32 := by decide +kernel

private def box36647_14_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_run32.bind (run row36647Orientation.signs 6 0x725470838273749287423270))).map Grid.toRows)
private def box36647_14_gram8_run40 : Option (Grid 11) := box36647_14_gram8_run40Rows.map Grid.ofRows
private theorem box36647_14_gram8_run40_eq : (box36647_14_gram8_run32.bind (run row36647Orientation.signs 6 0x725470838273749287423270)) = box36647_14_gram8_run40 := by decide +kernel

private theorem box36647_14_gram8_run : box36647_14_gram7_left.bind (run row36647Orientation.signs 46 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a06260524052605140515021a465426521658694619495646154) = box36647_14_gram8_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a06260524052605140515021a465426521658694619495646154 box36647_14_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a0626052405260514051 box36647_14_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4 box36647_14_gram8_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a6 box36647_14_gram8_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x72547083827374928742327080a985a682a698648654725470837492 box36647_14_gram8_run32_eq (box36647_14_gram8_run40_eq)))))

private def box36647_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram8_run40 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram8_left : Option (Grid 11) := box36647_14_gram8_leftRows.map Grid.ofRows
private theorem box36647_14_gram8_left_eq : splitChild? row36647Orientation.signs box36647_14_gram8_run40 0 0 4 5 (15741129565987) false = box36647_14_gram8_left := by decide +kernel

private def box36647_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram8_run40 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram8_right : Option (Grid 11) := box36647_14_gram8_rightRows.map Grid.ofRows
private theorem box36647_14_gram8_right_eq : splitChild? row36647Orientation.signs box36647_14_gram8_run40 0 0 4 5 (15741129565987) true = box36647_14_gram8_right := by decide +kernel

private def box36647_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_left.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984725491544052a96140515021a4654265a16521656154))).map Grid.toRows)
private def box36647_14_gram9_run0 : Option (Grid 11) := box36647_14_gram9_run0Rows.map Grid.ofRows
private theorem box36647_14_gram9_run0_eq : (box36647_14_gram8_left.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984725491544052a96140515021a4654265a16521656154)) = box36647_14_gram9_run0 := by decide +kernel

private def box36647_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram9_run0.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984725491544052))).map Grid.toRows)
private def box36647_14_gram9_run8 : Option (Grid 11) := box36647_14_gram9_run8Rows.map Grid.ofRows
private theorem box36647_14_gram9_run8_eq : (box36647_14_gram9_run0.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984725491544052)) = box36647_14_gram9_run8 := by decide +kernel

private def box36647_14_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram9_run8.bind (run row36647Orientation.signs 4 0x8073879280927092))).map Grid.toRows)
private def box36647_14_gram9_run16 : Option (Grid 11) := box36647_14_gram9_run16Rows.map Grid.ofRows
private theorem box36647_14_gram9_run16_eq : (box36647_14_gram9_run8.bind (run row36647Orientation.signs 4 0x8073879280927092)) = box36647_14_gram9_run16 := by decide +kernel

private theorem box36647_14_gram9_run : box36647_14_gram8_left.bind (run row36647Orientation.signs 20 0x80738792809270929842904182a992a6a984725491544052a96140515021a4654265a16521656154) = box36647_14_gram9_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x80738792809270929842904182a992a6a984725491544052a96140515021a4654265a16521656154 box36647_14_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x80738792809270929842904182a992a6a984725491544052 box36647_14_gram9_run8_eq (box36647_14_gram9_run16_eq))

def box36647_14_gram9 : Tree 11 := .close 20 0x80738792809270929842904182a992a6a984725491544052a96140515021a4654265a16521656154
private theorem box36647_14_gram9_checked : box36647_14_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram9_run (by decide +kernel)

private def box36647_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram8_right.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a46542652165956486547254615470838273749287423270))).map Grid.toRows)
private def box36647_14_gram10_run0 : Option (Grid 11) := box36647_14_gram10_run0Rows.map Grid.ofRows
private theorem box36647_14_gram10_run0_eq : (box36647_14_gram8_right.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a46542652165956486547254615470838273749287423270)) = box36647_14_gram10_run0 := by decide +kernel

private def box36647_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run0.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a465426521659564))).map Grid.toRows)
private def box36647_14_gram10_run8 : Option (Grid 11) := box36647_14_gram10_run8Rows.map Grid.ofRows
private theorem box36647_14_gram10_run8_eq : (box36647_14_gram10_run0.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a465426521659564)) = box36647_14_gram10_run8 := by decide +kernel

private def box36647_14_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run8.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a96486547254915470838273749240528742))).map Grid.toRows)
private def box36647_14_gram10_run16 : Option (Grid 11) := box36647_14_gram10_run16Rows.map Grid.ofRows
private theorem box36647_14_gram10_run16_eq : (box36647_14_gram10_run8.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a96486547254915470838273749240528742)) = box36647_14_gram10_run16 := by decide +kernel

private def box36647_14_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run16.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a964))).map Grid.toRows)
private def box36647_14_gram10_run24 : Option (Grid 11) := box36647_14_gram10_run24Rows.map Grid.ofRows
private theorem box36647_14_gram10_run24_eq : (box36647_14_gram10_run16.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a964)) = box36647_14_gram10_run24 := by decide +kernel

private def box36647_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run24.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a69276769486547654725470838273749280929842))).map Grid.toRows)
private def box36647_14_gram10_run32 : Option (Grid 11) := box36647_14_gram10_run32Rows.map Grid.ofRows
private theorem box36647_14_gram10_run32_eq : (box36647_14_gram10_run24.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a69276769486547654725470838273749280929842)) = box36647_14_gram10_run32 := by decide +kernel

private def box36647_14_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run32.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a692767694))).map Grid.toRows)
private def box36647_14_gram10_run40 : Option (Grid 11) := box36647_14_gram10_run40Rows.map Grid.ofRows
private theorem box36647_14_gram10_run40_eq : (box36647_14_gram10_run32.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083807374928072874280a982a692767694)) = box36647_14_gram10_run40 := by decide +kernel

private def box36647_14_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run40.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083))).map Grid.toRows)
private def box36647_14_gram10_run48 : Option (Grid 11) := box36647_14_gram10_run48Rows.map Grid.ofRows
private theorem box36647_14_gram10_run48_eq : (box36647_14_gram10_run40.bind (run row36647Orientation.signs 8 0x9574749274517120927676947654725471547083)) = box36647_14_gram10_run48 := by decide +kernel

private def box36647_14_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram10_run48.bind (run row36647Orientation.signs 2 0x95747492))).map Grid.toRows)
private def box36647_14_gram10_run56 : Option (Grid 11) := box36647_14_gram10_run56Rows.map Grid.ofRows
private theorem box36647_14_gram10_run56_eq : (box36647_14_gram10_run48.bind (run row36647Orientation.signs 2 0x95747492)) = box36647_14_gram10_run56 := by decide +kernel

private theorem box36647_14_gram10_run : box36647_14_gram8_right.bind (run row36647Orientation.signs 58 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a46542652165956486547254615470838273749287423270) = box36647_14_gram10_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a46542652165956486547254615470838273749287423270 box36647_14_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a465426521659564 box36647_14_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a96486547254915470838273749240528742 box36647_14_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a964 box36647_14_gram10_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x9574749274517120927676947654725471547083807374928072874280a982a69276769486547654725470838273749280929842 box36647_14_gram10_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x9574749274517120927676947654725471547083807374928072874280a982a692767694 box36647_14_gram10_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x9574749274517120927676947654725471547083 box36647_14_gram10_run48_eq (box36647_14_gram10_run56_eq)))))))

def box36647_14_gram10 : Tree 11 := .close 58 0x9574749274517120927676947654725471547083807374928072874280a982a6927676948654765472547083827374928092984287429041327085a692a682a6a984a9648654725491547083827374924052874240515021327085a6a46542652165956486547254615470838273749287423270
private theorem box36647_14_gram10_checked : box36647_14_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram10_run (by decide +kernel)

def box36647_14_gram8 : Tree 11 := .split 46 0x72547083827374928742327080a985a682a6986486547254708374928742725474927254749280a985a682a69864865472547492904185a692a686a4a984a9649154a06260524052605140515021a465426521658694619495646154 4 5 (15741129565987) box36647_14_gram9 box36647_14_gram10
private theorem box36647_14_gram8_checked : box36647_14_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram8_run box36647_14_gram8_left_eq box36647_14_gram8_right_eq box36647_14_gram9_checked box36647_14_gram10_checked

private def box36647_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram7_right.bind (run row36647Orientation.signs 8 0x72547496986476547692749286a4925460524051502182a5a46542652165619495648564))).map Grid.toRows)
private def box36647_14_gram11_run0 : Option (Grid 11) := box36647_14_gram11_run0Rows.map Grid.ofRows
private theorem box36647_14_gram11_run0_eq : (box36647_14_gram7_right.bind (run row36647Orientation.signs 8 0x72547496986476547692749286a4925460524051502182a5a46542652165619495648564)) = box36647_14_gram11_run0 := by decide +kernel

private def box36647_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram11_run0.bind (run row36647Orientation.signs 8 0x72547496986476547692749286a4925460524051))).map Grid.toRows)
private def box36647_14_gram11_run8 : Option (Grid 11) := box36647_14_gram11_run8Rows.map Grid.ofRows
private theorem box36647_14_gram11_run8_eq : (box36647_14_gram11_run0.bind (run row36647Orientation.signs 8 0x72547496986476547692749286a4925460524051)) = box36647_14_gram11_run8 := by decide +kernel

private def box36647_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram11_run8.bind (run row36647Orientation.signs 2 0x72547496))).map Grid.toRows)
private def box36647_14_gram11_run16 : Option (Grid 11) := box36647_14_gram11_run16Rows.map Grid.ofRows
private theorem box36647_14_gram11_run16_eq : (box36647_14_gram11_run8.bind (run row36647Orientation.signs 2 0x72547496)) = box36647_14_gram11_run16 := by decide +kernel

private theorem box36647_14_gram11_run : box36647_14_gram7_right.bind (run row36647Orientation.signs 18 0x72547496986476547692749286a4925460524051502182a5a46542652165619495648564) = box36647_14_gram11_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x72547496986476547692749286a4925460524051502182a5a46542652165619495648564 box36647_14_gram11_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x72547496986476547692749286a4925460524051 box36647_14_gram11_run8_eq (box36647_14_gram11_run16_eq))

private def box36647_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram11_run16 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram11_left : Option (Grid 11) := box36647_14_gram11_leftRows.map Grid.ofRows
private theorem box36647_14_gram11_left_eq : splitChild? row36647Orientation.signs box36647_14_gram11_run16 0 0 4 5 (15741129565987) false = box36647_14_gram11_left := by decide +kernel

private def box36647_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram11_run16 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram11_right : Option (Grid 11) := box36647_14_gram11_rightRows.map Grid.ofRows
private theorem box36647_14_gram11_right_eq : splitChild? row36647Orientation.signs box36647_14_gram11_run16 0 0 4 5 (15741129565987) true = box36647_14_gram11_right := by decide +kernel

private def box36647_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram11_left.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a46542652165956492547254915471546154))).map Grid.toRows)
private def box36647_14_gram12_run0 : Option (Grid 11) := box36647_14_gram12_run0Rows.map Grid.ofRows
private theorem box36647_14_gram12_run0_eq : (box36647_14_gram11_left.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a46542652165956492547254915471546154)) = box36647_14_gram12_run0 := by decide +kernel

private def box36647_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run0.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a465))).map Grid.toRows)
private def box36647_14_gram12_run8 : Option (Grid 11) := box36647_14_gram12_run8Rows.map Grid.ofRows
private theorem box36647_14_gram12_run8_eq : (box36647_14_gram12_run0.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a465)) = box36647_14_gram12_run8 := by decide +kernel

private def box36647_14_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run8.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a964925472549154))).map Grid.toRows)
private def box36647_14_gram12_run16 : Option (Grid 11) := box36647_14_gram12_run16Rows.map Grid.ofRows
private theorem box36647_14_gram12_run16_eq : (box36647_14_gram12_run8.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a964925472549154)) = box36647_14_gram12_run16 := by decide +kernel

private def box36647_14_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run16.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041))).map Grid.toRows)
private def box36647_14_gram12_run24 : Option (Grid 11) := box36647_14_gram12_run24Rows.map Grid.ofRows
private theorem box36647_14_gram12_run24_eq : (box36647_14_gram12_run16.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041)) = box36647_14_gram12_run24 := by decide +kernel

private def box36647_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run24.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a9927676547254))).map Grid.toRows)
private def box36647_14_gram12_run32 : Option (Grid 11) := box36647_14_gram12_run32Rows.map Grid.ofRows
private theorem box36647_14_gram12_run32_eq : (box36647_14_gram12_run24.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492809290729842874282a9927676547254)) = box36647_14_gram12_run32 := by decide +kernel

private def box36647_14_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run32.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492))).map Grid.toRows)
private def box36647_14_gram12_run40 : Option (Grid 11) := box36647_14_gram12_run40Rows.map Grid.ofRows
private theorem box36647_14_gram12_run40_eq : (box36647_14_gram12_run32.bind (run row36647Orientation.signs 8 0x907290626051927050977254708380737492)) = box36647_14_gram12_run40 := by decide +kernel

private def box36647_14_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram12_run40.bind (run row36647Orientation.signs 1 0x9072))).map Grid.toRows)
private def box36647_14_gram12_run48 : Option (Grid 11) := box36647_14_gram12_run48Rows.map Grid.ofRows
private theorem box36647_14_gram12_run48_eq : (box36647_14_gram12_run40.bind (run row36647Orientation.signs 1 0x9072)) = box36647_14_gram12_run48 := by decide +kernel

private theorem box36647_14_gram12_run : box36647_14_gram11_left.bind (run row36647Orientation.signs 49 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a46542652165956492547254915471546154) = box36647_14_gram12_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a46542652165956492547254915471546154 box36647_14_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a465 box36647_14_gram12_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a964925472549154 box36647_14_gram12_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041 box36647_14_gram12_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x907290626051927050977254708380737492809290729842874282a9927676547254 box36647_14_gram12_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x907290626051927050977254708380737492 box36647_14_gram12_run40_eq (box36647_14_gram12_run48_eq))))))

def box36647_14_gram12 : Tree 11 := .close 49 0x907290626051927050977254708380737492809290729842874282a992767654725470838273769274929842874295419041327082a980a9a984a9649254725491547492a06260514051904170415021a46542652165956492547254915471546154
private theorem box36647_14_gram12_checked : box36647_14_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram12_run (by decide +kernel)

private def box36647_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram11_right.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a06260517496a4654265a1659564765461547692))).map Grid.toRows)
private def box36647_14_gram13_run0 : Option (Grid 11) := box36647_14_gram13_run0Rows.map Grid.ofRows
private theorem box36647_14_gram13_run0_eq : (box36647_14_gram11_right.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a06260517496a4654265a1659564765461547692)) = box36647_14_gram13_run0 := by decide +kernel

private def box36647_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run0.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a0626051))).map Grid.toRows)
private def box36647_14_gram13_run8 : Option (Grid 11) := box36647_14_gram13_run8Rows.map Grid.ofRows
private theorem box36647_14_gram13_run8_eq : (box36647_14_gram13_run0.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a0626051)) = box36647_14_gram13_run8 := by decide +kernel

private def box36647_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run8.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a97496))).map Grid.toRows)
private def box36647_14_gram13_run16 : Option (Grid 11) := box36647_14_gram13_run16Rows.map Grid.ofRows
private theorem box36647_14_gram13_run16_eq : (box36647_14_gram13_run8.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a97496)) = box36647_14_gram13_run16 := by decide +kernel

private def box36647_14_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run16.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a9))).map Grid.toRows)
private def box36647_14_gram13_run24 : Option (Grid 11) := box36647_14_gram13_run24Rows.map Grid.ofRows
private theorem box36647_14_gram13_run24_eq : (box36647_14_gram13_run16.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a9)) = box36647_14_gram13_run24 := by decide +kernel

private def box36647_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run24.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083))).map Grid.toRows)
private def box36647_14_gram13_run32 : Option (Grid 11) := box36647_14_gram13_run32Rows.map Grid.ofRows
private theorem box36647_14_gram13_run32_eq : (box36647_14_gram13_run24.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083)) = box36647_14_gram13_run32 := by decide +kernel

private def box36647_14_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run32.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a072807240729842))).map Grid.toRows)
private def box36647_14_gram13_run40 : Option (Grid 11) := box36647_14_gram13_run40Rows.map Grid.ofRows
private theorem box36647_14_gram13_run40_eq : (box36647_14_gram13_run32.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a072807240729842)) = box36647_14_gram13_run40 := by decide +kernel

private def box36647_14_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run40.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a7657654725471547083))).map Grid.toRows)
private def box36647_14_gram13_run48 : Option (Grid 11) := box36647_14_gram13_run48Rows.map Grid.ofRows
private theorem box36647_14_gram13_run48_eq : (box36647_14_gram13_run40.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a7657654725471547083)) = box36647_14_gram13_run48 := by decide +kernel

private def box36647_14_gram13_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run48.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041))).map Grid.toRows)
private def box36647_14_gram13_run56 : Option (Grid 11) := box36647_14_gram13_run56Rows.map Grid.ofRows
private theorem box36647_14_gram13_run56_eq : (box36647_14_gram13_run48.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041)) = box36647_14_gram13_run56 := by decide +kernel

private def box36647_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run56.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a950979276765472547154708380737692))).map Grid.toRows)
private def box36647_14_gram13_run64 : Option (Grid 11) := box36647_14_gram13_run64Rows.map Grid.ofRows
private theorem box36647_14_gram13_run64_eq : (box36647_14_gram13_run56.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a950979276765472547154708380737692)) = box36647_14_gram13_run64 := by decide +kernel

private def box36647_14_gram13_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run64.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a9))).map Grid.toRows)
private def box36647_14_gram13_run72 : Option (Grid 11) := box36647_14_gram13_run72Rows.map Grid.ofRows
private theorem box36647_14_gram13_run72_eq : (box36647_14_gram13_run64.bind (run row36647Orientation.signs 8 0x8073807287427451705150418290712082a9)) = box36647_14_gram13_run72 := by decide +kernel

private def box36647_14_gram13_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram13_run72.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_14_gram13_run80 : Option (Grid 11) := box36647_14_gram13_run80Rows.map Grid.ofRows
private theorem box36647_14_gram13_run80_eq : (box36647_14_gram13_run72.bind (run row36647Orientation.signs 1 0x8073)) = box36647_14_gram13_run80 := by decide +kernel

private theorem box36647_14_gram13_run : box36647_14_gram11_right.bind (run row36647Orientation.signs 81 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a06260517496a4654265a1659564765461547692) = box36647_14_gram13_run80 :=
  run_from_eq row36647Orientation.signs 8 73 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a06260517496a4654265a1659564765461547692 box36647_14_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 65 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a0626051 box36647_14_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 57 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a97496 box36647_14_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 49 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a9 box36647_14_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 41 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083 box36647_14_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 33 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a072807240729842 box36647_14_gram13_run40_eq (run_from_eq row36647Orientation.signs 8 25 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a7657654725471547083 box36647_14_gram13_run48_eq (run_from_eq row36647Orientation.signs 8 17 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041 box36647_14_gram13_run56_eq (run_from_eq row36647Orientation.signs 8 9 0x8073807287427451705150418290712082a950979276765472547154708380737692 box36647_14_gram13_run64_eq (run_from_eq row36647Orientation.signs 8 1 0x8073807287427451705150418290712082a9 box36647_14_gram13_run72_eq (box36647_14_gram13_run80_eq))))))))))

def box36647_14_gram13 : Tree 11 := .close 81 0x8073807287427451705150418290712082a95097927676547254715470838073769274929072807240729842874270a19041712082a99276a76576547254715470838273807376927492a0728072407298428742327082a99276a765765472547083827376927492a7529842874282a980a972548273749298428742904182a974969574a9647654925472549154a06260517496a4654265a1659564765461547692
private theorem box36647_14_gram13_checked : box36647_14_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram13_run (by decide +kernel)

def box36647_14_gram11 : Tree 11 := .split 18 0x72547496986476547692749286a4925460524051502182a5a46542652165619495648564 4 5 (15741129565987) box36647_14_gram12 box36647_14_gram13
private theorem box36647_14_gram11_checked : box36647_14_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram11_run box36647_14_gram11_left_eq box36647_14_gram11_right_eq box36647_14_gram12_checked box36647_14_gram13_checked

def box36647_14_gram7 : Tree 11 := .split 7 0x65a2a265915465a2a45274514251 4 6 (-176009099206376) box36647_14_gram8 box36647_14_gram11
private theorem box36647_14_gram7_checked : box36647_14_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram7_run box36647_14_gram7_left_eq box36647_14_gram7_right_eq box36647_14_gram8_checked box36647_14_gram11_checked

private def box36647_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram6_right.bind (run row36647Orientation.signs 8 0x65a2a265915465a2a452a2654265956465a24251))).map Grid.toRows)
private def box36647_14_gram14_run0 : Option (Grid 11) := box36647_14_gram14_run0Rows.map Grid.ofRows
private theorem box36647_14_gram14_run0_eq : (box36647_14_gram6_right.bind (run row36647Orientation.signs 8 0x65a2a265915465a2a452a2654265956465a24251)) = box36647_14_gram14_run0 := by decide +kernel

private def box36647_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram14_run0.bind (run row36647Orientation.signs 2 0x65a2a265))).map Grid.toRows)
private def box36647_14_gram14_run8 : Option (Grid 11) := box36647_14_gram14_run8Rows.map Grid.ofRows
private theorem box36647_14_gram14_run8_eq : (box36647_14_gram14_run0.bind (run row36647Orientation.signs 2 0x65a2a265)) = box36647_14_gram14_run8 := by decide +kernel

private theorem box36647_14_gram14_run : box36647_14_gram6_right.bind (run row36647Orientation.signs 10 0x65a2a265915465a2a452a2654265956465a24251) = box36647_14_gram14_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65a2a265915465a2a452a2654265956465a24251 box36647_14_gram14_run0_eq (box36647_14_gram14_run8_eq)

private def box36647_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram14_run8 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram14_left : Option (Grid 11) := box36647_14_gram14_leftRows.map Grid.ofRows
private theorem box36647_14_gram14_left_eq : splitChild? row36647Orientation.signs box36647_14_gram14_run8 0 0 4 6 (-176009099206376) false = box36647_14_gram14_left := by decide +kernel

private def box36647_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram14_run8 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram14_right : Option (Grid 11) := box36647_14_gram14_rightRows.map Grid.ofRows
private theorem box36647_14_gram14_right_eq : splitChild? row36647Orientation.signs box36647_14_gram14_run8 0 0 4 6 (-176009099206376) true = box36647_14_gram14_right := by decide +kernel

private theorem box36647_14_gram15_run : box36647_14_gram14_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram14_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram14_left

private def box36647_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram14_left 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram15_left : Option (Grid 11) := box36647_14_gram15_leftRows.map Grid.ofRows
private theorem box36647_14_gram15_left_eq : splitChild? row36647Orientation.signs box36647_14_gram14_left 0 0 4 5 (40397740279893) false = box36647_14_gram15_left := by decide +kernel

private def box36647_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram14_left 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram15_right : Option (Grid 11) := box36647_14_gram15_rightRows.map Grid.ofRows
private theorem box36647_14_gram15_right_eq : splitChild? row36647Orientation.signs box36647_14_gram14_left 0 0 4 5 (40397740279893) true = box36647_14_gram15_right := by decide +kernel

private def box36647_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram15_left.bind (run row36647Orientation.signs 3 0x7495a4659564))).map Grid.toRows)
private def box36647_14_gram16_run0 : Option (Grid 11) := box36647_14_gram16_run0Rows.map Grid.ofRows
private theorem box36647_14_gram16_run0_eq : (box36647_14_gram15_left.bind (run row36647Orientation.signs 3 0x7495a4659564)) = box36647_14_gram16_run0 := by decide +kernel

private theorem box36647_14_gram16_run : box36647_14_gram15_left.bind (run row36647Orientation.signs 3 0x7495a4659564) = box36647_14_gram16_run0 :=
  box36647_14_gram16_run0_eq

private def box36647_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram16_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram16_left : Option (Grid 11) := box36647_14_gram16_leftRows.map Grid.ofRows
private theorem box36647_14_gram16_left_eq : splitChild? row36647Orientation.signs box36647_14_gram16_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram16_left := by decide +kernel

private def box36647_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram16_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram16_right : Option (Grid 11) := box36647_14_gram16_rightRows.map Grid.ofRows
private theorem box36647_14_gram16_right_eq : splitChild? row36647Orientation.signs box36647_14_gram16_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram16_right := by decide +kernel

private def box36647_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram16_left.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495646154))).map Grid.toRows)
private def box36647_14_gram17_run0 : Option (Grid 11) := box36647_14_gram17_run0Rows.map Grid.ofRows
private theorem box36647_14_gram17_run0_eq : (box36647_14_gram16_left.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495646154)) = box36647_14_gram17_run0 := by decide +kernel

private def box36647_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram17_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6))).map Grid.toRows)
private def box36647_14_gram17_run8 : Option (Grid 11) := box36647_14_gram17_run8Rows.map Grid.ofRows
private theorem box36647_14_gram17_run8_eq : (box36647_14_gram17_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6)) = box36647_14_gram17_run8 := by decide +kernel

private def box36647_14_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram17_run8.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a9649864865492547254))).map Grid.toRows)
private def box36647_14_gram17_run16 : Option (Grid 11) := box36647_14_gram17_run16Rows.map Grid.ofRows
private theorem box36647_14_gram17_run16_eq : (box36647_14_gram17_run8.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1904182a9a984a9649864865492547254)) = box36647_14_gram17_run16 := by decide +kernel

private def box36647_14_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram17_run16.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1))).map Grid.toRows)
private def box36647_14_gram17_run24 : Option (Grid 11) := box36647_14_gram17_run24Rows.map Grid.ofRows
private theorem box36647_14_gram17_run24_eq : (box36647_14_gram17_run16.bind (run row36647Orientation.signs 8 0x721072547154708374928092874290a1)) = box36647_14_gram17_run24 := by decide +kernel

private theorem box36647_14_gram17_run : box36647_14_gram16_left.bind (run row36647Orientation.signs 32 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495646154) = box36647_14_gram17_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495646154 box36647_14_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6 box36647_14_gram17_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x721072547154708374928092874290a1904182a9a984a9649864865492547254 box36647_14_gram17_run16_eq (box36647_14_gram17_run24_eq)))

def box36647_14_gram17 : Tree 11 := .close 32 0x721072547154708374928092874290a1904182a9a984a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495646154
private theorem box36647_14_gram17_checked : box36647_14_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram17_run (by decide +kernel)

private def box36647_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram16_right.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a062605240515021a46592654265216586a495646154))).map Grid.toRows)
private def box36647_14_gram18_run0 : Option (Grid 11) := box36647_14_gram18_run0Rows.map Grid.ofRows
private theorem box36647_14_gram18_run0_eq : (box36647_14_gram16_right.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a062605240515021a46592654265216586a495646154)) = box36647_14_gram18_run0 := by decide +kernel

private def box36647_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram18_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a06260524051))).map Grid.toRows)
private def box36647_14_gram18_run8 : Option (Grid 11) := box36647_14_gram18_run8Rows.map Grid.ofRows
private theorem box36647_14_gram18_run8_eq : (box36647_14_gram18_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a06260524051)) = box36647_14_gram18_run8 := by decide +kernel

private def box36647_14_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram18_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964))).map Grid.toRows)
private def box36647_14_gram18_run16 : Option (Grid 11) := box36647_14_gram18_run16Rows.map Grid.ofRows
private theorem box36647_14_gram18_run16_eq : (box36647_14_gram18_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964)) = box36647_14_gram18_run16 := by decide +kernel

private def box36647_14_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram18_run16.bind (run row36647Orientation.signs 4 0x7210725471547083))).map Grid.toRows)
private def box36647_14_gram18_run24 : Option (Grid 11) := box36647_14_gram18_run24Rows.map Grid.ofRows
private theorem box36647_14_gram18_run24_eq : (box36647_14_gram18_run16.bind (run row36647Orientation.signs 4 0x7210725471547083)) = box36647_14_gram18_run24 := by decide +kernel

private theorem box36647_14_gram18_run : box36647_14_gram16_right.bind (run row36647Orientation.signs 28 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a062605240515021a46592654265216586a495646154) = box36647_14_gram18_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a062605240515021a46592654265216586a495646154 box36647_14_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a06260524051 box36647_14_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x7210725471547083749280929842874290a1904182a9a964 box36647_14_gram18_run16_eq (box36647_14_gram18_run24_eq)))

def box36647_14_gram18 : Tree 11 := .close 28 0x7210725471547083749280929842874290a1904182a9a96498649254725491547492a062605240515021a46592654265216586a495646154
private theorem box36647_14_gram18_checked : box36647_14_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram18_run (by decide +kernel)

def box36647_14_gram16 : Tree 11 := .split 3 0x7495a4659564 4 6 (-188337404563329) box36647_14_gram17 box36647_14_gram18
private theorem box36647_14_gram16_checked : box36647_14_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram16_run box36647_14_gram16_left_eq box36647_14_gram16_right_eq box36647_14_gram17_checked box36647_14_gram18_checked

private def box36647_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram15_right.bind (run row36647Orientation.signs 5 0x92547495a46542659564))).map Grid.toRows)
private def box36647_14_gram19_run0 : Option (Grid 11) := box36647_14_gram19_run0Rows.map Grid.ofRows
private theorem box36647_14_gram19_run0_eq : (box36647_14_gram15_right.bind (run row36647Orientation.signs 5 0x92547495a46542659564)) = box36647_14_gram19_run0 := by decide +kernel

private theorem box36647_14_gram19_run : box36647_14_gram15_right.bind (run row36647Orientation.signs 5 0x92547495a46542659564) = box36647_14_gram19_run0 :=
  box36647_14_gram19_run0_eq

private def box36647_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram19_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram19_left : Option (Grid 11) := box36647_14_gram19_leftRows.map Grid.ofRows
private theorem box36647_14_gram19_left_eq : splitChild? row36647Orientation.signs box36647_14_gram19_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram19_left := by decide +kernel

private def box36647_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram19_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram19_right : Option (Grid 11) := box36647_14_gram19_rightRows.map Grid.ofRows
private theorem box36647_14_gram19_right_eq : splitChild? row36647Orientation.signs box36647_14_gram19_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram19_right := by decide +kernel

private def box36647_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram19_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a46592654265216586a486949564725461547492))).map Grid.toRows)
private def box36647_14_gram20_run0 : Option (Grid 11) := box36647_14_gram20_run0Rows.map Grid.ofRows
private theorem box36647_14_gram20_run0_eq : (box36647_14_gram19_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a46592654265216586a486949564725461547492)) = box36647_14_gram20_run0 := by decide +kernel

private def box36647_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram20_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a4659265))).map Grid.toRows)
private def box36647_14_gram20_run8 : Option (Grid 11) := box36647_14_gram20_run8Rows.map Grid.ofRows
private theorem box36647_14_gram20_run8_eq : (box36647_14_gram20_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a4659265)) = box36647_14_gram20_run8 := by decide +kernel

private def box36647_14_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram20_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498648654925472549154))).map Grid.toRows)
private def box36647_14_gram20_run16 : Option (Grid 11) := box36647_14_gram20_run16Rows.map Grid.ofRows
private theorem box36647_14_gram20_run16_eq : (box36647_14_gram20_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1904182a9a96498648654925472549154)) = box36647_14_gram20_run16 := by decide +kernel

private def box36647_14_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram20_run16.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1))).map Grid.toRows)
private def box36647_14_gram20_run24 : Option (Grid 11) := box36647_14_gram20_run24Rows.map Grid.ofRows
private theorem box36647_14_gram20_run24_eq : (box36647_14_gram20_run16.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a1)) = box36647_14_gram20_run24 := by decide +kernel

private def box36647_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram20_run24.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_14_gram20_run32 : Option (Grid 11) := box36647_14_gram20_run32Rows.map Grid.ofRows
private theorem box36647_14_gram20_run32_eq : (box36647_14_gram20_run24.bind (run row36647Orientation.signs 1 0x7210)) = box36647_14_gram20_run32 := by decide +kernel

private theorem box36647_14_gram20_run : box36647_14_gram19_left.bind (run row36647Orientation.signs 33 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a46592654265216586a486949564725461547492) = box36647_14_gram20_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a46592654265216586a486949564725461547492 box36647_14_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a4659265 box36647_14_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x7210725471547083749280929842874290a1904182a9a96498648654925472549154 box36647_14_gram20_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x7210725471547083749280929842874290a1 box36647_14_gram20_run24_eq (box36647_14_gram20_run32_eq))))

def box36647_14_gram20 : Tree 11 := .close 33 0x7210725471547083749280929842874290a1904182a9a964986486549254725491547492a06260524051502185a6a46592654265216586a486949564725461547492
private theorem box36647_14_gram20_checked : box36647_14_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram20_run (by decide +kernel)

private def box36647_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram19_right.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021a46592654265a165216586a495646154))).map Grid.toRows)
private def box36647_14_gram21_run0 : Option (Grid 11) := box36647_14_gram21_run0Rows.map Grid.ofRows
private theorem box36647_14_gram21_run0_eq : (box36647_14_gram19_right.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021a46592654265a165216586a495646154)) = box36647_14_gram21_run0 := by decide +kernel

private def box36647_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram21_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021))).map Grid.toRows)
private def box36647_14_gram21_run8 : Option (Grid 11) := box36647_14_gram21_run8Rows.map Grid.ofRows
private theorem box36647_14_gram21_run8_eq : (box36647_14_gram21_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021)) = box36647_14_gram21_run8 := by decide +kernel

private def box36647_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram21_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a9649864))).map Grid.toRows)
private def box36647_14_gram21_run16 : Option (Grid 11) := box36647_14_gram21_run16Rows.map Grid.ofRows
private theorem box36647_14_gram21_run16_eq : (box36647_14_gram21_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a9649864)) = box36647_14_gram21_run16 := by decide +kernel

private def box36647_14_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram21_run16.bind (run row36647Orientation.signs 5 0x72107254715470838792))).map Grid.toRows)
private def box36647_14_gram21_run24 : Option (Grid 11) := box36647_14_gram21_run24Rows.map Grid.ofRows
private theorem box36647_14_gram21_run24_eq : (box36647_14_gram21_run16.bind (run row36647Orientation.signs 5 0x72107254715470838792)) = box36647_14_gram21_run24 := by decide +kernel

private theorem box36647_14_gram21_run : box36647_14_gram19_right.bind (run row36647Orientation.signs 29 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021a46592654265a165216586a495646154) = box36647_14_gram21_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021a46592654265a165216586a495646154 box36647_14_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021 box36647_14_gram21_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547083879274928092984290a1904182a9a9649864 box36647_14_gram21_run16_eq (box36647_14_gram21_run24_eq)))

def box36647_14_gram21 : Tree 11 := .close 29 0x7210725471547083879274928092984290a1904182a9a96498649254725491547492a062605240515021a46592654265a165216586a495646154
private theorem box36647_14_gram21_checked : box36647_14_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram21_run (by decide +kernel)

def box36647_14_gram19 : Tree 11 := .split 5 0x92547495a46542659564 4 6 (-188337404563329) box36647_14_gram20 box36647_14_gram21
private theorem box36647_14_gram19_checked : box36647_14_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram19_run box36647_14_gram19_left_eq box36647_14_gram19_right_eq box36647_14_gram20_checked box36647_14_gram21_checked

def box36647_14_gram15 : Tree 11 := .split 0 0x0 4 5 (40397740279893) box36647_14_gram16 box36647_14_gram19
private theorem box36647_14_gram15_checked : box36647_14_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram15_run box36647_14_gram15_left_eq box36647_14_gram15_right_eq box36647_14_gram16_checked box36647_14_gram19_checked

private def box36647_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram14_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6749586a49254a4654265956491646154))).map Grid.toRows)
private def box36647_14_gram22_run0 : Option (Grid 11) := box36647_14_gram22_run0Rows.map Grid.ofRows
private theorem box36647_14_gram22_run0_eq : (box36647_14_gram14_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6749586a49254a4654265956491646154)) = box36647_14_gram22_run0 := by decide +kernel

private def box36647_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6))).map Grid.toRows)
private def box36647_14_gram22_run8 : Option (Grid 11) := box36647_14_gram22_run8Rows.map Grid.ofRows
private theorem box36647_14_gram22_run8_eq : (box36647_14_gram22_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6)) = box36647_14_gram22_run8 := by decide +kernel

private def box36647_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_run8.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_14_gram22_run16 : Option (Grid 11) := box36647_14_gram22_run16Rows.map Grid.ofRows
private theorem box36647_14_gram22_run16_eq : (box36647_14_gram22_run8.bind (run row36647Orientation.signs 8 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254)) = box36647_14_gram22_run16 := by decide +kernel

private def box36647_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_run16.bind (run row36647Orientation.signs 8 0x74967654769274967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_14_gram22_run24 : Option (Grid 11) := box36647_14_gram22_run24Rows.map Grid.ofRows
private theorem box36647_14_gram22_run24_eq : (box36647_14_gram22_run16.bind (run row36647Orientation.signs 8 0x74967654769274967654725476927496765472547692749676547254)) = box36647_14_gram22_run24 := by decide +kernel

private def box36647_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_run24.bind (run row36647Orientation.signs 6 0x749676547692749676547254))).map Grid.toRows)
private def box36647_14_gram22_run32 : Option (Grid 11) := box36647_14_gram22_run32Rows.map Grid.ofRows
private theorem box36647_14_gram22_run32_eq : (box36647_14_gram22_run24.bind (run row36647Orientation.signs 6 0x749676547692749676547254)) = box36647_14_gram22_run32 := by decide +kernel

private theorem box36647_14_gram22_run : box36647_14_gram14_right.bind (run row36647Orientation.signs 38 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6749586a49254a4654265956491646154) = box36647_14_gram22_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6749586a49254a4654265956491646154 box36647_14_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6 box36647_14_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254 box36647_14_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x74967654769274967654725476927496765472547692749676547254 box36647_14_gram22_run24_eq (box36647_14_gram22_run32_eq))))

private def box36647_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram22_run32 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram22_left : Option (Grid 11) := box36647_14_gram22_leftRows.map Grid.ofRows
private theorem box36647_14_gram22_left_eq : splitChild? row36647Orientation.signs box36647_14_gram22_run32 0 0 4 5 (40397740279893) false = box36647_14_gram22_left := by decide +kernel

private def box36647_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram22_run32 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram22_right : Option (Grid 11) := box36647_14_gram22_rightRows.map Grid.ofRows
private theorem box36647_14_gram22_right_eq : splitChild? row36647Orientation.signs box36647_14_gram22_run32 0 0 4 5 (40397740279893) true = box36647_14_gram22_right := by decide +kernel

private def box36647_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_left.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a0626052605140515021a4654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram23_run0 : Option (Grid 11) := box36647_14_gram23_run0Rows.map Grid.ofRows
private theorem box36647_14_gram23_run0_eq : (box36647_14_gram22_left.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a0626052605140515021a4654265a165216595646154)) = box36647_14_gram23_run0 := by decide +kernel

private def box36647_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_run0.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a06260526051))).map Grid.toRows)
private def box36647_14_gram23_run8 : Option (Grid 11) := box36647_14_gram23_run8Rows.map Grid.ofRows
private theorem box36647_14_gram23_run8_eq : (box36647_14_gram23_run0.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a06260526051)) = box36647_14_gram23_run8 := by decide +kernel

private def box36647_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_run8.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a99864725474929041))).map Grid.toRows)
private def box36647_14_gram23_run16 : Option (Grid 11) := box36647_14_gram23_run16Rows.map Grid.ofRows
private theorem box36647_14_gram23_run16_eq : (box36647_14_gram23_run8.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a99864725474929041)) = box36647_14_gram23_run16 := by decide +kernel

private def box36647_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_run16.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a7657254749276547254))).map Grid.toRows)
private def box36647_14_gram23_run24 : Option (Grid 11) := box36647_14_gram23_run24Rows.map Grid.ofRows
private theorem box36647_14_gram23_run24_eq : (box36647_14_gram23_run16.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a7657254749276547254)) = box36647_14_gram23_run24 := by decide +kernel

private def box36647_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_run24.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a76576547254715470838273))).map Grid.toRows)
private def box36647_14_gram23_run32 : Option (Grid 11) := box36647_14_gram23_run32Rows.map Grid.ofRows
private theorem box36647_14_gram23_run32_eq : (box36647_14_gram23_run24.bind (run row36647Orientation.signs 8 0x71547083827376927492874270a13270a76576547254715470838273)) = box36647_14_gram23_run32 := by decide +kernel

private def box36647_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_run32.bind (run row36647Orientation.signs 6 0x715470838273769274928742))).map Grid.toRows)
private def box36647_14_gram23_run40 : Option (Grid 11) := box36647_14_gram23_run40Rows.map Grid.ofRows
private theorem box36647_14_gram23_run40_eq : (box36647_14_gram23_run32.bind (run row36647Orientation.signs 6 0x715470838273769274928742)) = box36647_14_gram23_run40 := by decide +kernel

private theorem box36647_14_gram23_run : box36647_14_gram22_left.bind (run row36647Orientation.signs 46 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a0626052605140515021a4654265a165216595646154) = box36647_14_gram23_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a0626052605140515021a4654265a165216595646154 box36647_14_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a06260526051 box36647_14_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a99864725474929041 box36647_14_gram23_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a7657254749276547254 box36647_14_gram23_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x71547083827376927492874270a13270a76576547254715470838273 box36647_14_gram23_run32_eq (box36647_14_gram23_run40_eq)))))

private def box36647_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram23_run40 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram23_left : Option (Grid 11) := box36647_14_gram23_leftRows.map Grid.ofRows
private theorem box36647_14_gram23_left_eq : splitChild? row36647Orientation.signs box36647_14_gram23_run40 0 0 4 6 (-163680793849423) false = box36647_14_gram23_left := by decide +kernel

private def box36647_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram23_run40 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram23_right : Option (Grid 11) := box36647_14_gram23_rightRows.map Grid.ofRows
private theorem box36647_14_gram23_right_eq : splitChild? row36647Orientation.signs box36647_14_gram23_run40 0 0 4 6 (-163680793849423) true = box36647_14_gram23_right := by decide +kernel

private def box36647_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_left.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a964986495647654615482738073874270a13270))).map Grid.toRows)
private def box36647_14_gram24_run0 : Option (Grid 11) := box36647_14_gram24_run0Rows.map Grid.ofRows
private theorem box36647_14_gram24_run0_eq : (box36647_14_gram23_left.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a964986495647654615482738073874270a13270)) = box36647_14_gram24_run0 := by decide +kernel

private def box36647_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram24_run0.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a9649864))).map Grid.toRows)
private def box36647_14_gram24_run8 : Option (Grid 11) := box36647_14_gram24_run8Rows.map Grid.ofRows
private theorem box36647_14_gram24_run8_eq : (box36647_14_gram24_run0.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a9649864)) = box36647_14_gram24_run8 := by decide +kernel

private def box36647_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram24_run8.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496))).map Grid.toRows)
private def box36647_14_gram24_run16 : Option (Grid 11) := box36647_14_gram24_run16Rows.map Grid.ofRows
private theorem box36647_14_gram24_run16_eq : (box36647_14_gram24_run8.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496)) = box36647_14_gram24_run16 := by decide +kernel

private def box36647_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram24_run16.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a06260528742))).map Grid.toRows)
private def box36647_14_gram24_run24 : Option (Grid 11) := box36647_14_gram24_run24Rows.map Grid.ofRows
private theorem box36647_14_gram24_run24_eq : (box36647_14_gram24_run16.bind (run row36647Orientation.signs 8 0x7280873082a980a9a098a9649864925470838073a06260528742)) = box36647_14_gram24_run24 := by decide +kernel

private def box36647_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram24_run24.bind (run row36647Orientation.signs 5 0x7280873082a980a9a098))).map Grid.toRows)
private def box36647_14_gram24_run32 : Option (Grid 11) := box36647_14_gram24_run32Rows.map Grid.ofRows
private theorem box36647_14_gram24_run32_eq : (box36647_14_gram24_run24.bind (run row36647Orientation.signs 5 0x7280873082a980a9a098)) = box36647_14_gram24_run32 := by decide +kernel

private theorem box36647_14_gram24_run : box36647_14_gram23_left.bind (run row36647Orientation.signs 37 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a964986495647654615482738073874270a13270) = box36647_14_gram24_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a964986495647654615482738073874270a13270 box36647_14_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a9649864 box36647_14_gram24_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496 box36647_14_gram24_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7280873082a980a9a098a9649864925470838073a06260528742 box36647_14_gram24_run24_eq (box36647_14_gram24_run32_eq))))

def box36647_14_gram24 : Tree 11 := .close 37 0x7280873082a980a9a098a9649864925470838073a0626052874290a170a160a150a182a980a9a0987496a765a4654265a16586a48694a964986495647654615482738073874270a13270
private theorem box36647_14_gram24_checked : box36647_14_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram24_run (by decide +kernel)

private def box36647_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram23_right.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a9649864926491647654615482738073874270a13270))).map Grid.toRows)
private def box36647_14_gram25_run0 : Option (Grid 11) := box36647_14_gram25_run0Rows.map Grid.ofRows
private theorem box36647_14_gram25_run0_eq : (box36647_14_gram23_right.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a9649864926491647654615482738073874270a13270)) = box36647_14_gram25_run0 := by decide +kernel

private def box36647_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram25_run0.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a96498649264))).map Grid.toRows)
private def box36647_14_gram25_run8 : Option (Grid 11) := box36647_14_gram25_run8Rows.map Grid.ofRows
private theorem box36647_14_gram25_run8_eq : (box36647_14_gram25_run0.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a96498649264)) = box36647_14_gram25_run8 := by decide +kernel

private def box36647_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram25_run8.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a098))).map Grid.toRows)
private def box36647_14_gram25_run16 : Option (Grid 11) := box36647_14_gram25_run16Rows.map Grid.ofRows
private theorem box36647_14_gram25_run16_eq : (box36647_14_gram25_run8.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a098)) = box36647_14_gram25_run16 := by decide +kernel

private def box36647_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram25_run16.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842))).map Grid.toRows)
private def box36647_14_gram25_run24 : Option (Grid 11) := box36647_14_gram25_run24Rows.map Grid.ofRows
private theorem box36647_14_gram25_run24_eq : (box36647_14_gram25_run16.bind (run row36647Orientation.signs 8 0xa098908686a4a96480738092a06260529842)) = box36647_14_gram25_run24 := by decide +kernel

private def box36647_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram25_run24.bind (run row36647Orientation.signs 1 0xa098))).map Grid.toRows)
private def box36647_14_gram25_run32 : Option (Grid 11) := box36647_14_gram25_run32Rows.map Grid.ofRows
private theorem box36647_14_gram25_run32_eq : (box36647_14_gram25_run24.bind (run row36647Orientation.signs 1 0xa098)) = box36647_14_gram25_run32 := by decide +kernel

private theorem box36647_14_gram25_run : box36647_14_gram23_right.bind (run row36647Orientation.signs 33 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a9649864926491647654615482738073874270a13270) = box36647_14_gram25_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a9649864926491647654615482738073874270a13270 box36647_14_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a96498649264 box36647_14_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a098 box36647_14_gram25_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa098908686a4a96480738092a06260529842 box36647_14_gram25_run24_eq (box36647_14_gram25_run32_eq))))

def box36647_14_gram25 : Tree 11 := .close 33 0xa098908686a4a96480738092a06260529842874290a170a160a150a1904182a9a0987496a765a4654265a165a9649864926491647654615482738073874270a13270
private theorem box36647_14_gram25_checked : box36647_14_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram25_run (by decide +kernel)

def box36647_14_gram23 : Tree 11 := .split 46 0x71547083827376927492874270a13270a765765472547154708382737492874270a1a76572547492765472547154749282a980a9986472547492904186a4a964925472549154a0626052605140515021a4654265a165216595646154 4 6 (-163680793849423) box36647_14_gram24 box36647_14_gram25
private theorem box36647_14_gram23_checked : box36647_14_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram23_run box36647_14_gram23_left_eq box36647_14_gram23_right_eq box36647_14_gram24_checked box36647_14_gram25_checked

private def box36647_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram22_right.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_14_gram26_run0 : Option (Grid 11) := box36647_14_gram26_run0Rows.map Grid.ofRows
private theorem box36647_14_gram26_run0_eq : (box36647_14_gram22_right.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251)) = box36647_14_gram26_run0 := by decide +kernel

private def box36647_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram26_run0.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a465))).map Grid.toRows)
private def box36647_14_gram26_run8 : Option (Grid 11) := box36647_14_gram26_run8Rows.map Grid.ofRows
private theorem box36647_14_gram26_run8_eq : (box36647_14_gram26_run0.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a465)) = box36647_14_gram26_run8 := by decide +kernel

private def box36647_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram26_run8.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a9649254))).map Grid.toRows)
private def box36647_14_gram26_run16 : Option (Grid 11) := box36647_14_gram26_run16Rows.map Grid.ofRows
private theorem box36647_14_gram26_run16_eq : (box36647_14_gram26_run8.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a9649254)) = box36647_14_gram26_run16 := by decide +kernel

private def box36647_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram26_run16.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062))).map Grid.toRows)
private def box36647_14_gram26_run24 : Option (Grid 11) := box36647_14_gram26_run24Rows.map Grid.ofRows
private theorem box36647_14_gram26_run24_eq : (box36647_14_gram26_run16.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062)) = box36647_14_gram26_run24 := by decide +kernel

private def box36647_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram26_run24.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a7514051))).map Grid.toRows)
private def box36647_14_gram26_run32 : Option (Grid 11) := box36647_14_gram26_run32Rows.map Grid.ofRows
private theorem box36647_14_gram26_run32_eq : (box36647_14_gram26_run24.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0629842874290a170a160a1a7514051)) = box36647_14_gram26_run32 := by decide +kernel

private def box36647_14_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram26_run32.bind (run row36647Orientation.signs 6 0x804181a080a940a8a0988073))).map Grid.toRows)
private def box36647_14_gram26_run40 : Option (Grid 11) := box36647_14_gram26_run40Rows.map Grid.ofRows
private theorem box36647_14_gram26_run40_eq : (box36647_14_gram26_run32.bind (run row36647Orientation.signs 6 0x804181a080a940a8a0988073)) = box36647_14_gram26_run40 := by decide +kernel

private theorem box36647_14_gram26_run : box36647_14_gram22_right.bind (run row36647Orientation.signs 46 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251) = box36647_14_gram26_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251 box36647_14_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a465 box36647_14_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a9649254 box36647_14_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062 box36647_14_gram26_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x804181a080a940a8a0988073a0629842874290a170a160a1a7514051 box36647_14_gram26_run32_eq (box36647_14_gram26_run40_eq)))))

def box36647_14_gram26 : Tree 11 := .close 46 0x804181a080a940a8a0988073a0629842874290a170a160a1a751405182a980a9a7657654725471547492a062984290a160a150a1904182a9a964925472547492a0626052605140515021a4654265a165216595649254725461544251
private theorem box36647_14_gram26_checked : box36647_14_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram26_run (by decide +kernel)

def box36647_14_gram22 : Tree 11 := .split 38 0x7496765476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547496986476547692749282a6749586a49254a4654265956491646154 4 5 (40397740279893) box36647_14_gram23 box36647_14_gram26
private theorem box36647_14_gram22_checked : box36647_14_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram22_run box36647_14_gram22_left_eq box36647_14_gram22_right_eq box36647_14_gram23_checked box36647_14_gram26_checked

def box36647_14_gram14 : Tree 11 := .split 10 0x65a2a265915465a2a452a2654265956465a24251 4 6 (-176009099206376) box36647_14_gram15 box36647_14_gram22
private theorem box36647_14_gram14_checked : box36647_14_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram14_run box36647_14_gram14_left_eq box36647_14_gram14_right_eq box36647_14_gram15_checked box36647_14_gram22_checked

def box36647_14_gram6 : Tree 11 := .split 16 0xa26565a2a265426565a2a265216565a221a6a2656194915465a261a5a2659564 4 5 (28069434922940) box36647_14_gram7 box36647_14_gram14
theorem box36647_14_gram6_checked : box36647_14_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram6_run box36647_14_gram6_left_eq box36647_14_gram6_right_eq box36647_14_gram7_checked box36647_14_gram14_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
