module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_15_gram6_run0 : Option (Grid 11) := box36647_15_gram6_run0Rows.map Grid.ofRows
private theorem box36647_15_gram6_run0_eq : (box36647_15_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_15_gram6_run0 := by decide +kernel

private def box36647_15_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram6_run0.bind (run row36647Orientation.signs 6 0xa26565a2a26565a2a26565a2))).map Grid.toRows)
private def box36647_15_gram6_run8 : Option (Grid 11) := box36647_15_gram6_run8Rows.map Grid.ofRows
private theorem box36647_15_gram6_run8_eq : (box36647_15_gram6_run0.bind (run row36647Orientation.signs 6 0xa26565a2a26565a2a26565a2)) = box36647_15_gram6_run8 := by decide +kernel

private theorem box36647_15_gram6_run : box36647_15_gram5_left.bind (run row36647Orientation.signs 14 0xa26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564) = box36647_15_gram6_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564 box36647_15_gram6_run0_eq (box36647_15_gram6_run8_eq)

private def box36647_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram6_run8 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram6_left : Option (Grid 11) := box36647_15_gram6_leftRows.map Grid.ofRows
private theorem box36647_15_gram6_left_eq : splitChild? row36647Orientation.signs box36647_15_gram6_run8 0 0 4 5 (29194608781758) false = box36647_15_gram6_left := by decide +kernel

private def box36647_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram6_run8 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram6_right : Option (Grid 11) := box36647_15_gram6_rightRows.map Grid.ofRows
private theorem box36647_15_gram6_right_eq : splitChild? row36647Orientation.signs box36647_15_gram6_run8 0 0 4 5 (29194608781758) true = box36647_15_gram6_right := by decide +kernel

private def box36647_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram6_left.bind (run row36647Orientation.signs 8 0x65a2a265915465a2a45242a6a265426565a2a4517451))).map Grid.toRows)
private def box36647_15_gram7_run0 : Option (Grid 11) := box36647_15_gram7_run0Rows.map Grid.ofRows
private theorem box36647_15_gram7_run0_eq : (box36647_15_gram6_left.bind (run row36647Orientation.signs 8 0x65a2a265915465a2a45242a6a265426565a2a4517451)) = box36647_15_gram7_run0 := by decide +kernel

private def box36647_15_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram7_run0.bind (run row36647Orientation.signs 3 0x65a2a2659154))).map Grid.toRows)
private def box36647_15_gram7_run8 : Option (Grid 11) := box36647_15_gram7_run8Rows.map Grid.ofRows
private theorem box36647_15_gram7_run8_eq : (box36647_15_gram7_run0.bind (run row36647Orientation.signs 3 0x65a2a2659154)) = box36647_15_gram7_run8 := by decide +kernel

private theorem box36647_15_gram7_run : box36647_15_gram6_left.bind (run row36647Orientation.signs 11 0x65a2a265915465a2a45242a6a265426565a2a4517451) = box36647_15_gram7_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65a2a265915465a2a45242a6a265426565a2a4517451 box36647_15_gram7_run0_eq (box36647_15_gram7_run8_eq)

private def box36647_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram7_run8 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram7_left : Option (Grid 11) := box36647_15_gram7_leftRows.map Grid.ofRows
private theorem box36647_15_gram7_left_eq : splitChild? row36647Orientation.signs box36647_15_gram7_run8 0 0 4 6 (-176538294099918) false = box36647_15_gram7_left := by decide +kernel

private def box36647_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram7_run8 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram7_right : Option (Grid 11) := box36647_15_gram7_rightRows.map Grid.ofRows
private theorem box36647_15_gram7_right_eq : splitChild? row36647Orientation.signs box36647_15_gram7_run8 0 0 4 6 (-176538294099918) true = box36647_15_gram7_right := by decide +kernel

private def box36647_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram7_left.bind (run row36647Orientation.signs 5 0x86a4a964a46586946194))).map Grid.toRows)
private def box36647_15_gram8_run0 : Option (Grid 11) := box36647_15_gram8_run0Rows.map Grid.ofRows
private theorem box36647_15_gram8_run0_eq : (box36647_15_gram7_left.bind (run row36647Orientation.signs 5 0x86a4a964a46586946194)) = box36647_15_gram8_run0 := by decide +kernel

private theorem box36647_15_gram8_run : box36647_15_gram7_left.bind (run row36647Orientation.signs 5 0x86a4a964a46586946194) = box36647_15_gram8_run0 :=
  box36647_15_gram8_run0_eq

private def box36647_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram8_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram8_left : Option (Grid 11) := box36647_15_gram8_leftRows.map Grid.ofRows
private theorem box36647_15_gram8_left_eq : splitChild? row36647Orientation.signs box36647_15_gram8_run0 0 0 4 5 (16915968338578) false = box36647_15_gram8_left := by decide +kernel

private def box36647_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram8_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram8_right : Option (Grid 11) := box36647_15_gram8_rightRows.map Grid.ofRows
private theorem box36647_15_gram8_right_eq : splitChild? row36647Orientation.signs box36647_15_gram8_run0 0 0 4 5 (16915968338578) true = box36647_15_gram8_right := by decide +kernel

private def box36647_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram8_left.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6a9849864725491544052a961405150217495a4654265a1652165956461549541))).map Grid.toRows)
private def box36647_15_gram9_run0 : Option (Grid 11) := box36647_15_gram9_run0Rows.map Grid.ofRows
private theorem box36647_15_gram9_run0_eq : (box36647_15_gram8_left.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6a9849864725491544052a961405150217495a4654265a1652165956461549541)) = box36647_15_gram9_run0 := by decide +kernel

private def box36647_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram9_run0.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6a9849864725491544052a96140515021))).map Grid.toRows)
private def box36647_15_gram9_run8 : Option (Grid 11) := box36647_15_gram9_run8Rows.map Grid.ofRows
private theorem box36647_15_gram9_run8_eq : (box36647_15_gram9_run0.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6a9849864725491544052a96140515021)) = box36647_15_gram9_run8 := by decide +kernel

private def box36647_15_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram9_run8.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6))).map Grid.toRows)
private def box36647_15_gram9_run16 : Option (Grid 11) := box36647_15_gram9_run16Rows.map Grid.ofRows
private theorem box36647_15_gram9_run16_eq : (box36647_15_gram9_run8.bind (run row36647Orientation.signs 8 0x52105097708380738792809270929842904182a992a6)) = box36647_15_gram9_run16 := by decide +kernel

private def box36647_15_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram9_run16.bind (run row36647Orientation.signs 3 0x521050977083))).map Grid.toRows)
private def box36647_15_gram9_run24 : Option (Grid 11) := box36647_15_gram9_run24Rows.map Grid.ofRows
private theorem box36647_15_gram9_run24_eq : (box36647_15_gram9_run16.bind (run row36647Orientation.signs 3 0x521050977083)) = box36647_15_gram9_run24 := by decide +kernel

private theorem box36647_15_gram9_run : box36647_15_gram8_left.bind (run row36647Orientation.signs 27 0x52105097708380738792809270929842904182a992a6a9849864725491544052a961405150217495a4654265a1652165956461549541) = box36647_15_gram9_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x52105097708380738792809270929842904182a992a6a9849864725491544052a961405150217495a4654265a1652165956461549541 box36647_15_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x52105097708380738792809270929842904182a992a6a9849864725491544052a96140515021 box36647_15_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x52105097708380738792809270929842904182a992a6 box36647_15_gram9_run16_eq (box36647_15_gram9_run24_eq)))

def box36647_15_gram9 : Tree 11 := .close 27 0x52105097708380738792809270929842904182a992a6a9849864725491544052a961405150217495a4654265a1652165956461549541
private theorem box36647_15_gram9_checked : box36647_15_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram9_run (by decide +kernel)

private def box36647_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram8_right.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a0626052405260514051502185a6a4654265216595646154))).map Grid.toRows)
private def box36647_15_gram10_run0 : Option (Grid 11) := box36647_15_gram10_run0Rows.map Grid.ofRows
private theorem box36647_15_gram10_run0_eq : (box36647_15_gram8_right.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a0626052405260514051502185a6a4654265216595646154)) = box36647_15_gram10_run0 := by decide +kernel

private def box36647_15_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run0.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240526051))).map Grid.toRows)
private def box36647_15_gram10_run8 : Option (Grid 11) := box36647_15_gram10_run8Rows.map Grid.ofRows
private theorem box36647_15_gram10_run8_eq : (box36647_15_gram10_run0.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240526051)) = box36647_15_gram10_run8 := by decide +kernel

private def box36647_15_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run8.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6))).map Grid.toRows)
private def box36647_15_gram10_run16 : Option (Grid 11) := box36647_15_gram10_run16Rows.map Grid.ofRows
private theorem box36647_15_gram10_run16_eq : (box36647_15_gram10_run8.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6)) = box36647_15_gram10_run16 := by decide +kernel

private def box36647_15_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run16.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a6))).map Grid.toRows)
private def box36647_15_gram10_run24 : Option (Grid 11) := box36647_15_gram10_run24Rows.map Grid.ofRows
private theorem box36647_15_gram10_run24_eq : (box36647_15_gram10_run16.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a6)) = box36647_15_gram10_run24 := by decide +kernel

private def box36647_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run24.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a686547254749287423270))).map Grid.toRows)
private def box36647_15_gram10_run32 : Option (Grid 11) := box36647_15_gram10_run32Rows.map Grid.ofRows
private theorem box36647_15_gram10_run32_eq : (box36647_15_gram10_run24.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a686547254749287423270)) = box36647_15_gram10_run32 := by decide +kernel

private def box36647_15_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run32.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a6865472547083))).map Grid.toRows)
private def box36647_15_gram10_run40 : Option (Grid 11) := box36647_15_gram10_run40Rows.map Grid.ofRows
private theorem box36647_15_gram10_run40_eq : (box36647_15_gram10_run32.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a6865472547083)) = box36647_15_gram10_run40 := by decide +kernel

private def box36647_15_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run40.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270))).map Grid.toRows)
private def box36647_15_gram10_run48 : Option (Grid 11) := box36647_15_gram10_run48Rows.map Grid.ofRows
private theorem box36647_15_gram10_run48_eq : (box36647_15_gram10_run40.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270)) = box36647_15_gram10_run48 := by decide +kernel

private def box36647_15_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run48.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a97254708382737492984287423270))).map Grid.toRows)
private def box36647_15_gram10_run56 : Option (Grid 11) := box36647_15_gram10_run56Rows.map Grid.ofRows
private theorem box36647_15_gram10_run56_eq : (box36647_15_gram10_run48.bind (run row36647Orientation.signs 8 0x80a970838273749298428742327080a97254708382737492984287423270)) = box36647_15_gram10_run56 := by decide +kernel

private def box36647_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_run56.bind (run row36647Orientation.signs 7 0x80a9708382737492984287423270))).map Grid.toRows)
private def box36647_15_gram10_run64 : Option (Grid 11) := box36647_15_gram10_run64Rows.map Grid.ofRows
private theorem box36647_15_gram10_run64_eq : (box36647_15_gram10_run56.bind (run row36647Orientation.signs 7 0x80a9708382737492984287423270)) = box36647_15_gram10_run64 := by decide +kernel

private theorem box36647_15_gram10_run : box36647_15_gram8_right.bind (run row36647Orientation.signs 71 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a0626052405260514051502185a6a4654265216595646154) = box36647_15_gram10_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a0626052405260514051502185a6a4654265216595646154 box36647_15_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a062605240526051 box36647_15_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6 box36647_15_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a6 box36647_15_gram10_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a686547254749287423270 box36647_15_gram10_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a6865472547083 box36647_15_gram10_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270 box36647_15_gram10_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x80a970838273749298428742327080a97254708382737492984287423270 box36647_15_gram10_run56_eq (box36647_15_gram10_run64_eq))))))))

private def box36647_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram10_run64 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram10_left : Option (Grid 11) := box36647_15_gram10_leftRows.map Grid.ofRows
private theorem box36647_15_gram10_left_eq : splitChild? row36647Orientation.signs box36647_15_gram10_run64 0 0 4 6 (-188816934543098) false = box36647_15_gram10_left := by decide +kernel

private def box36647_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram10_run64 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram10_right : Option (Grid 11) := box36647_15_gram10_rightRows.map Grid.ofRows
private theorem box36647_15_gram10_right_eq : splitChild? row36647Orientation.signs box36647_15_gram10_run64 0 0 4 6 (-188816934543098) true = box36647_15_gram10_right := by decide +kernel

private def box36647_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_left.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a96498649564765461547083827387423270))).map Grid.toRows)
private def box36647_15_gram11_run0 : Option (Grid 11) := box36647_15_gram11_run0Rows.map Grid.ofRows
private theorem box36647_15_gram11_run0_eq : (box36647_15_gram10_left.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a96498649564765461547083827387423270)) = box36647_15_gram11_run0 := by decide +kernel

private def box36647_15_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run0.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a964))).map Grid.toRows)
private def box36647_15_gram11_run8 : Option (Grid 11) := box36647_15_gram11_run8Rows.map Grid.ofRows
private theorem box36647_15_gram11_run8_eq : (box36647_15_gram11_run0.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a964)) = box36647_15_gram11_run8 := by decide +kernel

private def box36647_15_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run8.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a6))).map Grid.toRows)
private def box36647_15_gram11_run16 : Option (Grid 11) := box36647_15_gram11_run16Rows.map Grid.ofRows
private theorem box36647_15_gram11_run16_eq : (box36647_15_gram11_run8.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a6)) = box36647_15_gram11_run16 := by decide +kernel

private def box36647_15_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run16.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a96498648654725491547154))).map Grid.toRows)
private def box36647_15_gram11_run24 : Option (Grid 11) := box36647_15_gram11_run24Rows.map Grid.ofRows
private theorem box36647_15_gram11_run24_eq : (box36647_15_gram11_run16.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a96498648654725491547154)) = box36647_15_gram11_run24 := by decide +kernel

private def box36647_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run24.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a6))).map Grid.toRows)
private def box36647_15_gram11_run32 : Option (Grid 11) := box36647_15_gram11_run32Rows.map Grid.ofRows
private theorem box36647_15_gram11_run32_eq : (box36647_15_gram11_run24.bind (run row36647Orientation.signs 8 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a6)) = box36647_15_gram11_run32 := by decide +kernel

private def box36647_15_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run32.bind (run row36647Orientation.signs 8 0x70657694659495745074708380738792749280929072))).map Grid.toRows)
private def box36647_15_gram11_run40 : Option (Grid 11) := box36647_15_gram11_run40Rows.map Grid.ofRows
private theorem box36647_15_gram11_run40_eq : (box36647_15_gram11_run32.bind (run row36647Orientation.signs 8 0x70657694659495745074708380738792749280929072)) = box36647_15_gram11_run40 := by decide +kernel

private def box36647_15_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram11_run40.bind (run row36647Orientation.signs 3 0x706576946594))).map Grid.toRows)
private def box36647_15_gram11_run48 : Option (Grid 11) := box36647_15_gram11_run48Rows.map Grid.ofRows
private theorem box36647_15_gram11_run48_eq : (box36647_15_gram11_run40.bind (run row36647Orientation.signs 3 0x706576946594)) = box36647_15_gram11_run48 := by decide +kernel

private theorem box36647_15_gram11_run : box36647_15_gram10_left.bind (run row36647Orientation.signs 51 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a96498649564765461547083827387423270) = box36647_15_gram11_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a96498649564765461547083827387423270 box36647_15_gram11_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a964 box36647_15_gram11_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a6 box36647_15_gram11_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a96498648654725491547154 box36647_15_gram11_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a6 box36647_15_gram11_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x70657694659495745074708380738792749280929072 box36647_15_gram11_run40_eq (box36647_15_gram11_run48_eq))))))

def box36647_15_gram11 : Tree 11 := .close 51 0x7065769465949574507470838073879274928092907260726052984274519041712082a992a67694a984a964986486547254915471547083749280728742502180a985a682a69276a46542652165869476946194a96498649564765461547083827387423270
private theorem box36647_15_gram11_checked : box36647_15_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram11_run (by decide +kernel)

private def box36647_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram10_right.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5a4654265216561949564856492649164))).map Grid.toRows)
private def box36647_15_gram12_run0 : Option (Grid 11) := box36647_15_gram12_run0Rows.map Grid.ofRows
private theorem box36647_15_gram12_run0_eq : (box36647_15_gram10_right.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5a4654265216561949564856492649164)) = box36647_15_gram12_run0 := by decide +kernel

private def box36647_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram12_run0.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5))).map Grid.toRows)
private def box36647_15_gram12_run8 : Option (Grid 11) := box36647_15_gram12_run8Rows.map Grid.ofRows
private theorem box36647_15_gram12_run8_eq : (box36647_15_gram12_run0.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5)) = box36647_15_gram12_run8 := by decide +kernel

private def box36647_15_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram12_run8.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083))).map Grid.toRows)
private def box36647_15_gram12_run16 : Option (Grid 11) := box36647_15_gram12_run16Rows.map Grid.ofRows
private theorem box36647_15_gram12_run16_eq : (box36647_15_gram12_run8.bind (run row36647Orientation.signs 8 0x807380929072874290517051712082a950979574a964925471547083)) = box36647_15_gram12_run16 := by decide +kernel

private def box36647_15_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram12_run16.bind (run row36647Orientation.signs 6 0x807380929072874290517051))).map Grid.toRows)
private def box36647_15_gram12_run24 : Option (Grid 11) := box36647_15_gram12_run24Rows.map Grid.ofRows
private theorem box36647_15_gram12_run24_eq : (box36647_15_gram12_run16.bind (run row36647Orientation.signs 6 0x807380929072874290517051)) = box36647_15_gram12_run24 := by decide +kernel

private theorem box36647_15_gram12_run : box36647_15_gram10_right.bind (run row36647Orientation.signs 30 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5a4654265216561949564856492649164) = box36647_15_gram12_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5a4654265216561949564856492649164 box36647_15_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5 box36647_15_gram12_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x807380929072874290517051712082a950979574a964925471547083 box36647_15_gram12_run16_eq (box36647_15_gram12_run24_eq)))

def box36647_15_gram12 : Tree 11 := .close 30 0x807380929072874290517051712082a950979574a964925471547083807374928092984287429041502182a5a4654265216561949564856492649164
private theorem box36647_15_gram12_checked : box36647_15_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram12_run (by decide +kernel)

def box36647_15_gram10 : Tree 11 := .split 71 0x80a970838273749298428742327080a9725470838273749298428742327080a97254708382737492984287423270708382738742327082a68654725470838273749285a68654725474928742327085a68654725470837492874280a985a682a69864865472547492904185a692a6a984a96486549154a0626052405260514051502185a6a4654265216595646154 4 6 (-188816934543098) box36647_15_gram11 box36647_15_gram12
private theorem box36647_15_gram10_checked : box36647_15_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram10_run box36647_15_gram10_left_eq box36647_15_gram10_right_eq box36647_15_gram11_checked box36647_15_gram12_checked

def box36647_15_gram8 : Tree 11 := .split 5 0x86a4a964a46586946194 4 5 (16915968338578) box36647_15_gram9 box36647_15_gram10
private theorem box36647_15_gram8_checked : box36647_15_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram8_run box36647_15_gram8_left_eq box36647_15_gram8_right_eq box36647_15_gram9_checked box36647_15_gram10_checked

private def box36647_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram7_right.bind (run row36647Orientation.signs 8 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051502182a5a46542652165619495648564))).map Grid.toRows)
private def box36647_15_gram13_run0 : Option (Grid 11) := box36647_15_gram13_run0Rows.map Grid.ofRows
private theorem box36647_15_gram13_run0_eq : (box36647_15_gram7_right.bind (run row36647Orientation.signs 8 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051502182a5a46542652165619495648564)) = box36647_15_gram13_run0 := by decide +kernel

private def box36647_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram13_run0.bind (run row36647Orientation.signs 8 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051))).map Grid.toRows)
private def box36647_15_gram13_run8 : Option (Grid 11) := box36647_15_gram13_run8Rows.map Grid.ofRows
private theorem box36647_15_gram13_run8_eq : (box36647_15_gram13_run0.bind (run row36647Orientation.signs 8 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051)) = box36647_15_gram13_run8 := by decide +kernel

private def box36647_15_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram13_run8.bind (run row36647Orientation.signs 8 0x749676547254749676547692749676547254769274967654725474969864))).map Grid.toRows)
private def box36647_15_gram13_run16 : Option (Grid 11) := box36647_15_gram13_run16Rows.map Grid.ofRows
private theorem box36647_15_gram13_run16_eq : (box36647_15_gram13_run8.bind (run row36647Orientation.signs 8 0x749676547254749676547692749676547254769274967654725474969864)) = box36647_15_gram13_run16 := by decide +kernel

private def box36647_15_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram13_run16.bind (run row36647Orientation.signs 7 0x7496765472547496765476927496))).map Grid.toRows)
private def box36647_15_gram13_run24 : Option (Grid 11) := box36647_15_gram13_run24Rows.map Grid.ofRows
private theorem box36647_15_gram13_run24_eq : (box36647_15_gram13_run16.bind (run row36647Orientation.signs 7 0x7496765472547496765476927496)) = box36647_15_gram13_run24 := by decide +kernel

private theorem box36647_15_gram13_run : box36647_15_gram7_right.bind (run row36647Orientation.signs 31 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051502182a5a46542652165619495648564) = box36647_15_gram13_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051502182a5a46542652165619495648564 box36647_15_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051 box36647_15_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x749676547254749676547692749676547254769274967654725474969864 box36647_15_gram13_run16_eq (box36647_15_gram13_run24_eq)))

private def box36647_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram13_run24 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram13_left : Option (Grid 11) := box36647_15_gram13_leftRows.map Grid.ofRows
private theorem box36647_15_gram13_left_eq : splitChild? row36647Orientation.signs box36647_15_gram13_run24 0 0 4 5 (16915968338578) false = box36647_15_gram13_left := by decide +kernel

private def box36647_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram13_run24 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram13_right : Option (Grid 11) := box36647_15_gram13_rightRows.map Grid.ofRows
private theorem box36647_15_gram13_right_eq : splitChild? row36647Orientation.signs box36647_15_gram13_run24 0 0 4 5 (16915968338578) true = box36647_15_gram13_right := by decide +kernel

private def box36647_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram13_left.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a46542652165956485647254915461547054405195415041))).map Grid.toRows)
private def box36647_15_gram14_run0 : Option (Grid 11) := box36647_15_gram14_run0Rows.map Grid.ofRows
private theorem box36647_15_gram14_run0_eq : (box36647_15_gram13_left.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a46542652165956485647254915461547054405195415041)) = box36647_15_gram14_run0 := by decide +kernel

private def box36647_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run0.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a465426521659564))).map Grid.toRows)
private def box36647_15_gram14_run8 : Option (Grid 11) := box36647_15_gram14_run8Rows.map Grid.ofRows
private theorem box36647_15_gram14_run8_eq : (box36647_15_gram14_run0.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a465426521659564)) = box36647_15_gram14_run8 := by decide +kernel

private def box36647_15_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run8.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a06260528742605195419041))).map Grid.toRows)
private def box36647_15_gram14_run16 : Option (Grid 11) := box36647_15_gram14_run16Rows.map Grid.ofRows
private theorem box36647_15_gram14_run16_eq : (box36647_15_gram14_run8.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a06260528742605195419041)) = box36647_15_gram14_run16 := by decide +kernel

private def box36647_15_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run16.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a96492547254))).map Grid.toRows)
private def box36647_15_gram14_run24 : Option (Grid 11) := box36647_15_gram14_run24Rows.map Grid.ofRows
private theorem box36647_15_gram14_run24_eq : (box36647_15_gram14_run16.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a96492547254)) = box36647_15_gram14_run24 := by decide +kernel

private def box36647_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run24.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742))).map Grid.toRows)
private def box36647_15_gram14_run32 : Option (Grid 11) := box36647_15_gram14_run32Rows.map Grid.ofRows
private theorem box36647_15_gram14_run32_eq : (box36647_15_gram14_run24.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742)) = box36647_15_gram14_run32 := by decide +kernel

private def box36647_15_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run32.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a765))).map Grid.toRows)
private def box36647_15_gram14_run40 : Option (Grid 11) := box36647_15_gram14_run40Rows.map Grid.ofRows
private theorem box36647_15_gram14_run40_eq : (box36647_15_gram14_run32.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a765)) = box36647_15_gram14_run40 := by decide +kernel

private def box36647_15_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run40.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a992767692))).map Grid.toRows)
private def box36647_15_gram14_run48 : Option (Grid 11) := box36647_15_gram14_run48Rows.map Grid.ofRows
private theorem box36647_15_gram14_run48_eq : (box36647_15_gram14_run40.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083807376927492874282a980a992767692)) = box36647_15_gram14_run48 := by decide +kernel

private def box36647_15_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram14_run48.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083))).map Grid.toRows)
private def box36647_15_gram14_run56 : Option (Grid 11) := box36647_15_gram14_run56Rows.map Grid.ofRows
private theorem box36647_15_gram14_run56_eq : (box36647_15_gram14_run48.bind (run row36647Orientation.signs 8 0x90729062605192705097927672547083)) = box36647_15_gram14_run56 := by decide +kernel

private theorem box36647_15_gram14_run : box36647_15_gram13_left.bind (run row36647Orientation.signs 64 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a46542652165956485647254915461547054405195415041) = box36647_15_gram14_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a46542652165956485647254915461547054405195415041 box36647_15_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a465426521659564 box36647_15_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a06260528742605195419041 box36647_15_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a96492547254 box36647_15_gram14_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742 box36647_15_gram14_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a765 box36647_15_gram14_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x90729062605192705097927672547083807376927492874282a980a992767692 box36647_15_gram14_run48_eq (box36647_15_gram14_run56_eq)))))))

def box36647_15_gram14 : Tree 11 := .close 64 0x90729062605192705097927672547083807376927492874282a980a9927676927492a0729072a752984282a99276a76576547254708382737692749298428742904182a980a97495a984a9649254725491548273a062605287426051954190415021327082a57495a46542652165956485647254915461547054405195415041
private theorem box36647_15_gram14_checked : box36647_15_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram14_run (by decide +kernel)

private def box36647_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram13_right.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a46542659564765492547254715461547692))).map Grid.toRows)
private def box36647_15_gram15_run0 : Option (Grid 11) := box36647_15_gram15_run0Rows.map Grid.ofRows
private theorem box36647_15_gram15_run0_eq : (box36647_15_gram13_right.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a46542659564765492547254715461547692)) = box36647_15_gram15_run0 := by decide +kernel

private def box36647_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run0.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a465))).map Grid.toRows)
private def box36647_15_gram15_run8 : Option (Grid 11) := box36647_15_gram15_run8Rows.map Grid.ofRows
private theorem box36647_15_gram15_run8_eq : (box36647_15_gram15_run0.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a465)) = box36647_15_gram15_run8 := by decide +kernel

private def box36647_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run8.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a964765492547254))).map Grid.toRows)
private def box36647_15_gram15_run16 : Option (Grid 11) := box36647_15_gram15_run16Rows.map Grid.ofRows
private theorem box36647_15_gram15_run16_eq : (box36647_15_gram15_run8.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a964765492547254)) = box36647_15_gram15_run16 := by decide +kernel

private def box36647_15_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run16.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041))).map Grid.toRows)
private def box36647_15_gram15_run24 : Option (Grid 11) := box36647_15_gram15_run24Rows.map Grid.ofRows
private theorem box36647_15_gram15_run24_eq : (box36647_15_gram15_run16.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041)) = box36647_15_gram15_run24 := by decide +kernel

private def box36647_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run24.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a7547654725470838273749298428742))).map Grid.toRows)
private def box36647_15_gram15_run32 : Option (Grid 11) := box36647_15_gram15_run32Rows.map Grid.ofRows
private theorem box36647_15_gram15_run32_eq : (box36647_15_gram15_run24.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a7547654725470838273749298428742)) = box36647_15_gram15_run32 := by decide +kernel

private def box36647_15_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run32.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765))).map Grid.toRows)
private def box36647_15_gram15_run40 : Option (Grid 11) := box36647_15_gram15_run40Rows.map Grid.ofRows
private theorem box36647_15_gram15_run40_eq : (box36647_15_gram15_run32.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765)) = box36647_15_gram15_run40 := by decide +kernel

private def box36647_15_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run40.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a9725470838273))).map Grid.toRows)
private def box36647_15_gram15_run48 : Option (Grid 11) := box36647_15_gram15_run48Rows.map Grid.ofRows
private theorem box36647_15_gram15_run48_eq : (box36647_15_gram15_run40.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a9725470838273)) = box36647_15_gram15_run48 := by decide +kernel

private def box36647_15_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run48.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a072))).map Grid.toRows)
private def box36647_15_gram15_run56 : Option (Grid 11) := box36647_15_gram15_run56Rows.map Grid.ofRows
private theorem box36647_15_gram15_run56_eq : (box36647_15_gram15_run48.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a072)) = box36647_15_gram15_run56 := by decide +kernel

private def box36647_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run56.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9))).map Grid.toRows)
private def box36647_15_gram15_run64 : Option (Grid 11) := box36647_15_gram15_run64Rows.map Grid.ofRows
private theorem box36647_15_gram15_run64_eq : (box36647_15_gram15_run56.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9)) = box36647_15_gram15_run64 := by decide +kernel

private def box36647_15_gram15_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run64.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a072907280729842874290413270))).map Grid.toRows)
private def box36647_15_gram15_run72 : Option (Grid 11) := box36647_15_gram15_run72Rows.map Grid.ofRows
private theorem box36647_15_gram15_run72_eq : (box36647_15_gram15_run64.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a072907280729842874290413270)) = box36647_15_gram15_run72 := by decide +kernel

private def box36647_15_gram15_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run72.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a9708382738073))).map Grid.toRows)
private def box36647_15_gram15_run80 : Option (Grid 11) := box36647_15_gram15_run80Rows.map Grid.ofRows
private theorem box36647_15_gram15_run80_eq : (box36647_15_gram15_run72.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a9708382738073)) = box36647_15_gram15_run80 := by decide +kernel

private def box36647_15_gram15_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run80.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a0729072))).map Grid.toRows)
private def box36647_15_gram15_run88 : Option (Grid 11) := box36647_15_gram15_run88Rows.map Grid.ofRows
private theorem box36647_15_gram15_run88_eq : (box36647_15_gram15_run80.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041712080a95097957471547083a0729072)) = box36647_15_gram15_run88 := by decide +kernel

private def box36647_15_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram15_run88.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041))).map Grid.toRows)
private def box36647_15_gram15_run96 : Option (Grid 11) := box36647_15_gram15_run96Rows.map Grid.ofRows
private theorem box36647_15_gram15_run96_eq : (box36647_15_gram15_run88.bind (run row36647Orientation.signs 8 0x72107165769470838742745170515041)) = box36647_15_gram15_run96 := by decide +kernel

private theorem box36647_15_gram15_run : box36647_15_gram13_right.bind (run row36647Orientation.signs 104 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a46542659564765492547254715461547692) = box36647_15_gram15_run96 :=
  run_from_eq row36647Orientation.signs 8 96 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a46542659564765492547254715461547692 box36647_15_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 88 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a465 box36647_15_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 80 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a964765492547254 box36647_15_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 72 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041 box36647_15_gram15_run24_eq (run_from_eq row36647Orientation.signs 8 64 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a7547654725470838273749298428742 box36647_15_gram15_run32_eq (run_from_eq row36647Orientation.signs 8 56 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765 box36647_15_gram15_run40_eq (run_from_eq row36647Orientation.signs 8 48 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a9725470838273 box36647_15_gram15_run48_eq (run_from_eq row36647Orientation.signs 8 40 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a072 box36647_15_gram15_run56_eq (run_from_eq row36647Orientation.signs 8 32 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9 box36647_15_gram15_run64_eq (run_from_eq row36647Orientation.signs 8 24 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a072907280729842874290413270 box36647_15_gram15_run72_eq (run_from_eq row36647Orientation.signs 8 16 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a9708382738073 box36647_15_gram15_run80_eq (run_from_eq row36647Orientation.signs 8 8 0x72107165769470838742745170515041712080a95097957471547083a0729072 box36647_15_gram15_run88_eq (box36647_15_gram15_run96_eq))))))))))))

def box36647_15_gram15 : Tree 11 := .close 104 0x72107165769470838742745170515041712080a95097957471547083a072907240729842874282a980a97083827380737492a07290728072984287429041327082a97083807240729842874282a980a9a765a75476547254708382737492a07298428742327082a980a97254708382737492a07298428742327082a980a9a765a754765472547083827374929842874282a980a9986472548273749287429041327082a9749686a4a96476549254725491547692a06270a160517496a765a46542659564765492547254715461547692
private theorem box36647_15_gram15_checked : box36647_15_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram15_run (by decide +kernel)

def box36647_15_gram13 : Tree 11 := .split 31 0x74967654725474967654769274967654725476927496765472547496986476547692749286a49254a06260524051502182a5a46542652165619495648564 4 5 (16915968338578) box36647_15_gram14 box36647_15_gram15
private theorem box36647_15_gram13_checked : box36647_15_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram13_run box36647_15_gram13_left_eq box36647_15_gram13_right_eq box36647_15_gram14_checked box36647_15_gram15_checked

def box36647_15_gram7 : Tree 11 := .split 11 0x65a2a265915465a2a45242a6a265426565a2a4517451 4 6 (-176538294099918) box36647_15_gram8 box36647_15_gram13
private theorem box36647_15_gram7_checked : box36647_15_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram7_run box36647_15_gram7_left_eq box36647_15_gram7_right_eq box36647_15_gram8_checked box36647_15_gram13_checked

private def box36647_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram6_right.bind (run row36647Orientation.signs 6 0x65a2a4524265425121656154))).map Grid.toRows)
private def box36647_15_gram16_run0 : Option (Grid 11) := box36647_15_gram16_run0Rows.map Grid.ofRows
private theorem box36647_15_gram16_run0_eq : (box36647_15_gram6_right.bind (run row36647Orientation.signs 6 0x65a2a4524265425121656154)) = box36647_15_gram16_run0 := by decide +kernel

private theorem box36647_15_gram16_run : box36647_15_gram6_right.bind (run row36647Orientation.signs 6 0x65a2a4524265425121656154) = box36647_15_gram16_run0 :=
  box36647_15_gram16_run0_eq

private def box36647_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram16_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram16_left : Option (Grid 11) := box36647_15_gram16_leftRows.map Grid.ofRows
private theorem box36647_15_gram16_left_eq : splitChild? row36647Orientation.signs box36647_15_gram16_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram16_left := by decide +kernel

private def box36647_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram16_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram16_right : Option (Grid 11) := box36647_15_gram16_rightRows.map Grid.ofRows
private theorem box36647_15_gram16_right_eq : splitChild? row36647Orientation.signs box36647_15_gram16_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram16_right := by decide +kernel

private def box36647_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram16_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram17_run0 : Option (Grid 11) := box36647_15_gram17_run0Rows.map Grid.ofRows
private theorem box36647_15_gram17_run0_eq : (box36647_15_gram16_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram17_run0 := by decide +kernel

private theorem box36647_15_gram17_run : box36647_15_gram16_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram17_run0 :=
  box36647_15_gram17_run0_eq

private def box36647_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram17_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram17_left : Option (Grid 11) := box36647_15_gram17_leftRows.map Grid.ofRows
private theorem box36647_15_gram17_left_eq : splitChild? row36647Orientation.signs box36647_15_gram17_run0 0 0 4 5 (41473249224938) false = box36647_15_gram17_left := by decide +kernel

private def box36647_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram17_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram17_right : Option (Grid 11) := box36647_15_gram17_rightRows.map Grid.ofRows
private theorem box36647_15_gram17_right_eq : splitChild? row36647Orientation.signs box36647_15_gram17_run0 0 0 4 5 (41473249224938) true = box36647_15_gram17_right := by decide +kernel

private def box36647_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram17_left.bind (run row36647Orientation.signs 7 0x7254749292547495a46542659564))).map Grid.toRows)
private def box36647_15_gram18_run0 : Option (Grid 11) := box36647_15_gram18_run0Rows.map Grid.ofRows
private theorem box36647_15_gram18_run0_eq : (box36647_15_gram17_left.bind (run row36647Orientation.signs 7 0x7254749292547495a46542659564)) = box36647_15_gram18_run0 := by decide +kernel

private theorem box36647_15_gram18_run : box36647_15_gram17_left.bind (run row36647Orientation.signs 7 0x7254749292547495a46542659564) = box36647_15_gram18_run0 :=
  box36647_15_gram18_run0_eq

private def box36647_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram18_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram18_left : Option (Grid 11) := box36647_15_gram18_leftRows.map Grid.ofRows
private theorem box36647_15_gram18_left_eq : splitChild? row36647Orientation.signs box36647_15_gram18_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram18_left := by decide +kernel

private def box36647_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram18_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram18_right : Option (Grid 11) := box36647_15_gram18_rightRows.map Grid.ofRows
private theorem box36647_15_gram18_right_eq : splitChild? row36647Orientation.signs box36647_15_gram18_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram18_right := by decide +kernel

private def box36647_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram18_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495749564725461547492))).map Grid.toRows)
private def box36647_15_gram19_run0 : Option (Grid 11) := box36647_15_gram19_run0Rows.map Grid.ofRows
private theorem box36647_15_gram19_run0_eq : (box36647_15_gram18_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495749564725461547492)) = box36647_15_gram19_run0 := by decide +kernel

private def box36647_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram19_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265))).map Grid.toRows)
private def box36647_15_gram19_run8 : Option (Grid 11) := box36647_15_gram19_run8Rows.map Grid.ofRows
private theorem box36647_15_gram19_run8_eq : (box36647_15_gram19_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265)) = box36647_15_gram19_run8 := by decide +kernel

private def box36647_15_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram19_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062))).map Grid.toRows)
private def box36647_15_gram19_run16 : Option (Grid 11) := box36647_15_gram19_run16Rows.map Grid.ofRows
private theorem box36647_15_gram19_run16_eq : (box36647_15_gram19_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062)) = box36647_15_gram19_run16 := by decide +kernel

private def box36647_15_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram19_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6))).map Grid.toRows)
private def box36647_15_gram19_run24 : Option (Grid 11) := box36647_15_gram19_run24Rows.map Grid.ofRows
private theorem box36647_15_gram19_run24_eq : (box36647_15_gram19_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874290a1904182a982a6)) = box36647_15_gram19_run24 := by decide +kernel

private def box36647_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram19_run24.bind (run row36647Orientation.signs 5 0x72107254715470838073))).map Grid.toRows)
private def box36647_15_gram19_run32 : Option (Grid 11) := box36647_15_gram19_run32Rows.map Grid.ofRows
private theorem box36647_15_gram19_run32_eq : (box36647_15_gram19_run24.bind (run row36647Orientation.signs 5 0x72107254715470838073)) = box36647_15_gram19_run32 := by decide +kernel

private theorem box36647_15_gram19_run : box36647_15_gram18_left.bind (run row36647Orientation.signs 37 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495749564725461547492) = box36647_15_gram19_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495749564725461547492 box36647_15_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265 box36647_15_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062 box36647_15_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470838073749280929842874290a1904182a982a6 box36647_15_gram19_run24_eq (box36647_15_gram19_run32_eq))))

def box36647_15_gram19 : Tree 11 := .close 37 0x72107254715470838073749280929842874290a1904182a982a6a964986486549254725491547492a062605260514051502185a6a46592654265216586a4869495749564725461547492
private theorem box36647_15_gram19_checked : box36647_15_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram19_run (by decide +kernel)

private def box36647_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram18_right.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a97496a9649864765492547254915440515021a4654265216586a4956461547492))).map Grid.toRows)
private def box36647_15_gram20_run0 : Option (Grid 11) := box36647_15_gram20_run0Rows.map Grid.ofRows
private theorem box36647_15_gram20_run0_eq : (box36647_15_gram18_right.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a97496a9649864765492547254915440515021a4654265216586a4956461547492)) = box36647_15_gram20_run0 := by decide +kernel

private def box36647_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram20_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a97496a964986476549254725491544051))).map Grid.toRows)
private def box36647_15_gram20_run8 : Option (Grid 11) := box36647_15_gram20_run8Rows.map Grid.ofRows
private theorem box36647_15_gram20_run8_eq : (box36647_15_gram20_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a97496a964986476549254725491544051)) = box36647_15_gram20_run8 := by decide +kernel

private def box36647_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram20_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9))).map Grid.toRows)
private def box36647_15_gram20_run16 : Option (Grid 11) := box36647_15_gram20_run16Rows.map Grid.ofRows
private theorem box36647_15_gram20_run16_eq : (box36647_15_gram20_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9)) = box36647_15_gram20_run16 := by decide +kernel

private def box36647_15_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram20_run16.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_15_gram20_run24 : Option (Grid 11) := box36647_15_gram20_run24Rows.map Grid.ofRows
private theorem box36647_15_gram20_run24_eq : (box36647_15_gram20_run16.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_15_gram20_run24 := by decide +kernel

private theorem box36647_15_gram20_run : box36647_15_gram18_right.bind (run row36647Orientation.signs 26 0x72107254715470837492809298428742904182a97496a9649864765492547254915440515021a4654265216586a4956461547492) = box36647_15_gram20_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x72107254715470837492809298428742904182a97496a9649864765492547254915440515021a4654265216586a4956461547492 box36647_15_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x72107254715470837492809298428742904182a97496a964986476549254725491544051 box36647_15_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470837492809298428742904182a9 box36647_15_gram20_run16_eq (box36647_15_gram20_run24_eq)))

def box36647_15_gram20 : Tree 11 := .close 26 0x72107254715470837492809298428742904182a97496a9649864765492547254915440515021a4654265216586a4956461547492
private theorem box36647_15_gram20_checked : box36647_15_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram20_run (by decide +kernel)

def box36647_15_gram18 : Tree 11 := .split 7 0x7254749292547495a46542659564 4 6 (-188816934543098) box36647_15_gram19 box36647_15_gram20
private theorem box36647_15_gram18_checked : box36647_15_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram18_run box36647_15_gram18_left_eq box36647_15_gram18_right_eq box36647_15_gram19_checked box36647_15_gram20_checked

private def box36647_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram17_right.bind (run row36647Orientation.signs 8 0x725474927254749272547492725474927254749292547495a46542659564))).map Grid.toRows)
private def box36647_15_gram21_run0 : Option (Grid 11) := box36647_15_gram21_run0Rows.map Grid.ofRows
private theorem box36647_15_gram21_run0_eq : (box36647_15_gram17_right.bind (run row36647Orientation.signs 8 0x725474927254749272547492725474927254749292547495a46542659564)) = box36647_15_gram21_run0 := by decide +kernel

private def box36647_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram21_run0.bind (run row36647Orientation.signs 7 0x7254749272547492725474927254))).map Grid.toRows)
private def box36647_15_gram21_run8 : Option (Grid 11) := box36647_15_gram21_run8Rows.map Grid.ofRows
private theorem box36647_15_gram21_run8_eq : (box36647_15_gram21_run0.bind (run row36647Orientation.signs 7 0x7254749272547492725474927254)) = box36647_15_gram21_run8 := by decide +kernel

private theorem box36647_15_gram21_run : box36647_15_gram17_right.bind (run row36647Orientation.signs 15 0x725474927254749272547492725474927254749292547495a46542659564) = box36647_15_gram21_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x725474927254749272547492725474927254749292547495a46542659564 box36647_15_gram21_run0_eq (box36647_15_gram21_run8_eq)

private def box36647_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram21_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram21_left : Option (Grid 11) := box36647_15_gram21_leftRows.map Grid.ofRows
private theorem box36647_15_gram21_left_eq : splitChild? row36647Orientation.signs box36647_15_gram21_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram21_left := by decide +kernel

private def box36647_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram21_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram21_right : Option (Grid 11) := box36647_15_gram21_rightRows.map Grid.ofRows
private theorem box36647_15_gram21_right_eq : splitChild? row36647Orientation.signs box36647_15_gram21_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram21_right := by decide +kernel

private def box36647_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram21_left.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265a165216586a486949564725461547492))).map Grid.toRows)
private def box36647_15_gram22_run0 : Option (Grid 11) := box36647_15_gram22_run0Rows.map Grid.ofRows
private theorem box36647_15_gram22_run0_eq : (box36647_15_gram21_left.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265a165216586a486949564725461547492)) = box36647_15_gram22_run0 := by decide +kernel

private def box36647_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram22_run0.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265))).map Grid.toRows)
private def box36647_15_gram22_run8 : Option (Grid 11) := box36647_15_gram22_run8Rows.map Grid.ofRows
private theorem box36647_15_gram22_run8_eq : (box36647_15_gram22_run0.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265)) = box36647_15_gram22_run8 := by decide +kernel

private def box36647_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram22_run8.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062))).map Grid.toRows)
private def box36647_15_gram22_run16 : Option (Grid 11) := box36647_15_gram22_run16Rows.map Grid.ofRows
private theorem box36647_15_gram22_run16_eq : (box36647_15_gram22_run8.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062)) = box36647_15_gram22_run16 := by decide +kernel

private def box36647_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram22_run16.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9))).map Grid.toRows)
private def box36647_15_gram22_run24 : Option (Grid 11) := box36647_15_gram22_run24Rows.map Grid.ofRows
private theorem box36647_15_gram22_run24_eq : (box36647_15_gram22_run16.bind (run row36647Orientation.signs 8 0x957474927451712072547083749280929842874290a1904182a9)) = box36647_15_gram22_run24 := by decide +kernel

private def box36647_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram22_run24.bind (run row36647Orientation.signs 5 0x95747492745171207254))).map Grid.toRows)
private def box36647_15_gram22_run32 : Option (Grid 11) := box36647_15_gram22_run32Rows.map Grid.ofRows
private theorem box36647_15_gram22_run32_eq : (box36647_15_gram22_run24.bind (run row36647Orientation.signs 5 0x95747492745171207254)) = box36647_15_gram22_run32 := by decide +kernel

private theorem box36647_15_gram22_run : box36647_15_gram21_left.bind (run row36647Orientation.signs 37 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265a165216586a486949564725461547492) = box36647_15_gram22_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265a165216586a486949564725461547492 box36647_15_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265 box36647_15_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062 box36647_15_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x957474927451712072547083749280929842874290a1904182a9 box36647_15_gram22_run24_eq (box36647_15_gram22_run32_eq))))

def box36647_15_gram22 : Tree 11 := .close 37 0x957474927451712072547083749280929842874290a1904182a9a964986486549254725491547492a062605260514051502185a6a46592654265a165216586a486949564725461547492
private theorem box36647_15_gram22_checked : box36647_15_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram22_run (by decide +kernel)

private def box36647_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram21_right.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a964986492549154a062605240515021a4654265216586a495646154))).map Grid.toRows)
private def box36647_15_gram23_run0 : Option (Grid 11) := box36647_15_gram23_run0Rows.map Grid.ofRows
private theorem box36647_15_gram23_run0_eq : (box36647_15_gram21_right.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a964986492549154a062605240515021a4654265216586a495646154)) = box36647_15_gram23_run0 := by decide +kernel

private def box36647_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram23_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a964986492549154a0626052))).map Grid.toRows)
private def box36647_15_gram23_run8 : Option (Grid 11) := box36647_15_gram23_run8Rows.map Grid.ofRows
private theorem box36647_15_gram23_run8_eq : (box36647_15_gram23_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1904182a9a964986492549154a0626052)) = box36647_15_gram23_run8 := by decide +kernel

private def box36647_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram23_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1))).map Grid.toRows)
private def box36647_15_gram23_run16 : Option (Grid 11) := box36647_15_gram23_run16Rows.map Grid.ofRows
private theorem box36647_15_gram23_run16_eq : (box36647_15_gram23_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092984290a1)) = box36647_15_gram23_run16 := by decide +kernel

private def box36647_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram23_run16.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_15_gram23_run24 : Option (Grid 11) := box36647_15_gram23_run24Rows.map Grid.ofRows
private theorem box36647_15_gram23_run24_eq : (box36647_15_gram23_run16.bind (run row36647Orientation.signs 1 0x7210)) = box36647_15_gram23_run24 := by decide +kernel

private theorem box36647_15_gram23_run : box36647_15_gram21_right.bind (run row36647Orientation.signs 25 0x7210725471547083879274928092984290a1904182a9a964986492549154a062605240515021a4654265216586a495646154) = box36647_15_gram23_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x7210725471547083879274928092984290a1904182a9a964986492549154a062605240515021a4654265216586a495646154 box36647_15_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x7210725471547083879274928092984290a1904182a9a964986492549154a0626052 box36647_15_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x7210725471547083879274928092984290a1 box36647_15_gram23_run16_eq (box36647_15_gram23_run24_eq)))

def box36647_15_gram23 : Tree 11 := .close 25 0x7210725471547083879274928092984290a1904182a9a964986492549154a062605240515021a4654265216586a495646154
private theorem box36647_15_gram23_checked : box36647_15_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram23_run (by decide +kernel)

def box36647_15_gram21 : Tree 11 := .split 15 0x725474927254749272547492725474927254749292547495a46542659564 4 6 (-188816934543098) box36647_15_gram22 box36647_15_gram23
private theorem box36647_15_gram21_checked : box36647_15_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram21_run box36647_15_gram21_left_eq box36647_15_gram21_right_eq box36647_15_gram22_checked box36647_15_gram23_checked

def box36647_15_gram17 : Tree 11 := .split 1 0x8694 4 5 (41473249224938) box36647_15_gram18 box36647_15_gram21
private theorem box36647_15_gram17_checked : box36647_15_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram17_run box36647_15_gram17_left_eq box36647_15_gram17_right_eq box36647_15_gram18_checked box36647_15_gram21_checked

private def box36647_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram16_right.bind (run row36647Orientation.signs 8 0x7496765474967654749676547692749282a67495925442659564))).map Grid.toRows)
private def box36647_15_gram24_run0 : Option (Grid 11) := box36647_15_gram24_run0Rows.map Grid.ofRows
private theorem box36647_15_gram24_run0_eq : (box36647_15_gram16_right.bind (run row36647Orientation.signs 8 0x7496765474967654749676547692749282a67495925442659564)) = box36647_15_gram24_run0 := by decide +kernel

private def box36647_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram24_run0.bind (run row36647Orientation.signs 5 0x74967654749676547496))).map Grid.toRows)
private def box36647_15_gram24_run8 : Option (Grid 11) := box36647_15_gram24_run8Rows.map Grid.ofRows
private theorem box36647_15_gram24_run8_eq : (box36647_15_gram24_run0.bind (run row36647Orientation.signs 5 0x74967654749676547496)) = box36647_15_gram24_run8 := by decide +kernel

private theorem box36647_15_gram24_run : box36647_15_gram16_right.bind (run row36647Orientation.signs 13 0x7496765474967654749676547692749282a67495925442659564) = box36647_15_gram24_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x7496765474967654749676547692749282a67495925442659564 box36647_15_gram24_run0_eq (box36647_15_gram24_run8_eq)

private def box36647_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram24_run8 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram24_left : Option (Grid 11) := box36647_15_gram24_leftRows.map Grid.ofRows
private theorem box36647_15_gram24_left_eq : splitChild? row36647Orientation.signs box36647_15_gram24_run8 0 0 4 5 (41473249224938) false = box36647_15_gram24_left := by decide +kernel

private def box36647_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram24_run8 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram24_right : Option (Grid 11) := box36647_15_gram24_rightRows.map Grid.ofRows
private theorem box36647_15_gram24_right_eq : splitChild? row36647Orientation.signs box36647_15_gram24_run8 0 0 4 5 (41473249224938) true = box36647_15_gram24_right := by decide +kernel

private def box36647_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram24_left.bind (run row36647Orientation.signs 8 0x725474927254749272547492904186a4925472549154a0626052605140515021a4654265216595646154))).map Grid.toRows)
private def box36647_15_gram25_run0 : Option (Grid 11) := box36647_15_gram25_run0Rows.map Grid.ofRows
private theorem box36647_15_gram25_run0_eq : (box36647_15_gram24_left.bind (run row36647Orientation.signs 8 0x725474927254749272547492904186a4925472549154a0626052605140515021a4654265216595646154)) = box36647_15_gram25_run0 := by decide +kernel

private def box36647_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram25_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492904186a4925472549154a0626052))).map Grid.toRows)
private def box36647_15_gram25_run8 : Option (Grid 11) := box36647_15_gram25_run8Rows.map Grid.ofRows
private theorem box36647_15_gram25_run8_eq : (box36647_15_gram25_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492904186a4925472549154a0626052)) = box36647_15_gram25_run8 := by decide +kernel

private def box36647_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram25_run8.bind (run row36647Orientation.signs 5 0x72547492725474927254))).map Grid.toRows)
private def box36647_15_gram25_run16 : Option (Grid 11) := box36647_15_gram25_run16Rows.map Grid.ofRows
private theorem box36647_15_gram25_run16_eq : (box36647_15_gram25_run8.bind (run row36647Orientation.signs 5 0x72547492725474927254)) = box36647_15_gram25_run16 := by decide +kernel

private theorem box36647_15_gram25_run : box36647_15_gram24_left.bind (run row36647Orientation.signs 21 0x725474927254749272547492904186a4925472549154a0626052605140515021a4654265216595646154) = box36647_15_gram25_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x725474927254749272547492904186a4925472549154a0626052605140515021a4654265216595646154 box36647_15_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x725474927254749272547492904186a4925472549154a0626052 box36647_15_gram25_run8_eq (box36647_15_gram25_run16_eq))

private def box36647_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram25_run16 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram25_left : Option (Grid 11) := box36647_15_gram25_leftRows.map Grid.ofRows
private theorem box36647_15_gram25_left_eq : splitChild? row36647Orientation.signs box36647_15_gram25_run16 0 0 4 6 (-164259653656738) false = box36647_15_gram25_left := by decide +kernel

private def box36647_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram25_run16 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram25_right : Option (Grid 11) := box36647_15_gram25_rightRows.map Grid.ofRows
private theorem box36647_15_gram25_right_eq : splitChild? row36647Orientation.signs box36647_15_gram25_run16 0 0 4 6 (-164259653656738) true = box36647_15_gram25_right := by decide +kernel

private def box36647_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram25_left.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a48694a964986495647654715461547492))).map Grid.toRows)
private def box36647_15_gram26_run0 : Option (Grid 11) := box36647_15_gram26_run0Rows.map Grid.ofRows
private theorem box36647_15_gram26_run0_eq : (box36647_15_gram25_left.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a48694a964986495647654715461547492)) = box36647_15_gram26_run0 := by decide +kernel

private def box36647_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run0.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a4))).map Grid.toRows)
private def box36647_15_gram26_run8 : Option (Grid 11) := box36647_15_gram26_run8Rows.map Grid.ofRows
private theorem box36647_15_gram26_run8_eq : (box36647_15_gram26_run0.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a4)) = box36647_15_gram26_run8 := by decide +kernel

private def box36647_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run8.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a9))).map Grid.toRows)
private def box36647_15_gram26_run16 : Option (Grid 11) := box36647_15_gram26_run16Rows.map Grid.ofRows
private theorem box36647_15_gram26_run16_eq : (box36647_15_gram26_run8.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a9)) = box36647_15_gram26_run16 := by decide +kernel

private def box36647_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run16.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492))).map Grid.toRows)
private def box36647_15_gram26_run24 : Option (Grid 11) := box36647_15_gram26_run24Rows.map Grid.ofRows
private theorem box36647_15_gram26_run24_eq : (box36647_15_gram26_run16.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492)) = box36647_15_gram26_run24 := by decide +kernel

private def box36647_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run24.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a9649864))).map Grid.toRows)
private def box36647_15_gram26_run32 : Option (Grid 11) := box36647_15_gram26_run32Rows.map Grid.ofRows
private theorem box36647_15_gram26_run32_eq : (box36647_15_gram26_run24.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a9649864)) = box36647_15_gram26_run32 := by decide +kernel

private def box36647_15_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run32.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a1))).map Grid.toRows)
private def box36647_15_gram26_run40 : Option (Grid 11) := box36647_15_gram26_run40Rows.map Grid.ofRows
private theorem box36647_15_gram26_run40_eq : (box36647_15_gram26_run32.bind (run row36647Orientation.signs 8 0x107550747154708340838073749280924382907240729842874290a170a1)) = box36647_15_gram26_run40 := by decide +kernel

private def box36647_15_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram26_run40.bind (run row36647Orientation.signs 7 0x1075507471547083408380737492))).map Grid.toRows)
private def box36647_15_gram26_run48 : Option (Grid 11) := box36647_15_gram26_run48Rows.map Grid.ofRows
private theorem box36647_15_gram26_run48_eq : (box36647_15_gram26_run40.bind (run row36647Orientation.signs 7 0x1075507471547083408380737492)) = box36647_15_gram26_run48 := by decide +kernel

private theorem box36647_15_gram26_run : box36647_15_gram25_left.bind (run row36647Orientation.signs 55 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a48694a964986495647654715461547492) = box36647_15_gram26_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a48694a964986495647654715461547492 box36647_15_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a4 box36647_15_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a9 box36647_15_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492 box36647_15_gram26_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a9649864 box36647_15_gram26_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x107550747154708340838073749280924382907240729842874290a170a1 box36647_15_gram26_run40_eq (box36647_15_gram26_run48_eq))))))

def box36647_15_gram26 : Tree 11 := .close 55 0x107550747154708340838073749280924382907240729842874290a170a13270712082a9a0987496a765a964986476549254725471547083827380737492a062874290a170a16051502182a980a943a87496a765a4654265a165216586a48694a964986495647654715461547492
private theorem box36647_15_gram26_checked : box36647_15_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram26_run (by decide +kernel)

private def box36647_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram25_right.bind (run row36647Orientation.signs 8 0x721072547154708380737492809298428742904182a97496a9649864926491647654))).map Grid.toRows)
private def box36647_15_gram27_run0 : Option (Grid 11) := box36647_15_gram27_run0Rows.map Grid.ofRows
private theorem box36647_15_gram27_run0_eq : (box36647_15_gram25_right.bind (run row36647Orientation.signs 8 0x721072547154708380737492809298428742904182a97496a9649864926491647654)) = box36647_15_gram27_run0 := by decide +kernel

private def box36647_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram27_run0.bind (run row36647Orientation.signs 8 0x721072547154708380737492809298428742))).map Grid.toRows)
private def box36647_15_gram27_run8 : Option (Grid 11) := box36647_15_gram27_run8Rows.map Grid.ofRows
private theorem box36647_15_gram27_run8_eq : (box36647_15_gram27_run0.bind (run row36647Orientation.signs 8 0x721072547154708380737492809298428742)) = box36647_15_gram27_run8 := by decide +kernel

private def box36647_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram27_run8.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_15_gram27_run16 : Option (Grid 11) := box36647_15_gram27_run16Rows.map Grid.ofRows
private theorem box36647_15_gram27_run16_eq : (box36647_15_gram27_run8.bind (run row36647Orientation.signs 1 0x7210)) = box36647_15_gram27_run16 := by decide +kernel

private theorem box36647_15_gram27_run : box36647_15_gram25_right.bind (run row36647Orientation.signs 17 0x721072547154708380737492809298428742904182a97496a9649864926491647654) = box36647_15_gram27_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x721072547154708380737492809298428742904182a97496a9649864926491647654 box36647_15_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x721072547154708380737492809298428742 box36647_15_gram27_run8_eq (box36647_15_gram27_run16_eq))

def box36647_15_gram27 : Tree 11 := .close 17 0x721072547154708380737492809298428742904182a97496a9649864926491647654
private theorem box36647_15_gram27_checked : box36647_15_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram27_run (by decide +kernel)

def box36647_15_gram25 : Tree 11 := .split 21 0x725474927254749272547492904186a4925472549154a0626052605140515021a4654265216595646154 4 6 (-164259653656738) box36647_15_gram26 box36647_15_gram27
private theorem box36647_15_gram25_checked : box36647_15_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram25_run box36647_15_gram25_left_eq box36647_15_gram25_right_eq box36647_15_gram26_checked box36647_15_gram27_checked

private def box36647_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram24_right.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_15_gram28_run0 : Option (Grid 11) := box36647_15_gram28_run0Rows.map Grid.ofRows
private theorem box36647_15_gram28_run0_eq : (box36647_15_gram24_right.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251)) = box36647_15_gram28_run0 := by decide +kernel

private def box36647_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run0.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a465))).map Grid.toRows)
private def box36647_15_gram28_run8 : Option (Grid 11) := box36647_15_gram28_run8Rows.map Grid.ofRows
private theorem box36647_15_gram28_run8_eq : (box36647_15_gram28_run0.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a465)) = box36647_15_gram28_run8 := by decide +kernel

private def box36647_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run8.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a96492547254))).map Grid.toRows)
private def box36647_15_gram28_run16 : Option (Grid 11) := box36647_15_gram28_run16Rows.map Grid.ofRows
private theorem box36647_15_gram28_run16_eq : (box36647_15_gram28_run8.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a96492547254)) = box36647_15_gram28_run16 := by decide +kernel

private def box36647_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run16.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a062))).map Grid.toRows)
private def box36647_15_gram28_run24 : Option (Grid 11) := box36647_15_gram28_run24Rows.map Grid.ofRows
private theorem box36647_15_gram28_run24_eq : (box36647_15_gram28_run16.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a062)) = box36647_15_gram28_run24 := by decide +kernel

private def box36647_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run24.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a9))).map Grid.toRows)
private def box36647_15_gram28_run32 : Option (Grid 11) := box36647_15_gram28_run32Rows.map Grid.ofRows
private theorem box36647_15_gram28_run32_eq : (box36647_15_gram28_run24.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a9)) = box36647_15_gram28_run32 := by decide +kernel

private def box36647_15_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run32.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492))).map Grid.toRows)
private def box36647_15_gram28_run40 : Option (Grid 11) := box36647_15_gram28_run40Rows.map Grid.ofRows
private theorem box36647_15_gram28_run40_eq : (box36647_15_gram28_run32.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492)) = box36647_15_gram28_run40 := by decide +kernel

private def box36647_15_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run40.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a75190413270))).map Grid.toRows)
private def box36647_15_gram28_run48 : Option (Grid 11) := box36647_15_gram28_run48Rows.map Grid.ofRows
private theorem box36647_15_gram28_run48_eq : (box36647_15_gram28_run40.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a75190413270)) = box36647_15_gram28_run48 := by decide +kernel

private def box36647_15_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run48.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a062))).map Grid.toRows)
private def box36647_15_gram28_run56 : Option (Grid 11) := box36647_15_gram28_run56Rows.map Grid.ofRows
private theorem box36647_15_gram28_run56_eq : (box36647_15_gram28_run48.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a062)) = box36647_15_gram28_run56 := by decide +kernel

private def box36647_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run56.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a9))).map Grid.toRows)
private def box36647_15_gram28_run64 : Option (Grid 11) := box36647_15_gram28_run64Rows.map Grid.ofRows
private theorem box36647_15_gram28_run64_eq : (box36647_15_gram28_run56.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a9)) = box36647_15_gram28_run64 := by decide +kernel

private def box36647_15_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram28_run64.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0626052))).map Grid.toRows)
private def box36647_15_gram28_run72 : Option (Grid 11) := box36647_15_gram28_run72Rows.map Grid.ofRows
private theorem box36647_15_gram28_run72_eq : (box36647_15_gram28_run64.bind (run row36647Orientation.signs 8 0x804181a080a940a8a0988073a0626052)) = box36647_15_gram28_run72 := by decide +kernel

private theorem box36647_15_gram28_run : box36647_15_gram24_right.bind (run row36647Orientation.signs 80 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251) = box36647_15_gram28_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251 box36647_15_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a465 box36647_15_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a96492547254 box36647_15_gram28_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a062 box36647_15_gram28_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a9 box36647_15_gram28_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492 box36647_15_gram28_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a75190413270 box36647_15_gram28_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a062 box36647_15_gram28_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a9 box36647_15_gram28_run64_eq (box36647_15_gram28_run72_eq)))))))))

def box36647_15_gram28 : Tree 11 := .close 80 0x804181a080a940a8a0988073a06260529842874270a160a150a1a751904182a980a940a8a0987154827380737492a0629842874290a170a160a1a7519041327082a980a9a76576547254715470837492a0629842874290a170a160a1405182a980a9a76598647654725471547492a06290a160a150a1904186a4a9649254725491547492a0626052605140515021a4654265a165216595649254725461544251
private theorem box36647_15_gram28_checked : box36647_15_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram28_run (by decide +kernel)

def box36647_15_gram24 : Tree 11 := .split 13 0x7496765474967654749676547692749282a67495925442659564 4 5 (41473249224938) box36647_15_gram25 box36647_15_gram28
private theorem box36647_15_gram24_checked : box36647_15_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram24_run box36647_15_gram24_left_eq box36647_15_gram24_right_eq box36647_15_gram25_checked box36647_15_gram28_checked

def box36647_15_gram16 : Tree 11 := .split 6 0x65a2a4524265425121656154 4 6 (-176538294099918) box36647_15_gram17 box36647_15_gram24
private theorem box36647_15_gram16_checked : box36647_15_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram16_run box36647_15_gram16_left_eq box36647_15_gram16_right_eq box36647_15_gram17_checked box36647_15_gram24_checked

def box36647_15_gram6 : Tree 11 := .split 14 0xa26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564 4 5 (29194608781758) box36647_15_gram7 box36647_15_gram16
theorem box36647_15_gram6_checked : box36647_15_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram6_run box36647_15_gram6_left_eq box36647_15_gram6_right_eq box36647_15_gram7_checked box36647_15_gram16_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
