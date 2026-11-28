module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram15_right.bind (run row36647Orientation.signs 5 0x4265615242a6a2652165))).map Grid.toRows)
private def box36647_6_gram33_run0 : Option (Grid 11) := box36647_6_gram33_run0Rows.map Grid.ofRows
private theorem box36647_6_gram33_run0_eq : (box36647_6_gram15_right.bind (run row36647Orientation.signs 5 0x4265615242a6a2652165)) = box36647_6_gram33_run0 := by decide +kernel

private theorem box36647_6_gram33_run : box36647_6_gram15_right.bind (run row36647Orientation.signs 5 0x4265615242a6a2652165) = box36647_6_gram33_run0 :=
  box36647_6_gram33_run0_eq

private def box36647_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram33_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram33_left : Option (Grid 11) := box36647_6_gram33_leftRows.map Grid.ofRows
private theorem box36647_6_gram33_left_eq : splitChild? row36647Orientation.signs box36647_6_gram33_run0 0 0 4 5 (19150761106380) false = box36647_6_gram33_left := by decide +kernel

private def box36647_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram33_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram33_right : Option (Grid 11) := box36647_6_gram33_rightRows.map Grid.ofRows
private theorem box36647_6_gram33_right_eq : splitChild? row36647Orientation.signs box36647_6_gram33_run0 0 0 4 5 (19150761106380) true = box36647_6_gram33_right := by decide +kernel

private def box36647_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram33_left.bind (run row36647Orientation.signs 5 0x312043a8a4659154a452))).map Grid.toRows)
private def box36647_6_gram34_run0 : Option (Grid 11) := box36647_6_gram34_run0Rows.map Grid.ofRows
private theorem box36647_6_gram34_run0_eq : (box36647_6_gram33_left.bind (run row36647Orientation.signs 5 0x312043a8a4659154a452)) = box36647_6_gram34_run0 := by decide +kernel

private theorem box36647_6_gram34_run : box36647_6_gram33_left.bind (run row36647Orientation.signs 5 0x312043a8a4659154a452) = box36647_6_gram34_run0 :=
  box36647_6_gram34_run0_eq

private def box36647_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram34_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram34_left : Option (Grid 11) := box36647_6_gram34_leftRows.map Grid.ofRows
private theorem box36647_6_gram34_left_eq : splitChild? row36647Orientation.signs box36647_6_gram34_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram34_left := by decide +kernel

private def box36647_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram34_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram34_right : Option (Grid 11) := box36647_6_gram34_rightRows.map Grid.ofRows
private theorem box36647_6_gram34_right_eq : splitChild? row36647Orientation.signs box36647_6_gram34_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram34_right := by decide +kernel

private def box36647_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram34_left.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a98485648654405150213120321085a6a465216586a486946194))).map Grid.toRows)
private def box36647_6_gram35_run0 : Option (Grid 11) := box36647_6_gram35_run0Rows.map Grid.ofRows
private theorem box36647_6_gram35_run0_eq : (box36647_6_gram34_left.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a98485648654405150213120321085a6a465216586a486946194)) = box36647_6_gram35_run0 := by decide +kernel

private def box36647_6_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram35_run0.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a9848564865440515021))).map Grid.toRows)
private def box36647_6_gram35_run8 : Option (Grid 11) := box36647_6_gram35_run8Rows.map Grid.ofRows
private theorem box36647_6_gram35_run8_eq : (box36647_6_gram35_run0.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a9848564865440515021)) = box36647_6_gram35_run8 := by decide +kernel

private def box36647_6_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram35_run8.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654))).map Grid.toRows)
private def box36647_6_gram35_run16 : Option (Grid 11) := box36647_6_gram35_run16Rows.map Grid.ofRows
private theorem box36647_6_gram35_run16_eq : (box36647_6_gram35_run8.bind (run row36647Orientation.signs 8 0x82a6865485a69864865485a6865485a695869864865485a68654)) = box36647_6_gram35_run16 := by decide +kernel

private def box36647_6_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram35_run16.bind (run row36647Orientation.signs 5 0x82a6865485a698648654))).map Grid.toRows)
private def box36647_6_gram35_run24 : Option (Grid 11) := box36647_6_gram35_run24Rows.map Grid.ofRows
private theorem box36647_6_gram35_run24_eq : (box36647_6_gram35_run16.bind (run row36647Orientation.signs 5 0x82a6865485a698648654)) = box36647_6_gram35_run24 := by decide +kernel

private theorem box36647_6_gram35_run : box36647_6_gram34_left.bind (run row36647Orientation.signs 29 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a98485648654405150213120321085a6a465216586a486946194) = box36647_6_gram35_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a98485648654405150213120321085a6a465216586a486946194 box36647_6_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a9848564865440515021 box36647_6_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x82a6865485a69864865485a6865485a695869864865485a68654 box36647_6_gram35_run16_eq (box36647_6_gram35_run24_eq)))

private def box36647_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram35_run24 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram35_left : Option (Grid 11) := box36647_6_gram35_leftRows.map Grid.ofRows
private theorem box36647_6_gram35_left_eq : splitChild? row36647Orientation.signs box36647_6_gram35_run24 0 0 5 6 (82749342637072) false = box36647_6_gram35_left := by decide +kernel

private def box36647_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram35_run24 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram35_right : Option (Grid 11) := box36647_6_gram35_rightRows.map Grid.ofRows
private theorem box36647_6_gram35_right_eq : splitChild? row36647Orientation.signs box36647_6_gram35_run24 0 0 5 6 (82749342637072) true = box36647_6_gram35_right := by decide +kernel

private def box36647_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram35_left.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586a465a265426581652165986486549154))).map Grid.toRows)
private def box36647_6_gram36_run0 : Option (Grid 11) := box36647_6_gram36_run0Rows.map Grid.ofRows
private theorem box36647_6_gram36_run0_eq : (box36647_6_gram35_left.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586a465a265426581652165986486549154)) = box36647_6_gram36_run0 := by decide +kernel

private def box36647_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram36_run0.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586))).map Grid.toRows)
private def box36647_6_gram36_run8 : Option (Grid 11) := box36647_6_gram36_run8Rows.map Grid.ofRows
private theorem box36647_6_gram36_run8_eq : (box36647_6_gram36_run0.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586)) = box36647_6_gram36_run8 := by decide +kernel

private def box36647_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram36_run8.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a984957498648654725491547492809293829372))).map Grid.toRows)
private def box36647_6_gram36_run16 : Option (Grid 11) := box36647_6_gram36_run16Rows.map Grid.ofRows
private theorem box36647_6_gram36_run16_eq : (box36647_6_gram36_run8.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a984957498648654725491547492809293829372)) = box36647_6_gram36_run16 := by decide +kernel

private def box36647_6_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram36_run16.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a9849574))).map Grid.toRows)
private def box36647_6_gram36_run24 : Option (Grid 11) := box36647_6_gram36_run24Rows.map Grid.ofRows
private theorem box36647_6_gram36_run24_eq : (box36647_6_gram36_run16.bind (run row36647Orientation.signs 8 0x854285325391536132518230312032105397329792a69586a9849574)) = box36647_6_gram36_run24 := by decide +kernel

private def box36647_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram36_run24.bind (run row36647Orientation.signs 6 0x854285325391536132518230))).map Grid.toRows)
private def box36647_6_gram36_run32 : Option (Grid 11) := box36647_6_gram36_run32Rows.map Grid.ofRows
private theorem box36647_6_gram36_run32_eq : (box36647_6_gram36_run24.bind (run row36647Orientation.signs 6 0x854285325391536132518230)) = box36647_6_gram36_run32 := by decide +kernel

private theorem box36647_6_gram36_run : box36647_6_gram35_left.bind (run row36647Orientation.signs 38 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586a465a265426581652165986486549154) = box36647_6_gram36_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586a465a265426581652165986486549154 box36647_6_gram36_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586 box36647_6_gram36_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x854285325391536132518230312032105397329792a69586a984957498648654725491547492809293829372 box36647_6_gram36_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x854285325391536132518230312032105397329792a69586a9849574 box36647_6_gram36_run24_eq (box36647_6_gram36_run32_eq))))

def box36647_6_gram36 : Tree 11 := .close 38 0x854285325391536132518230312032105397329792a69586a98495749864865472549154749280929382937290418041312085a692a682a6a9869586a465a265426581652165986486549154
private theorem box36647_6_gram36_checked : box36647_6_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram36_run (by decide +kernel)

private def box36647_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram35_right.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a69586a465a26542652165938261526052))).map Grid.toRows)
private def box36647_6_gram37_run0 : Option (Grid 11) := box36647_6_gram37_run0Rows.map Grid.ofRows
private theorem box36647_6_gram37_run0_eq : (box36647_6_gram35_right.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a69586a465a26542652165938261526052)) = box36647_6_gram37_run0 := by decide +kernel

private def box36647_6_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram37_run0.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a6))).map Grid.toRows)
private def box36647_6_gram37_run8 : Option (Grid 11) := box36647_6_gram37_run8Rows.map Grid.ofRows
private theorem box36647_6_gram37_run8_eq : (box36647_6_gram37_run0.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a6)) = box36647_6_gram37_run8 := by decide +kernel

private def box36647_6_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram37_run8.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a984986486547254915474929382))).map Grid.toRows)
private def box36647_6_gram37_run16 : Option (Grid 11) := box36647_6_gram37_run16Rows.map Grid.ofRows
private theorem box36647_6_gram37_run16_eq : (box36647_6_gram37_run8.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a984986486547254915474929382)) = box36647_6_gram37_run16 := by decide +kernel

private def box36647_6_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram37_run16.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a6438581658065))).map Grid.toRows)
private def box36647_6_gram37_run24 : Option (Grid 11) := box36647_6_gram37_run24Rows.map Grid.ofRows
private theorem box36647_6_gram37_run24_eq : (box36647_6_gram37_run16.bind (run row36647Orientation.signs 8 0x705470838073875387927492534250424081804181208210539792a682a6438581658065)) = box36647_6_gram37_run24 := by decide +kernel

private def box36647_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram37_run24.bind (run row36647Orientation.signs 8 0x7054708380738753879274925342504240818041))).map Grid.toRows)
private def box36647_6_gram37_run32 : Option (Grid 11) := box36647_6_gram37_run32Rows.map Grid.ofRows
private theorem box36647_6_gram37_run32_eq : (box36647_6_gram37_run24.bind (run row36647Orientation.signs 8 0x7054708380738753879274925342504240818041)) = box36647_6_gram37_run32 := by decide +kernel

private def box36647_6_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram37_run32.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_6_gram37_run40 : Option (Grid 11) := box36647_6_gram37_run40Rows.map Grid.ofRows
private theorem box36647_6_gram37_run40_eq : (box36647_6_gram37_run32.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_6_gram37_run40 := by decide +kernel

private theorem box36647_6_gram37_run : box36647_6_gram35_right.bind (run row36647Orientation.signs 42 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a69586a465a26542652165938261526052) = box36647_6_gram37_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a69586a465a26542652165938261526052 box36647_6_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a6 box36647_6_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a984986486547254915474929382 box36647_6_gram37_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x705470838073875387927492534250424081804181208210539792a682a6438581658065 box36647_6_gram37_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708380738753879274925342504240818041 box36647_6_gram37_run32_eq (box36647_6_gram37_run40_eq)))))

def box36647_6_gram37 : Tree 11 := .close 42 0x705470838073875387927492534250424081804181208210539792a682a64385816580658194a9849864865472549154749293826052506140515021539785a692a682a69586a465a26542652165938261526052
private theorem box36647_6_gram37_checked : box36647_6_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram37_run (by decide +kernel)

def box36647_6_gram35 : Tree 11 := .split 29 0x82a6865485a69864865485a6865485a695869864865485a68654321085a692a6a98485648654405150213120321085a6a465216586a486946194 5 6 (82749342637072) box36647_6_gram36 box36647_6_gram37
private theorem box36647_6_gram35_checked : box36647_6_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram35_run box36647_6_gram35_left_eq box36647_6_gram35_right_eq box36647_6_gram36_checked box36647_6_gram37_checked

private def box36647_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram34_right.bind (run row36647Orientation.signs 8 0x321031203210a0525061605286a140515021312021658194619498649164))).map Grid.toRows)
private def box36647_6_gram38_run0 : Option (Grid 11) := box36647_6_gram38_run0Rows.map Grid.ofRows
private theorem box36647_6_gram38_run0_eq : (box36647_6_gram34_right.bind (run row36647Orientation.signs 8 0x321031203210a0525061605286a140515021312021658194619498649164)) = box36647_6_gram38_run0 := by decide +kernel

private def box36647_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram38_run0.bind (run row36647Orientation.signs 7 0x321031203210a0525061605286a1))).map Grid.toRows)
private def box36647_6_gram38_run8 : Option (Grid 11) := box36647_6_gram38_run8Rows.map Grid.ofRows
private theorem box36647_6_gram38_run8_eq : (box36647_6_gram38_run0.bind (run row36647Orientation.signs 7 0x321031203210a0525061605286a1)) = box36647_6_gram38_run8 := by decide +kernel

private theorem box36647_6_gram38_run : box36647_6_gram34_right.bind (run row36647Orientation.signs 15 0x321031203210a0525061605286a140515021312021658194619498649164) = box36647_6_gram38_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x321031203210a0525061605286a140515021312021658194619498649164 box36647_6_gram38_run0_eq (box36647_6_gram38_run8_eq)

private def box36647_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram38_run8 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram38_left : Option (Grid 11) := box36647_6_gram38_leftRows.map Grid.ofRows
private theorem box36647_6_gram38_left_eq : splitChild? row36647Orientation.signs box36647_6_gram38_run8 0 0 4 6 (-159067640473905) false = box36647_6_gram38_left := by decide +kernel

private def box36647_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram38_run8 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram38_right : Option (Grid 11) := box36647_6_gram38_rightRows.map Grid.ofRows
private theorem box36647_6_gram38_right_eq : splitChild? row36647Orientation.signs box36647_6_gram38_run8 0 0 4 6 (-159067640473905) true = box36647_6_gram38_right := by decide +kernel

private def box36647_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram38_left.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6a4652165869481946194986495649164))).map Grid.toRows)
private def box36647_6_gram39_run0 : Option (Grid 11) := box36647_6_gram39_run0Rows.map Grid.ofRows
private theorem box36647_6_gram39_run0_eq : (box36647_6_gram38_left.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6a4652165869481946194986495649164)) = box36647_6_gram39_run0 := by decide +kernel

private def box36647_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram39_run0.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6))).map Grid.toRows)
private def box36647_6_gram39_run8 : Option (Grid 11) := box36647_6_gram39_run8Rows.map Grid.ofRows
private theorem box36647_6_gram39_run8_eq : (box36647_6_gram39_run0.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6)) = box36647_6_gram39_run8 := by decide +kernel

private def box36647_6_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram39_run8.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a964986485646052))).map Grid.toRows)
private def box36647_6_gram39_run16 : Option (Grid 11) := box36647_6_gram39_run16Rows.map Grid.ofRows
private theorem box36647_6_gram39_run16_eq : (box36647_6_gram39_run8.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a992a681a68065a984a964986485646052)) = box36647_6_gram39_run16 := by decide +kernel

private def box36647_6_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram39_run16.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a9))).map Grid.toRows)
private def box36647_6_gram39_run24 : Option (Grid 11) := box36647_6_gram39_run24Rows.map Grid.ofRows
private theorem box36647_6_gram39_run24_eq : (box36647_6_gram39_run16.bind (run row36647Orientation.signs 8 0x215050977083879280929041821082a980a9)) = box36647_6_gram39_run24 := by decide +kernel

private def box36647_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram39_run24.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_6_gram39_run32 : Option (Grid 11) := box36647_6_gram39_run32Rows.map Grid.ofRows
private theorem box36647_6_gram39_run32_eq : (box36647_6_gram39_run24.bind (run row36647Orientation.signs 1 0x2150)) = box36647_6_gram39_run32 := by decide +kernel

private theorem box36647_6_gram39_run : box36647_6_gram38_left.bind (run row36647Orientation.signs 33 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6a4652165869481946194986495649164) = box36647_6_gram39_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6a4652165869481946194986495649164 box36647_6_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6 box36647_6_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x215050977083879280929041821082a980a992a681a68065a984a964986485646052 box36647_6_gram39_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x215050977083879280929041821082a980a9 box36647_6_gram39_run24_eq (box36647_6_gram39_run32_eq))))

def box36647_6_gram39 : Tree 11 := .close 33 0x215050977083879280929041821082a980a992a681a68065a984a96498648564605286a1a06140519041a021502185a682a6a4652165869481946194986495649164
private theorem box36647_6_gram39_checked : box36647_6_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram39_run (by decide +kernel)

private def box36647_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram38_right.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a021502121a682a5a46561949564856491648164))).map Grid.toRows)
private def box36647_6_gram40_run0 : Option (Grid 11) := box36647_6_gram40_run0Rows.map Grid.ofRows
private theorem box36647_6_gram40_run0_eq : (box36647_6_gram38_right.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a021502121a682a5a46561949564856491648164)) = box36647_6_gram40_run0 := by decide +kernel

private def box36647_6_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram40_run0.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a0215021))).map Grid.toRows)
private def box36647_6_gram40_run8 : Option (Grid 11) := box36647_6_gram40_run8Rows.map Grid.ofRows
private theorem box36647_6_gram40_run8_eq : (box36647_6_gram40_run0.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a0215021)) = box36647_6_gram40_run8 := by decide +kernel

private def box36647_6_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram40_run8.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a964986481646052))).map Grid.toRows)
private def box36647_6_gram40_run16 : Option (Grid 11) := box36647_6_gram40_run16Rows.map Grid.ofRows
private theorem box36647_6_gram40_run16_eq : (box36647_6_gram40_run8.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a964986481646052)) = box36647_6_gram40_run16 := by decide +kernel

private def box36647_6_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram40_run16.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a9))).map Grid.toRows)
private def box36647_6_gram40_run24 : Option (Grid 11) := box36647_6_gram40_run24Rows.map Grid.ofRows
private theorem box36647_6_gram40_run24_eq : (box36647_6_gram40_run16.bind (run row36647Orientation.signs 8 0x907570838792506260518290509770838273879280929041821082a9)) = box36647_6_gram40_run24 := by decide +kernel

private def box36647_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram40_run24.bind (run row36647Orientation.signs 6 0x907570838792506260518290))).map Grid.toRows)
private def box36647_6_gram40_run32 : Option (Grid 11) := box36647_6_gram40_run32Rows.map Grid.ofRows
private theorem box36647_6_gram40_run32_eq : (box36647_6_gram40_run24.bind (run row36647Orientation.signs 6 0x907570838792506260518290)) = box36647_6_gram40_run32 := by decide +kernel

private theorem box36647_6_gram40_run : box36647_6_gram38_right.bind (run row36647Orientation.signs 38 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a021502121a682a5a46561949564856491648164) = box36647_6_gram40_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a021502121a682a5a46561949564856491648164 box36647_6_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a0215021 box36647_6_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a964986481646052 box36647_6_gram40_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x907570838792506260518290509770838273879280929041821082a9 box36647_6_gram40_run24_eq (box36647_6_gram40_run32_eq))))

def box36647_6_gram40 : Tree 11 := .close 38 0x907570838792506260518290509770838273879280929041821082a980a992a680658194a96498648164605286a1a0615061405190416041a021502121a682a5a46561949564856491648164
private theorem box36647_6_gram40_checked : box36647_6_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram40_run (by decide +kernel)

def box36647_6_gram38 : Tree 11 := .split 15 0x321031203210a0525061605286a140515021312021658194619498649164 4 6 (-159067640473905) box36647_6_gram39 box36647_6_gram40
private theorem box36647_6_gram38_checked : box36647_6_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram38_run box36647_6_gram38_left_eq box36647_6_gram38_right_eq box36647_6_gram39_checked box36647_6_gram40_checked

def box36647_6_gram34 : Tree 11 := .split 5 0x312043a8a4659154a452 4 6 (-171787356780043) box36647_6_gram35 box36647_6_gram38
private theorem box36647_6_gram34_checked : box36647_6_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram34_run box36647_6_gram34_left_eq box36647_6_gram34_right_eq box36647_6_gram35_checked box36647_6_gram38_checked

private def box36647_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram33_right.bind (run row36647Orientation.signs 5 0x619491549564a4524251))).map Grid.toRows)
private def box36647_6_gram41_run0 : Option (Grid 11) := box36647_6_gram41_run0Rows.map Grid.ofRows
private theorem box36647_6_gram41_run0_eq : (box36647_6_gram33_right.bind (run row36647Orientation.signs 5 0x619491549564a4524251)) = box36647_6_gram41_run0 := by decide +kernel

private theorem box36647_6_gram41_run : box36647_6_gram33_right.bind (run row36647Orientation.signs 5 0x619491549564a4524251) = box36647_6_gram41_run0 :=
  box36647_6_gram41_run0_eq

private def box36647_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram41_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram41_left : Option (Grid 11) := box36647_6_gram41_leftRows.map Grid.ofRows
private theorem box36647_6_gram41_left_eq : splitChild? row36647Orientation.signs box36647_6_gram41_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram41_left := by decide +kernel

private def box36647_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram41_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram41_right : Option (Grid 11) := box36647_6_gram41_rightRows.map Grid.ofRows
private theorem box36647_6_gram41_right_eq : splitChild? row36647Orientation.signs box36647_6_gram41_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram41_right := by decide +kernel

private def box36647_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram41_left.bind (run row36647Orientation.signs 8 0x321031203210312086a4a465216586946154))).map Grid.toRows)
private def box36647_6_gram42_run0 : Option (Grid 11) := box36647_6_gram42_run0Rows.map Grid.ofRows
private theorem box36647_6_gram42_run0_eq : (box36647_6_gram41_left.bind (run row36647Orientation.signs 8 0x321031203210312086a4a465216586946154)) = box36647_6_gram42_run0 := by decide +kernel

private def box36647_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram42_run0.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_6_gram42_run8 : Option (Grid 11) := box36647_6_gram42_run8Rows.map Grid.ofRows
private theorem box36647_6_gram42_run8_eq : (box36647_6_gram42_run0.bind (run row36647Orientation.signs 1 0x3210)) = box36647_6_gram42_run8 := by decide +kernel

private theorem box36647_6_gram42_run : box36647_6_gram41_left.bind (run row36647Orientation.signs 9 0x321031203210312086a4a465216586946154) = box36647_6_gram42_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x321031203210312086a4a465216586946154 box36647_6_gram42_run0_eq (box36647_6_gram42_run8_eq)

private def box36647_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram42_run8 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram42_left : Option (Grid 11) := box36647_6_gram42_leftRows.map Grid.ofRows
private theorem box36647_6_gram42_left_eq : splitChild? row36647Orientation.signs box36647_6_gram42_run8 0 0 4 5 (31870477412518) false = box36647_6_gram42_left := by decide +kernel

private def box36647_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram42_run8 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram42_right : Option (Grid 11) := box36647_6_gram42_rightRows.map Grid.ofRows
private theorem box36647_6_gram42_right_eq : splitChild? row36647Orientation.signs box36647_6_gram42_run8 0 0 4 5 (31870477412518) true = box36647_6_gram42_right := by decide +kernel

private def box36647_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram42_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6819486549154215485a6426595644251))).map Grid.toRows)
private def box36647_6_gram43_run0 : Option (Grid 11) := box36647_6_gram43_run0Rows.map Grid.ofRows
private theorem box36647_6_gram43_run0_eq : (box36647_6_gram42_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6819486549154215485a6426595644251)) = box36647_6_gram43_run0 := by decide +kernel

private def box36647_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram43_run0.bind (run row36647Orientation.signs 5 0x85a686544051502185a6))).map Grid.toRows)
private def box36647_6_gram43_run8 : Option (Grid 11) := box36647_6_gram43_run8Rows.map Grid.ofRows
private theorem box36647_6_gram43_run8_eq : (box36647_6_gram43_run0.bind (run row36647Orientation.signs 5 0x85a686544051502185a6)) = box36647_6_gram43_run8 := by decide +kernel

private theorem box36647_6_gram43_run : box36647_6_gram42_left.bind (run row36647Orientation.signs 13 0x85a686544051502185a6819486549154215485a6426595644251) = box36647_6_gram43_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a686544051502185a6819486549154215485a6426595644251 box36647_6_gram43_run0_eq (box36647_6_gram43_run8_eq)

private def box36647_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram43_run8 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram43_left : Option (Grid 11) := box36647_6_gram43_leftRows.map Grid.ofRows
private theorem box36647_6_gram43_left_eq : splitChild? row36647Orientation.signs box36647_6_gram43_run8 0 0 5 6 (82749342637072) false = box36647_6_gram43_left := by decide +kernel

private def box36647_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram43_run8 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram43_right : Option (Grid 11) := box36647_6_gram43_rightRows.map Grid.ofRows
private theorem box36647_6_gram43_right_eq : splitChild? row36647Orientation.signs box36647_6_gram43_run8 0 0 5 6 (82749342637072) true = box36647_6_gram43_right := by decide +kernel

private def box36647_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram43_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842804192a682a6a9868165a98498648654502185a6a465a2654265216586546154))).map Grid.toRows)
private def box36647_6_gram44_run0 : Option (Grid 11) := box36647_6_gram44_run0Rows.map Grid.ofRows
private theorem box36647_6_gram44_run0_eq : (box36647_6_gram43_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842804192a682a6a9868165a98498648654502185a6a465a2654265216586546154)) = box36647_6_gram44_run0 := by decide +kernel

private def box36647_6_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram44_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842804192a682a6a9868165a98498648654))).map Grid.toRows)
private def box36647_6_gram44_run8 : Option (Grid 11) := box36647_6_gram44_run8Rows.map Grid.ofRows
private theorem box36647_6_gram44_run8_eq : (box36647_6_gram44_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842804192a682a6a9868165a98498648654)) = box36647_6_gram44_run8 := by decide +kernel

private def box36647_6_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram44_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842))).map Grid.toRows)
private def box36647_6_gram44_run16 : Option (Grid 11) := box36647_6_gram44_run16Rows.map Grid.ofRows
private theorem box36647_6_gram44_run16_eq : (box36647_6_gram44_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842)) = box36647_6_gram44_run16 := by decide +kernel

private theorem box36647_6_gram44_run : box36647_6_gram43_left.bind (run row36647Orientation.signs 24 0x72107254715470547083879274929842804192a682a6a9868165a98498648654502185a6a465a2654265216586546154) = box36647_6_gram44_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x72107254715470547083879274929842804192a682a6a9868165a98498648654502185a6a465a2654265216586546154 box36647_6_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x72107254715470547083879274929842804192a682a6a9868165a98498648654 box36647_6_gram44_run8_eq (box36647_6_gram44_run16_eq))

def box36647_6_gram44 : Tree 11 := .close 24 0x72107254715470547083879274929842804192a682a6a9868165a98498648654502185a6a465a2654265216586546154
private theorem box36647_6_gram44_checked : box36647_6_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram44_run (by decide +kernel)

private def box36647_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram43_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a681a6a465a2654265a165216586546154))).map Grid.toRows)
private def box36647_6_gram45_run0 : Option (Grid 11) := box36647_6_gram45_run0Rows.map Grid.ofRows
private theorem box36647_6_gram45_run0_eq : (box36647_6_gram43_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a681a6a465a2654265a165216586546154)) = box36647_6_gram45_run0 := by decide +kernel

private def box36647_6_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram45_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a6))).map Grid.toRows)
private def box36647_6_gram45_run8 : Option (Grid 11) := box36647_6_gram45_run8Rows.map Grid.ofRows
private theorem box36647_6_gram45_run8_eq : (box36647_6_gram45_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a6)) = box36647_6_gram45_run8 := by decide +kernel

private def box36647_6_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram45_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a6))).map Grid.toRows)
private def box36647_6_gram45_run16 : Option (Grid 11) := box36647_6_gram45_run16Rows.map Grid.ofRows
private theorem box36647_6_gram45_run16_eq : (box36647_6_gram45_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a6)) = box36647_6_gram45_run16 := by decide +kernel

private def box36647_6_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram45_run16.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_6_gram45_run24 : Option (Grid 11) := box36647_6_gram45_run24Rows.map Grid.ofRows
private theorem box36647_6_gram45_run24_eq : (box36647_6_gram45_run16.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_6_gram45_run24 := by decide +kernel

private theorem box36647_6_gram45_run : box36647_6_gram43_right.bind (run row36647Orientation.signs 26 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a681a6a465a2654265a165216586546154) = box36647_6_gram45_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a681a6a465a2654265a165216586546154 box36647_6_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a6 box36647_6_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470547083879274929842821092a6 box36647_6_gram45_run16_eq (box36647_6_gram45_run24_eq)))

def box36647_6_gram45 : Tree 11 := .close 26 0x72107254715470547083879274929842821092a682a6a9849864805440518041502185a681a6a465a2654265a165216586546154
private theorem box36647_6_gram45_checked : box36647_6_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram45_run (by decide +kernel)

def box36647_6_gram43 : Tree 11 := .split 13 0x85a686544051502185a6819486549154215485a6426595644251 5 6 (82749342637072) box36647_6_gram44 box36647_6_gram45
private theorem box36647_6_gram43_checked : box36647_6_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram43_run box36647_6_gram43_left_eq box36647_6_gram43_right_eq box36647_6_gram44_checked box36647_6_gram45_checked

private def box36647_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram42_right.bind (run row36647Orientation.signs 7 0x865485a6865485a6865485a64251))).map Grid.toRows)
private def box36647_6_gram46_run0 : Option (Grid 11) := box36647_6_gram46_run0Rows.map Grid.ofRows
private theorem box36647_6_gram46_run0_eq : (box36647_6_gram42_right.bind (run row36647Orientation.signs 7 0x865485a6865485a6865485a64251)) = box36647_6_gram46_run0 := by decide +kernel

private theorem box36647_6_gram46_run : box36647_6_gram42_right.bind (run row36647Orientation.signs 7 0x865485a6865485a6865485a64251) = box36647_6_gram46_run0 :=
  box36647_6_gram46_run0_eq

private def box36647_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram46_run0 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram46_left : Option (Grid 11) := box36647_6_gram46_leftRows.map Grid.ofRows
private theorem box36647_6_gram46_left_eq : splitChild? row36647Orientation.signs box36647_6_gram46_run0 0 0 5 6 (82749342637072) false = box36647_6_gram46_left := by decide +kernel

private def box36647_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram46_run0 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram46_right : Option (Grid 11) := box36647_6_gram46_rightRows.map Grid.ofRows
private theorem box36647_6_gram46_right_eq : splitChild? row36647Orientation.signs box36647_6_gram46_run0 0 0 5 6 (82749342637072) true = box36647_6_gram46_right := by decide +kernel

private def box36647_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram46_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a681a672547492925440515021a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_6_gram47_run0 : Option (Grid 11) := box36647_6_gram47_run0Rows.map Grid.ofRows
private theorem box36647_6_gram47_run0_eq : (box36647_6_gram46_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a681a672547492925440515021a2654265a1652165956461546152)) = box36647_6_gram47_run0 := by decide +kernel

private def box36647_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram47_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a681a67254749292544051))).map Grid.toRows)
private def box36647_6_gram47_run8 : Option (Grid 11) := box36647_6_gram47_run8Rows.map Grid.ofRows
private theorem box36647_6_gram47_run8_eq : (box36647_6_gram47_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a681a67254749292544051)) = box36647_6_gram47_run8 := by decide +kernel

private def box36647_6_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram47_run8.bind (run row36647Orientation.signs 4 0x7210715470837492))).map Grid.toRows)
private def box36647_6_gram47_run16 : Option (Grid 11) := box36647_6_gram47_run16Rows.map Grid.ofRows
private theorem box36647_6_gram47_run16_eq : (box36647_6_gram47_run8.bind (run row36647Orientation.signs 4 0x7210715470837492)) = box36647_6_gram47_run16 := by decide +kernel

private theorem box36647_6_gram47_run : box36647_6_gram46_left.bind (run row36647Orientation.signs 20 0x72107154708374928742804182a681a672547492925440515021a2654265a1652165956461546152) = box36647_6_gram47_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x72107154708374928742804182a681a672547492925440515021a2654265a1652165956461546152 box36647_6_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x72107154708374928742804182a681a67254749292544051 box36647_6_gram47_run8_eq (box36647_6_gram47_run16_eq))

def box36647_6_gram47 : Tree 11 := .close 20 0x72107154708374928742804182a681a672547492925440515021a2654265a1652165956461546152
private theorem box36647_6_gram47_checked : box36647_6_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram47_run (by decide +kernel)

private def box36647_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram46_right.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a1658694956486546154a452645285a6a26542656152))).map Grid.toRows)
private def box36647_6_gram48_run0 : Option (Grid 11) := box36647_6_gram48_run0Rows.map Grid.ofRows
private theorem box36647_6_gram48_run0_eq : (box36647_6_gram46_right.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a1658694956486546154a452645285a6a26542656152)) = box36647_6_gram48_run0 := by decide +kernel

private def box36647_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram48_run0.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a16586949564))).map Grid.toRows)
private def box36647_6_gram48_run8 : Option (Grid 11) := box36647_6_gram48_run8Rows.map Grid.ofRows
private theorem box36647_6_gram48_run8_eq : (box36647_6_gram48_run0.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a16586949564)) = box36647_6_gram48_run8 := by decide +kernel

private def box36647_6_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram48_run8.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a68194865492549154815440515021))).map Grid.toRows)
private def box36647_6_gram48_run16 : Option (Grid 11) := box36647_6_gram48_run16Rows.map Grid.ofRows
private theorem box36647_6_gram48_run16_eq : (box36647_6_gram48_run8.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a6865472547492804185a68194865492549154815440515021)) = box36647_6_gram48_run16 := by decide +kernel

private def box36647_6_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram48_run16.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a68654725474928041))).map Grid.toRows)
private def box36647_6_gram48_run24 : Option (Grid 11) := box36647_6_gram48_run24Rows.map Grid.ofRows
private theorem box36647_6_gram48_run24_eq : (box36647_6_gram48_run16.bind (run row36647Orientation.signs 8 0x321032843184327482737492438243728742821082a68654725474928041)) = box36647_6_gram48_run24 := by decide +kernel

private def box36647_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram48_run24.bind (run row36647Orientation.signs 7 0x3210328431843274827374924382))).map Grid.toRows)
private def box36647_6_gram48_run32 : Option (Grid 11) := box36647_6_gram48_run32Rows.map Grid.ofRows
private theorem box36647_6_gram48_run32_eq : (box36647_6_gram48_run24.bind (run row36647Orientation.signs 7 0x3210328431843274827374924382)) = box36647_6_gram48_run32 := by decide +kernel

private theorem box36647_6_gram48_run : box36647_6_gram46_right.bind (run row36647Orientation.signs 39 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a1658694956486546154a452645285a6a26542656152) = box36647_6_gram48_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a1658694956486546154a452645285a6a26542656152 box36647_6_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a16586949564 box36647_6_gram48_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x321032843184327482737492438243728742821082a6865472547492804185a68194865492549154815440515021 box36647_6_gram48_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x321032843184327482737492438243728742821082a68654725474928041 box36647_6_gram48_run24_eq (box36647_6_gram48_run32_eq))))

def box36647_6_gram48 : Tree 11 := .close 39 0x321032843184327482737492438243728742821082a6865472547492804185a6819486549254915481544051502143a885a681a621a67495a1658694956486546154a452645285a6a26542656152
private theorem box36647_6_gram48_checked : box36647_6_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram48_run (by decide +kernel)

def box36647_6_gram46 : Tree 11 := .split 7 0x865485a6865485a6865485a64251 5 6 (82749342637072) box36647_6_gram47 box36647_6_gram48
private theorem box36647_6_gram46_checked : box36647_6_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram46_run box36647_6_gram46_left_eq box36647_6_gram46_right_eq box36647_6_gram47_checked box36647_6_gram48_checked

def box36647_6_gram42 : Tree 11 := .split 9 0x321031203210312086a4a465216586946154 4 5 (31870477412518) box36647_6_gram43 box36647_6_gram46
private theorem box36647_6_gram42_checked : box36647_6_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram42_run box36647_6_gram42_left_eq box36647_6_gram42_right_eq box36647_6_gram43_checked box36647_6_gram46_checked

private def box36647_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram41_right.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a964986491646154a45264523120426521656194))).map Grid.toRows)
private def box36647_6_gram49_run0 : Option (Grid 11) := box36647_6_gram49_run0Rows.map Grid.ofRows
private theorem box36647_6_gram49_run0_eq : (box36647_6_gram41_right.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a964986491646154a45264523120426521656194)) = box36647_6_gram49_run0 := by decide +kernel

private def box36647_6_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram49_run0.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a9649864))).map Grid.toRows)
private def box36647_6_gram49_run8 : Option (Grid 11) := box36647_6_gram49_run8Rows.map Grid.ofRows
private theorem box36647_6_gram49_run8_eq : (box36647_6_gram49_run0.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a9649864)) = box36647_6_gram49_run8 := by decide +kernel

private def box36647_6_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram49_run8.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a6819498649254))).map Grid.toRows)
private def box36647_6_gram49_run16 : Option (Grid 11) := box36647_6_gram49_run16Rows.map Grid.ofRows
private theorem box36647_6_gram49_run16_eq : (box36647_6_gram49_run8.bind (run row36647Orientation.signs 8 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a6819498649254)) = box36647_6_gram49_run16 := by decide +kernel

private def box36647_6_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram49_run16.bind (run row36647Orientation.signs 8 0x938293729842321082a992867254827374928742725482737492874231203210825472547492))).map Grid.toRows)
private def box36647_6_gram49_run24 : Option (Grid 11) := box36647_6_gram49_run24Rows.map Grid.ofRows
private theorem box36647_6_gram49_run24_eq : (box36647_6_gram49_run16.bind (run row36647Orientation.signs 8 0x938293729842321082a992867254827374928742725482737492874231203210825472547492)) = box36647_6_gram49_run24 := by decide +kernel

private def box36647_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram49_run24.bind (run row36647Orientation.signs 8 0x938293729842321082a9928672548273749287427254))).map Grid.toRows)
private def box36647_6_gram49_run32 : Option (Grid 11) := box36647_6_gram49_run32Rows.map Grid.ofRows
private theorem box36647_6_gram49_run32_eq : (box36647_6_gram49_run24.bind (run row36647Orientation.signs 8 0x938293729842321082a9928672548273749287427254)) = box36647_6_gram49_run32 := by decide +kernel

private def box36647_6_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram49_run32.bind (run row36647Orientation.signs 3 0x938293729842))).map Grid.toRows)
private def box36647_6_gram49_run40 : Option (Grid 11) := box36647_6_gram49_run40Rows.map Grid.ofRows
private theorem box36647_6_gram49_run40_eq : (box36647_6_gram49_run32.bind (run row36647Orientation.signs 3 0x938293729842)) = box36647_6_gram49_run40 := by decide +kernel

private theorem box36647_6_gram49_run : box36647_6_gram41_right.bind (run row36647Orientation.signs 43 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a964986491646154a45264523120426521656194) = box36647_6_gram49_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a964986491646154a45264523120426521656194 box36647_6_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a9649864 box36647_6_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a6819498649254 box36647_6_gram49_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x938293729842321082a992867254827374928742725482737492874231203210825472547492 box36647_6_gram49_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x938293729842321082a9928672548273749287427254 box36647_6_gram49_run32_eq (box36647_6_gram49_run40_eq)))))

def box36647_6_gram49 : Tree 11 := .close 43 0x938293729842321082a99286725482737492874272548273749287423120321082547254749286a185613120321082a681949864925486a195413120321086948194a964986491646154a45264523120426521656194
private theorem box36647_6_gram49_checked : box36647_6_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram49_run (by decide +kernel)

def box36647_6_gram41 : Tree 11 := .split 5 0x619491549564a4524251 4 6 (-171787356780043) box36647_6_gram42 box36647_6_gram49
private theorem box36647_6_gram41_checked : box36647_6_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram41_run box36647_6_gram41_left_eq box36647_6_gram41_right_eq box36647_6_gram42_checked box36647_6_gram49_checked

def box36647_6_gram33 : Tree 11 := .split 5 0x4265615242a6a2652165 4 5 (19150761106380) box36647_6_gram34 box36647_6_gram41
theorem box36647_6_gram33_checked : box36647_6_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram33_run box36647_6_gram33_left_eq box36647_6_gram33_right_eq box36647_6_gram34_checked box36647_6_gram41_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
