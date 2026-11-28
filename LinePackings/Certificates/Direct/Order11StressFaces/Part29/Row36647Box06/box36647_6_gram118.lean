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
private def box36647_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram117_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram118_run0 : Option (Grid 11) := box36647_6_gram118_run0Rows.map Grid.ofRows
private theorem box36647_6_gram118_run0_eq : (box36647_6_gram117_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram118_run0 := by decide +kernel

private theorem box36647_6_gram118_run : box36647_6_gram117_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram118_run0 :=
  box36647_6_gram118_run0_eq

private def box36647_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram118_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram118_left : Option (Grid 11) := box36647_6_gram118_leftRows.map Grid.ofRows
private theorem box36647_6_gram118_left_eq : splitChild? row36647Orientation.signs box36647_6_gram118_run0 0 0 4 5 (19150761106380) false = box36647_6_gram118_left := by decide +kernel

private def box36647_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram118_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram118_right : Option (Grid 11) := box36647_6_gram118_rightRows.map Grid.ofRows
private theorem box36647_6_gram118_right_eq : splitChild? row36647Orientation.signs box36647_6_gram118_run0 0 0 4 5 (19150761106380) true = box36647_6_gram118_right := by decide +kernel

private def box36647_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram118_left.bind (run row36647Orientation.signs 8 0x9154615243a821a6a465619495649154a451))).map Grid.toRows)
private def box36647_6_gram119_run0 : Option (Grid 11) := box36647_6_gram119_run0Rows.map Grid.ofRows
private theorem box36647_6_gram119_run0_eq : (box36647_6_gram118_left.bind (run row36647Orientation.signs 8 0x9154615243a821a6a465619495649154a451)) = box36647_6_gram119_run0 := by decide +kernel

private def box36647_6_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram119_run0.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_6_gram119_run8 : Option (Grid 11) := box36647_6_gram119_run8Rows.map Grid.ofRows
private theorem box36647_6_gram119_run8_eq : (box36647_6_gram119_run0.bind (run row36647Orientation.signs 1 0x9154)) = box36647_6_gram119_run8 := by decide +kernel

private theorem box36647_6_gram119_run : box36647_6_gram118_left.bind (run row36647Orientation.signs 9 0x9154615243a821a6a465619495649154a451) = box36647_6_gram119_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9154615243a821a6a465619495649154a451 box36647_6_gram119_run0_eq (box36647_6_gram119_run8_eq)

private def box36647_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram119_run8 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram119_left : Option (Grid 11) := box36647_6_gram119_leftRows.map Grid.ofRows
private theorem box36647_6_gram119_left_eq : splitChild? row36647Orientation.signs box36647_6_gram119_run8 0 0 4 6 (-171787356780043) false = box36647_6_gram119_left := by decide +kernel

private def box36647_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram119_run8 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram119_right : Option (Grid 11) := box36647_6_gram119_rightRows.map Grid.ofRows
private theorem box36647_6_gram119_right_eq : splitChild? row36647Orientation.signs box36647_6_gram119_run8 0 0 4 6 (-171787356780043) true = box36647_6_gram119_right := by decide +kernel

private def box36647_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram119_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a486946194))).map Grid.toRows)
private def box36647_6_gram120_run0 : Option (Grid 11) := box36647_6_gram120_run0Rows.map Grid.ofRows
private theorem box36647_6_gram120_run0_eq : (box36647_6_gram119_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a486946194)) = box36647_6_gram120_run0 := by decide +kernel

private def box36647_6_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram120_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_6_gram120_run8 : Option (Grid 11) := box36647_6_gram120_run8Rows.map Grid.ofRows
private theorem box36647_6_gram120_run8_eq : (box36647_6_gram120_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_6_gram120_run8 := by decide +kernel

private theorem box36647_6_gram120_run : box36647_6_gram119_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a6865485a686a486946194) = box36647_6_gram120_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a686a486946194 box36647_6_gram120_run0_eq (box36647_6_gram120_run8_eq)

private def box36647_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram120_run8 0 0 5 6 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram120_left : Option (Grid 11) := box36647_6_gram120_leftRows.map Grid.ofRows
private theorem box36647_6_gram120_left_eq : splitChild? row36647Orientation.signs box36647_6_gram120_run8 0 0 5 6 (108188775249349) false = box36647_6_gram120_left := by decide +kernel

private def box36647_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram120_run8 0 0 5 6 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram120_right : Option (Grid 11) := box36647_6_gram120_rightRows.map Grid.ofRows
private theorem box36647_6_gram120_right_eq : splitChild? row36647Orientation.signs box36647_6_gram120_run8 0 0 5 6 (108188775249349) true = box36647_6_gram120_right := by decide +kernel

private def box36647_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram120_left.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a69586a465a26542652165986486546152))).map Grid.toRows)
private def box36647_6_gram121_run0 : Option (Grid 11) := box36647_6_gram121_run0Rows.map Grid.ofRows
private theorem box36647_6_gram121_run0_eq : (box36647_6_gram120_left.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a69586a465a26542652165986486546152)) = box36647_6_gram121_run0 := by decide +kernel

private def box36647_6_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram121_run0.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a6))).map Grid.toRows)
private def box36647_6_gram121_run8 : Option (Grid 11) := box36647_6_gram121_run8Rows.map Grid.ofRows
private theorem box36647_6_gram121_run8_eq : (box36647_6_gram121_run0.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a6)) = box36647_6_gram121_run8 := by decide +kernel

private def box36647_6_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram121_run8.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a9849864))).map Grid.toRows)
private def box36647_6_gram121_run16 : Option (Grid 11) := box36647_6_gram121_run16Rows.map Grid.ofRows
private theorem box36647_6_gram121_run16_eq : (box36647_6_gram121_run8.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a682a674958165806585948194a9849864)) = box36647_6_gram121_run16 := by decide +kernel

private def box36647_6_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram121_run16.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a6))).map Grid.toRows)
private def box36647_6_gram121_run24 : Option (Grid 11) := box36647_6_gram121_run24Rows.map Grid.ofRows
private theorem box36647_6_gram121_run24_eq : (box36647_6_gram121_run16.bind (run row36647Orientation.signs 8 0x807387927042408180418120821092a6)) = box36647_6_gram121_run24 := by decide +kernel

private theorem box36647_6_gram121_run : box36647_6_gram120_left.bind (run row36647Orientation.signs 32 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a69586a465a26542652165986486546152) = box36647_6_gram121_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a69586a465a26542652165986486546152 box36647_6_gram121_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a6 box36647_6_gram121_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x807387927042408180418120821092a682a674958165806585948194a9849864 box36647_6_gram121_run16_eq (box36647_6_gram121_run24_eq)))

def box36647_6_gram121 : Tree 11 := .close 32 0x807387927042408180418120821092a682a674958165806585948194a984986486549154605250614051502185a642a69586a465a26542652165986486546152
private theorem box36647_6_gram121_checked : box36647_6_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram120_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram121_run (by decide +kernel)

private def box36647_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram120_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a642a69586a465a2652165986486546152))).map Grid.toRows)
private def box36647_6_gram122_run0 : Option (Grid 11) := box36647_6_gram122_run0Rows.map Grid.ofRows
private theorem box36647_6_gram122_run0_eq : (box36647_6_gram120_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a642a69586a465a2652165986486546152)) = box36647_6_gram122_run0 := by decide +kernel

private def box36647_6_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram122_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a6))).map Grid.toRows)
private def box36647_6_gram122_run8 : Option (Grid 11) := box36647_6_gram122_run8Rows.map Grid.ofRows
private theorem box36647_6_gram122_run8_eq : (box36647_6_gram122_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a6)) = box36647_6_gram122_run8 := by decide +kernel

private def box36647_6_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram122_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594))).map Grid.toRows)
private def box36647_6_gram122_run16 : Option (Grid 11) := box36647_6_gram122_run16Rows.map Grid.ofRows
private theorem box36647_6_gram122_run16_eq : (box36647_6_gram122_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594)) = box36647_6_gram122_run16 := by decide +kernel

private def box36647_6_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram122_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545042408140515021))).map Grid.toRows)
private def box36647_6_gram122_run24 : Option (Grid 11) := box36647_6_gram122_run24Rows.map Grid.ofRows
private theorem box36647_6_gram122_run24_eq : (box36647_6_gram122_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084508480545042408140515021)) = box36647_6_gram122_run24 := by decide +kernel

private def box36647_6_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram122_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_6_gram122_run32 : Option (Grid 11) := box36647_6_gram122_run32Rows.map Grid.ofRows
private theorem box36647_6_gram122_run32_eq : (box36647_6_gram122_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_6_gram122_run32 := by decide +kernel

private theorem box36647_6_gram122_run : box36647_6_gram120_right.bind (run row36647Orientation.signs 33 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a642a69586a465a2652165986486546152) = box36647_6_gram122_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a642a69586a465a2652165986486546152 box36647_6_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a6 box36647_6_gram122_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594 box36647_6_gram122_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a065a084508480545042408140515021 box36647_6_gram122_run24_eq (box36647_6_gram122_run32_eq))))

def box36647_6_gram122 : Tree 11 := .close 33 0x40a8a065a08450848054504240814051502121808120821085a682a6816580658594819498648654915460525061502185a642a69586a465a2652165986486546152
private theorem box36647_6_gram122_checked : box36647_6_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram122_run (by decide +kernel)

def box36647_6_gram120 : Tree 11 := .split 10 0x85a6865485a6865485a6865485a686a486946194 5 6 (108188775249349) box36647_6_gram121 box36647_6_gram122
private theorem box36647_6_gram120_checked : box36647_6_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram119_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram120_run box36647_6_gram120_left_eq box36647_6_gram120_right_eq box36647_6_gram121_checked box36647_6_gram122_checked

private def box36647_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram119_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312032106052506131203210605286a1405150213120a16521658194619498649164))).map Grid.toRows)
private def box36647_6_gram123_run0 : Option (Grid 11) := box36647_6_gram123_run0Rows.map Grid.ofRows
private theorem box36647_6_gram123_run0_eq : (box36647_6_gram119_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312032106052506131203210605286a1405150213120a16521658194619498649164)) = box36647_6_gram123_run0 := by decide +kernel

private def box36647_6_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram123_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210312032106052506131203210605286a14051))).map Grid.toRows)
private def box36647_6_gram123_run8 : Option (Grid 11) := box36647_6_gram123_run8Rows.map Grid.ofRows
private theorem box36647_6_gram123_run8_eq : (box36647_6_gram123_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210312032106052506131203210605286a14051)) = box36647_6_gram123_run8 := by decide +kernel

private def box36647_6_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram123_run8.bind (run row36647Orientation.signs 6 0x321031203210312032103120))).map Grid.toRows)
private def box36647_6_gram123_run16 : Option (Grid 11) := box36647_6_gram123_run16Rows.map Grid.ofRows
private theorem box36647_6_gram123_run16_eq : (box36647_6_gram123_run8.bind (run row36647Orientation.signs 6 0x321031203210312032103120)) = box36647_6_gram123_run16 := by decide +kernel

private theorem box36647_6_gram123_run : box36647_6_gram119_right.bind (run row36647Orientation.signs 22 0x32103120321031203210312032106052506131203210605286a1405150213120a16521658194619498649164) = box36647_6_gram123_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x32103120321031203210312032106052506131203210605286a1405150213120a16521658194619498649164 box36647_6_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x32103120321031203210312032106052506131203210605286a14051 box36647_6_gram123_run8_eq (box36647_6_gram123_run16_eq))

private def box36647_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram123_run16 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram123_left : Option (Grid 11) := box36647_6_gram123_leftRows.map Grid.ofRows
private theorem box36647_6_gram123_left_eq : splitChild? row36647Orientation.signs box36647_6_gram123_run16 0 0 4 6 (-159067640473905) false = box36647_6_gram123_left := by decide +kernel

private def box36647_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram123_run16 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram123_right : Option (Grid 11) := box36647_6_gram123_rightRows.map Grid.ofRows
private theorem box36647_6_gram123_right_eq : splitChild? row36647Orientation.signs box36647_6_gram123_run16 0 0 4 6 (-159067640473905) true = box36647_6_gram123_right := by decide +kernel

private def box36647_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram123_left.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265a1652165869481946194986495649164))).map Grid.toRows)
private def box36647_6_gram124_run0 : Option (Grid 11) := box36647_6_gram124_run0Rows.map Grid.ofRows
private theorem box36647_6_gram124_run0_eq : (box36647_6_gram123_left.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265a1652165869481946194986495649164)) = box36647_6_gram124_run0 := by decide +kernel

private def box36647_6_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run0.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265))).map Grid.toRows)
private def box36647_6_gram124_run8 : Option (Grid 11) := box36647_6_gram124_run8Rows.map Grid.ofRows
private theorem box36647_6_gram124_run8_eq : (box36647_6_gram124_run0.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265)) = box36647_6_gram124_run8 := by decide +kernel

private def box36647_6_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run8.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a96498649254))).map Grid.toRows)
private def box36647_6_gram124_run16 : Option (Grid 11) := box36647_6_gram124_run16Rows.map Grid.ofRows
private theorem box36647_6_gram124_run16_eq : (box36647_6_gram124_run8.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a96498649254)) = box36647_6_gram124_run16 := by decide +kernel

private def box36647_6_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run16.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a6))).map Grid.toRows)
private def box36647_6_gram124_run24 : Option (Grid 11) := box36647_6_gram124_run24Rows.map Grid.ofRows
private theorem box36647_6_gram124_run24_eq : (box36647_6_gram124_run16.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a6)) = box36647_6_gram124_run24 := by decide +kernel

private def box36647_6_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run24.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6))).map Grid.toRows)
private def box36647_6_gram124_run32 : Option (Grid 11) := box36647_6_gram124_run32Rows.map Grid.ofRows
private theorem box36647_6_gram124_run32_eq : (box36647_6_gram124_run24.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6)) = box36647_6_gram124_run32 := by decide +kernel

private def box36647_6_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run32.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a98498648654987387538792938293728542))).map Grid.toRows)
private def box36647_6_gram124_run40 : Option (Grid 11) := box36647_6_gram124_run40Rows.map Grid.ofRows
private theorem box36647_6_gram124_run40_eq : (box36647_6_gram124_run32.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a98498648654987387538792938293728542)) = box36647_6_gram124_run40 := by decide +kernel

private def box36647_6_gram124_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run40.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a984))).map Grid.toRows)
private def box36647_6_gram124_run48 : Option (Grid 11) := box36647_6_gram124_run48Rows.map Grid.ofRows
private theorem box36647_6_gram124_run48_eq : (box36647_6_gram124_run40.bind (run row36647Orientation.signs 8 0x52a8a29885a692a682a6a986a286928686a58694a984)) = box36647_6_gram124_run48 := by decide +kernel

private def box36647_6_gram124_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram124_run48.bind (run row36647Orientation.signs 3 0x52a8a29885a6))).map Grid.toRows)
private def box36647_6_gram124_run56 : Option (Grid 11) := box36647_6_gram124_run56Rows.map Grid.ofRows
private theorem box36647_6_gram124_run56_eq : (box36647_6_gram124_run48.bind (run row36647Orientation.signs 3 0x52a8a29885a6)) = box36647_6_gram124_run56 := by decide +kernel

private theorem box36647_6_gram124_run : box36647_6_gram123_left.bind (run row36647Orientation.signs 59 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265a1652165869481946194986495649164) = box36647_6_gram124_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265a1652165869481946194986495649164 box36647_6_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265 box36647_6_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a96498649254 box36647_6_gram124_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a6 box36647_6_gram124_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6 box36647_6_gram124_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x52a8a29885a692a682a6a986a286928686a58694a98498648654987387538792938293728542 box36647_6_gram124_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x52a8a29885a692a682a6a986a286928686a58694a984 box36647_6_gram124_run48_eq (box36647_6_gram124_run56_eq)))))))

def box36647_6_gram124 : Tree 11 := .close 59 0x52a8a29885a692a682a6a986a286928686a58694a9849864865498738753879293829372854253423251823031205397329785a682a6928698648654809293824382821085a692a682a681a68194a984a9649864925486a180619041804142a681a6a4654265a1652165869481946194986495649164
private theorem box36647_6_gram124_checked : box36647_6_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram123_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram124_run (by decide +kernel)

private def box36647_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram123_right.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a16521656194956491648164605250616041))).map Grid.toRows)
private def box36647_6_gram125_run0 : Option (Grid 11) := box36647_6_gram125_run0Rows.map Grid.ofRows
private theorem box36647_6_gram125_run0_eq : (box36647_6_gram123_right.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a16521656194956491648164605250616041)) = box36647_6_gram125_run0 := by decide +kernel

private def box36647_6_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram125_run0.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a165))).map Grid.toRows)
private def box36647_6_gram125_run8 : Option (Grid 11) := box36647_6_gram125_run8Rows.map Grid.ofRows
private theorem box36647_6_gram125_run8_eq : (box36647_6_gram125_run0.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a165)) = box36647_6_gram125_run8 := by decide +kernel

private def box36647_6_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram125_run8.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a1806150614061))).map Grid.toRows)
private def box36647_6_gram125_run16 : Option (Grid 11) := box36647_6_gram125_run16Rows.map Grid.ofRows
private theorem box36647_6_gram125_run16_eq : (box36647_6_gram125_run8.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a1806150614061)) = box36647_6_gram125_run16 := by decide +kernel

private def box36647_6_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram125_run16.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084))).map Grid.toRows)
private def box36647_6_gram125_run24 : Option (Grid 11) := box36647_6_gram125_run24Rows.map Grid.ofRows
private theorem box36647_6_gram125_run24_eq : (box36647_6_gram125_run16.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084)) = box36647_6_gram125_run24 := by decide +kernel

private def box36647_6_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram125_run24.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a0625062))).map Grid.toRows)
private def box36647_6_gram125_run32 : Option (Grid 11) := box36647_6_gram125_run32Rows.map Grid.ofRows
private theorem box36647_6_gram125_run32_eq : (box36647_6_gram125_run24.bind (run row36647Orientation.signs 8 0xa02121a0a120a098907570838092a0625062)) = box36647_6_gram125_run32 := by decide +kernel

private def box36647_6_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram125_run32.bind (run row36647Orientation.signs 1 0xa021))).map Grid.toRows)
private def box36647_6_gram125_run40 : Option (Grid 11) := box36647_6_gram125_run40Rows.map Grid.ofRows
private theorem box36647_6_gram125_run40_eq : (box36647_6_gram125_run32.bind (run row36647Orientation.signs 1 0xa021)) = box36647_6_gram125_run40 := by decide +kernel

private theorem box36647_6_gram125_run : box36647_6_gram123_right.bind (run row36647Orientation.signs 41 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a16521656194956491648164605250616041) = box36647_6_gram125_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a16521656194956491648164605250616041 box36647_6_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a165 box36647_6_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a1806150614061 box36647_6_gram125_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084 box36647_6_gram125_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa02121a0a120a098907570838092a0625062 box36647_6_gram125_run32_eq (box36647_6_gram125_run40_eq)))))

def box36647_6_gram125 : Tree 11 := .close 41 0xa02121a0a120a098907570838092a062506260528742904160418210421082a9a084a96498648164925486a180615061406140516041502142a682a57495a465a16521656194956491648164605250616041
private theorem box36647_6_gram125_checked : box36647_6_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram123_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram125_run (by decide +kernel)

def box36647_6_gram123 : Tree 11 := .split 22 0x32103120321031203210312032106052506131203210605286a1405150213120a16521658194619498649164 4 6 (-159067640473905) box36647_6_gram124 box36647_6_gram125
private theorem box36647_6_gram123_checked : box36647_6_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram119_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram123_run box36647_6_gram123_left_eq box36647_6_gram123_right_eq box36647_6_gram124_checked box36647_6_gram125_checked

def box36647_6_gram119 : Tree 11 := .split 9 0x9154615243a821a6a465619495649154a451 4 6 (-171787356780043) box36647_6_gram120 box36647_6_gram123
private theorem box36647_6_gram119_checked : box36647_6_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram118_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram119_run box36647_6_gram119_left_eq box36647_6_gram119_right_eq box36647_6_gram120_checked box36647_6_gram123_checked

private def box36647_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram118_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_6_gram126_run0 : Option (Grid 11) := box36647_6_gram126_run0Rows.map Grid.ofRows
private theorem box36647_6_gram126_run0_eq : (box36647_6_gram118_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_6_gram126_run0 := by decide +kernel

private theorem box36647_6_gram126_run : box36647_6_gram118_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_6_gram126_run0 :=
  box36647_6_gram126_run0_eq

private def box36647_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram126_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram126_left : Option (Grid 11) := box36647_6_gram126_leftRows.map Grid.ofRows
private theorem box36647_6_gram126_left_eq : splitChild? row36647Orientation.signs box36647_6_gram126_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram126_left := by decide +kernel

private def box36647_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram126_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram126_right : Option (Grid 11) := box36647_6_gram126_rightRows.map Grid.ofRows
private theorem box36647_6_gram126_right_eq : splitChild? row36647Orientation.signs box36647_6_gram126_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram126_right := by decide +kernel

private def box36647_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram126_left.bind (run row36647Orientation.signs 8 0x31203210a052502121544251312042a6a465216561949154615221a6a496869461949564))).map Grid.toRows)
private def box36647_6_gram127_run0 : Option (Grid 11) := box36647_6_gram127_run0Rows.map Grid.ofRows
private theorem box36647_6_gram127_run0_eq : (box36647_6_gram126_left.bind (run row36647Orientation.signs 8 0x31203210a052502121544251312042a6a465216561949154615221a6a496869461949564)) = box36647_6_gram127_run0 := by decide +kernel

private def box36647_6_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram127_run0.bind (run row36647Orientation.signs 8 0x31203210a052502121544251312042a6a4652165))).map Grid.toRows)
private def box36647_6_gram127_run8 : Option (Grid 11) := box36647_6_gram127_run8Rows.map Grid.ofRows
private theorem box36647_6_gram127_run8_eq : (box36647_6_gram127_run0.bind (run row36647Orientation.signs 8 0x31203210a052502121544251312042a6a4652165)) = box36647_6_gram127_run8 := by decide +kernel

private def box36647_6_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram127_run8.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_6_gram127_run16 : Option (Grid 11) := box36647_6_gram127_run16Rows.map Grid.ofRows
private theorem box36647_6_gram127_run16_eq : (box36647_6_gram127_run8.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_6_gram127_run16 := by decide +kernel

private theorem box36647_6_gram127_run : box36647_6_gram126_left.bind (run row36647Orientation.signs 18 0x31203210a052502121544251312042a6a465216561949154615221a6a496869461949564) = box36647_6_gram127_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x31203210a052502121544251312042a6a465216561949154615221a6a496869461949564 box36647_6_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x31203210a052502121544251312042a6a4652165 box36647_6_gram127_run8_eq (box36647_6_gram127_run16_eq))

private def box36647_6_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram127_run16 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram127_left : Option (Grid 11) := box36647_6_gram127_leftRows.map Grid.ofRows
private theorem box36647_6_gram127_left_eq : splitChild? row36647Orientation.signs box36647_6_gram127_run16 0 0 4 5 (31870477412518) false = box36647_6_gram127_left := by decide +kernel

private def box36647_6_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram127_run16 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram127_right : Option (Grid 11) := box36647_6_gram127_rightRows.map Grid.ofRows
private theorem box36647_6_gram127_right_eq : splitChild? row36647Orientation.signs box36647_6_gram127_run16 0 0 4 5 (31870477412518) true = box36647_6_gram127_right := by decide +kernel

private def box36647_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram127_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654502186a4215443a885a642a6a46542513210))).map Grid.toRows)
private def box36647_6_gram128_run0 : Option (Grid 11) := box36647_6_gram128_run0Rows.map Grid.ofRows
private theorem box36647_6_gram128_run0_eq : (box36647_6_gram127_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654502186a4215443a885a642a6a46542513210)) = box36647_6_gram128_run0 := by decide +kernel

private def box36647_6_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram128_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686545021))).map Grid.toRows)
private def box36647_6_gram128_run8 : Option (Grid 11) := box36647_6_gram128_run8Rows.map Grid.ofRows
private theorem box36647_6_gram128_run8_eq : (box36647_6_gram128_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686545021)) = box36647_6_gram128_run8 := by decide +kernel

private def box36647_6_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram128_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_6_gram128_run16 : Option (Grid 11) := box36647_6_gram128_run16Rows.map Grid.ofRows
private theorem box36647_6_gram128_run16_eq : (box36647_6_gram128_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_6_gram128_run16 := by decide +kernel

private theorem box36647_6_gram128_run : box36647_6_gram127_left.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a6865485a68654502186a4215443a885a642a6a46542513210) = box36647_6_gram128_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a68654502186a4215443a885a642a6a46542513210 box36647_6_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a686545021 box36647_6_gram128_run8_eq (box36647_6_gram128_run16_eq))

private def box36647_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram128_run16 0 0 5 6 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram128_left : Option (Grid 11) := box36647_6_gram128_leftRows.map Grid.ofRows
private theorem box36647_6_gram128_left_eq : splitChild? row36647Orientation.signs box36647_6_gram128_run16 0 0 5 6 (108188775249349) false = box36647_6_gram128_left := by decide +kernel

private def box36647_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram128_run16 0 0 5 6 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram128_right : Option (Grid 11) := box36647_6_gram128_rightRows.map Grid.ofRows
private theorem box36647_6_gram128_right_eq : splitChild? row36647Orientation.signs box36647_6_gram128_run16 0 0 5 6 (108188775249349) true = box36647_6_gram128_right := by decide +kernel

private def box36647_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram128_left.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a26542652165956485648654615461526052))).map Grid.toRows)
private def box36647_6_gram129_run0 : Option (Grid 11) := box36647_6_gram129_run0Rows.map Grid.ofRows
private theorem box36647_6_gram129_run0_eq : (box36647_6_gram128_left.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a26542652165956485648654615461526052)) = box36647_6_gram129_run0 := by decide +kernel

private def box36647_6_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram129_run0.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a265))).map Grid.toRows)
private def box36647_6_gram129_run8 : Option (Grid 11) := box36647_6_gram129_run8Rows.map Grid.ofRows
private theorem box36647_6_gram129_run8_eq : (box36647_6_gram129_run0.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a265)) = box36647_6_gram129_run8 := by decide +kernel

private def box36647_6_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram129_run8.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154))).map Grid.toRows)
private def box36647_6_gram129_run16 : Option (Grid 11) := box36647_6_gram129_run16Rows.map Grid.ofRows
private theorem box36647_6_gram129_run16_eq : (box36647_6_gram129_run8.bind (run row36647Orientation.signs 8 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154)) = box36647_6_gram129_run16 := by decide +kernel

private def box36647_6_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram129_run16.bind (run row36647Orientation.signs 8 0x823082a632748654725474924382804181208210))).map Grid.toRows)
private def box36647_6_gram129_run24 : Option (Grid 11) := box36647_6_gram129_run24Rows.map Grid.ofRows
private theorem box36647_6_gram129_run24_eq : (box36647_6_gram129_run16.bind (run row36647Orientation.signs 8 0x823082a632748654725474924382804181208210)) = box36647_6_gram129_run24 := by decide +kernel

private def box36647_6_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram129_run24.bind (run row36647Orientation.signs 2 0x823082a6))).map Grid.toRows)
private def box36647_6_gram129_run32 : Option (Grid 11) := box36647_6_gram129_run32Rows.map Grid.ofRows
private theorem box36647_6_gram129_run32_eq : (box36647_6_gram129_run24.bind (run row36647Orientation.signs 2 0x823082a6)) = box36647_6_gram129_run32 := by decide +kernel

private theorem box36647_6_gram129_run : box36647_6_gram128_left.bind (run row36647Orientation.signs 34 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a26542652165956485648654615461526052) = box36647_6_gram129_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a26542652165956485648654615461526052 box36647_6_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a265 box36647_6_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154 box36647_6_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x823082a632748654725474924382804181208210 box36647_6_gram129_run24_eq (box36647_6_gram129_run32_eq))))

def box36647_6_gram129 : Tree 11 := .close 34 0x823082a63274865472547492438280418120821085a692a682a680658194a98486549154605250614051502185a681a6a465a26542652165956485648654615461526052
private theorem box36647_6_gram129_checked : box36647_6_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram128_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram129_run (by decide +kernel)

private def box36647_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram128_right.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a681a6a265426521658694615464526152))).map Grid.toRows)
private def box36647_6_gram130_run0 : Option (Grid 11) := box36647_6_gram130_run0Rows.map Grid.ofRows
private theorem box36647_6_gram130_run0_eq : (box36647_6_gram128_right.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a681a6a265426521658694615464526152)) = box36647_6_gram130_run0 := by decide +kernel

private def box36647_6_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram130_run0.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a6))).map Grid.toRows)
private def box36647_6_gram130_run8 : Option (Grid 11) := box36647_6_gram130_run8Rows.map Grid.ofRows
private theorem box36647_6_gram130_run8_eq : (box36647_6_gram130_run0.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a6)) = box36647_6_gram130_run8 := by decide +kernel

private def box36647_6_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram130_run8.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065))).map Grid.toRows)
private def box36647_6_gram130_run16 : Option (Grid 11) := box36647_6_gram130_run16Rows.map Grid.ofRows
private theorem box36647_6_gram130_run16_eq : (box36647_6_gram130_run8.bind (run row36647Orientation.signs 8 0x40a84085a084508440818041a0218120821085a682a6a465a1658065)) = box36647_6_gram130_run16 := by decide +kernel

private def box36647_6_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram130_run16.bind (run row36647Orientation.signs 6 0x40a84085a084508440818041))).map Grid.toRows)
private def box36647_6_gram130_run24 : Option (Grid 11) := box36647_6_gram130_run24Rows.map Grid.ofRows
private theorem box36647_6_gram130_run24_eq : (box36647_6_gram130_run16.bind (run row36647Orientation.signs 6 0x40a84085a084508440818041)) = box36647_6_gram130_run24 := by decide +kernel

private theorem box36647_6_gram130_run : box36647_6_gram128_right.bind (run row36647Orientation.signs 30 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a681a6a265426521658694615464526152) = box36647_6_gram130_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a681a6a265426521658694615464526152 box36647_6_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a6 box36647_6_gram130_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a084508440818041a0218120821085a682a6a465a1658065 box36647_6_gram130_run16_eq (box36647_6_gram130_run24_eq)))

def box36647_6_gram130 : Tree 11 := .close 30 0x40a84085a084508440818041a0218120821085a682a6a465a1658065869486546452605250614051502185a681a6a265426521658694615464526152
private theorem box36647_6_gram130_checked : box36647_6_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram130_run (by decide +kernel)

def box36647_6_gram128 : Tree 11 := .split 17 0x85a6865485a6865485a6865485a68654502186a4215443a885a642a6a46542513210 5 6 (108188775249349) box36647_6_gram129 box36647_6_gram130
private theorem box36647_6_gram128_checked : box36647_6_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram127_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram128_run box36647_6_gram128_left_eq box36647_6_gram128_right_eq box36647_6_gram129_checked box36647_6_gram130_checked

private def box36647_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram127_right.bind (run row36647Orientation.signs 3 0x426542513210))).map Grid.toRows)
private def box36647_6_gram131_run0 : Option (Grid 11) := box36647_6_gram131_run0Rows.map Grid.ofRows
private theorem box36647_6_gram131_run0_eq : (box36647_6_gram127_right.bind (run row36647Orientation.signs 3 0x426542513210)) = box36647_6_gram131_run0 := by decide +kernel

private theorem box36647_6_gram131_run : box36647_6_gram127_right.bind (run row36647Orientation.signs 3 0x426542513210) = box36647_6_gram131_run0 :=
  box36647_6_gram131_run0_eq

private def box36647_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram131_run0 0 0 5 6 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram131_left : Option (Grid 11) := box36647_6_gram131_leftRows.map Grid.ofRows
private theorem box36647_6_gram131_left_eq : splitChild? row36647Orientation.signs box36647_6_gram131_run0 0 0 5 6 (108188775249349) false = box36647_6_gram131_left := by decide +kernel

private def box36647_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram131_run0 0 0 5 6 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram131_right : Option (Grid 11) := box36647_6_gram131_rightRows.map Grid.ofRows
private theorem box36647_6_gram131_right_eq : splitChild? row36647Orientation.signs box36647_6_gram131_run0 0 0 5 6 (108188775249349) true = box36647_6_gram131_right := by decide +kernel

private def box36647_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram131_left.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a452645240515021a265426521659564615464526152))).map Grid.toRows)
private def box36647_6_gram132_run0 : Option (Grid 11) := box36647_6_gram132_run0Rows.map Grid.ofRows
private theorem box36647_6_gram132_run0_eq : (box36647_6_gram131_left.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a452645240515021a265426521659564615464526152)) = box36647_6_gram132_run0 := by decide +kernel

private def box36647_6_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run0.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a45264524051))).map Grid.toRows)
private def box36647_6_gram132_run8 : Option (Grid 11) := box36647_6_gram132_run8Rows.map Grid.ofRows
private theorem box36647_6_gram132_run8_eq : (box36647_6_gram132_run0.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a45264524051)) = box36647_6_gram132_run8 := by decide +kernel

private def box36647_6_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run8.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a165))).map Grid.toRows)
private def box36647_6_gram132_run16 : Option (Grid 11) := box36647_6_gram132_run16Rows.map Grid.ofRows
private theorem box36647_6_gram132_run16_eq : (box36647_6_gram132_run8.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a165)) = box36647_6_gram132_run16 := by decide +kernel

private def box36647_6_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run16.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492))).map Grid.toRows)
private def box36647_6_gram132_run24 : Option (Grid 11) := box36647_6_gram132_run24Rows.map Grid.ofRows
private theorem box36647_6_gram132_run24_eq : (box36647_6_gram132_run16.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492)) = box36647_6_gram132_run24 := by decide +kernel

private def box36647_6_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run24.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a6869493843274986495648654725470837492438264528742804181208210))).map Grid.toRows)
private def box36647_6_gram132_run32 : Option (Grid 11) := box36647_6_gram132_run32Rows.map Grid.ofRows
private theorem box36647_6_gram132_run32_eq : (box36647_6_gram132_run24.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a6869493843274986495648654725470837492438264528742804181208210)) = box36647_6_gram132_run32 := by decide +kernel

private def box36647_6_gram132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run32.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a68694938432749864956486547254))).map Grid.toRows)
private def box36647_6_gram132_run40 : Option (Grid 11) := box36647_6_gram132_run40Rows.map Grid.ofRows
private theorem box36647_6_gram132_run40_eq : (box36647_6_gram132_run32.bind (run row36647Orientation.signs 8 0x873287617651325182308720812071203120539782a68694938432749864956486547254)) = box36647_6_gram132_run40 := by decide +kernel

private def box36647_6_gram132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run40.bind (run row36647Orientation.signs 8 0x8732876176513251823087208120712031205397))).map Grid.toRows)
private def box36647_6_gram132_run48 : Option (Grid 11) := box36647_6_gram132_run48Rows.map Grid.ofRows
private theorem box36647_6_gram132_run48_eq : (box36647_6_gram132_run40.bind (run row36647Orientation.signs 8 0x8732876176513251823087208120712031205397)) = box36647_6_gram132_run48 := by decide +kernel

private def box36647_6_gram132_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram132_run48.bind (run row36647Orientation.signs 2 0x87328761))).map Grid.toRows)
private def box36647_6_gram132_run56 : Option (Grid 11) := box36647_6_gram132_run56Rows.map Grid.ofRows
private theorem box36647_6_gram132_run56_eq : (box36647_6_gram132_run48.bind (run row36647Orientation.signs 2 0x87328761)) = box36647_6_gram132_run56 := by decide +kernel

private theorem box36647_6_gram132_run : box36647_6_gram131_left.bind (run row36647Orientation.signs 58 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a452645240515021a265426521659564615464526152) = box36647_6_gram132_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a452645240515021a265426521659564615464526152 box36647_6_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a45264524051 box36647_6_gram132_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a165 box36647_6_gram132_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492 box36647_6_gram132_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x873287617651325182308720812071203120539782a6869493843274986495648654725470837492438264528742804181208210 box36647_6_gram132_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x873287617651325182308720812071203120539782a68694938432749864956486547254 box36647_6_gram132_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x8732876176513251823087208120712031205397 box36647_6_gram132_run48_eq (box36647_6_gram132_run56_eq)))))))

def box36647_6_gram132 : Tree 11 := .close 58 0x873287617651325182308720812071203120539782a686949384327498649564865472547083749243826452874280418120821043a885a682a642a68654925472547492a452804185a642a681a67495a465a16586a48694956492546154a452645240515021a265426521659564615464526152
private theorem box36647_6_gram132_checked : box36647_6_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram131_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram132_run (by decide +kernel)

private def box36647_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram131_right.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021a2654265216598649564615464526152))).map Grid.toRows)
private def box36647_6_gram133_run0 : Option (Grid 11) := box36647_6_gram133_run0Rows.map Grid.ofRows
private theorem box36647_6_gram133_run0_eq : (box36647_6_gram131_right.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021a2654265216598649564615464526152)) = box36647_6_gram133_run0 := by decide +kernel

private def box36647_6_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram133_run0.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021))).map Grid.toRows)
private def box36647_6_gram133_run8 : Option (Grid 11) := box36647_6_gram133_run8Rows.map Grid.ofRows
private theorem box36647_6_gram133_run8_eq : (box36647_6_gram133_run0.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021)) = box36647_6_gram133_run8 := by decide +kernel

private def box36647_6_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram133_run8.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165))).map Grid.toRows)
private def box36647_6_gram133_run16 : Option (Grid 11) := box36647_6_gram133_run16Rows.map Grid.ofRows
private theorem box36647_6_gram133_run16_eq : (box36647_6_gram133_run8.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165)) = box36647_6_gram133_run16 := by decide +kernel

private def box36647_6_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram133_run16.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a084865460524081))).map Grid.toRows)
private def box36647_6_gram133_run24 : Option (Grid 11) := box36647_6_gram133_run24Rows.map Grid.ofRows
private theorem box36647_6_gram133_run24_eq : (box36647_6_gram133_run16.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a084865460524081)) = box36647_6_gram133_run24 := by decide +kernel

private def box36647_6_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram133_run24.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120))).map Grid.toRows)
private def box36647_6_gram133_run32 : Option (Grid 11) := box36647_6_gram133_run32Rows.map Grid.ofRows
private theorem box36647_6_gram133_run32_eq : (box36647_6_gram133_run24.bind (run row36647Orientation.signs 8 0x40a8a49840858065508498548654605285424081a96150618120)) = box36647_6_gram133_run32 := by decide +kernel

private def box36647_6_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram133_run32.bind (run row36647Orientation.signs 5 0x40a8a498408580655084))).map Grid.toRows)
private def box36647_6_gram133_run40 : Option (Grid 11) := box36647_6_gram133_run40Rows.map Grid.ofRows
private theorem box36647_6_gram133_run40_eq : (box36647_6_gram133_run32.bind (run row36647Orientation.signs 5 0x40a8a498408580655084)) = box36647_6_gram133_run40 := by decide +kernel

private theorem box36647_6_gram133_run : box36647_6_gram131_right.bind (run row36647Orientation.signs 45 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021a2654265216598649564615464526152) = box36647_6_gram133_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021a2654265216598649564615464526152 box36647_6_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021 box36647_6_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165 box36647_6_gram133_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a084865460524081 box36647_6_gram133_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a49840858065508498548654605285424081a96150618120 box36647_6_gram133_run32_eq (box36647_6_gram133_run40_eq)))))

def box36647_6_gram133 : Tree 11 := .close 45 0x40a8a49840858065508498548654605285424081a96150618120821085a682a69184a08486546052408140518041a021502185a681a6a465a165216586a486946154a452645240515021a2654265216598649564615464526152
private theorem box36647_6_gram133_checked : box36647_6_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram131_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram133_run (by decide +kernel)

def box36647_6_gram131 : Tree 11 := .split 3 0x426542513210 5 6 (108188775249349) box36647_6_gram132 box36647_6_gram133
private theorem box36647_6_gram131_checked : box36647_6_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram127_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram131_run box36647_6_gram131_left_eq box36647_6_gram131_right_eq box36647_6_gram132_checked box36647_6_gram133_checked

def box36647_6_gram127 : Tree 11 := .split 18 0x31203210a052502121544251312042a6a465216561949154615221a6a496869461949564 4 5 (31870477412518) box36647_6_gram128 box36647_6_gram131
private theorem box36647_6_gram127_checked : box36647_6_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram127_run box36647_6_gram127_left_eq box36647_6_gram127_right_eq box36647_6_gram128_checked box36647_6_gram131_checked

private def box36647_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram126_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194))).map Grid.toRows)
private def box36647_6_gram134_run0 : Option (Grid 11) := box36647_6_gram134_run0Rows.map Grid.ofRows
private theorem box36647_6_gram134_run0_eq : (box36647_6_gram126_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194)) = box36647_6_gram134_run0 := by decide +kernel

private def box36647_6_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram134_run0.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_6_gram134_run8 : Option (Grid 11) := box36647_6_gram134_run8Rows.map Grid.ofRows
private theorem box36647_6_gram134_run8_eq : (box36647_6_gram134_run0.bind (run row36647Orientation.signs 1 0x6154)) = box36647_6_gram134_run8 := by decide +kernel

private theorem box36647_6_gram134_run : box36647_6_gram126_right.bind (run row36647Orientation.signs 9 0x6154546261526542425142a621a6a4656194) = box36647_6_gram134_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6154546261526542425142a621a6a4656194 box36647_6_gram134_run0_eq (box36647_6_gram134_run8_eq)

def box36647_6_gram134 : Tree 11 := .close 9 0x6154546261526542425142a621a6a4656194
private theorem box36647_6_gram134_checked : box36647_6_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram134_run (by decide +kernel)

def box36647_6_gram126 : Tree 11 := .split 2 0x91549564 4 6 (-171787356780043) box36647_6_gram127 box36647_6_gram134
private theorem box36647_6_gram126_checked : box36647_6_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram118_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram126_run box36647_6_gram126_left_eq box36647_6_gram126_right_eq box36647_6_gram127_checked box36647_6_gram134_checked

def box36647_6_gram118 : Tree 11 := .split 1 0xa265 4 5 (19150761106380) box36647_6_gram119 box36647_6_gram126
theorem box36647_6_gram118_checked : box36647_6_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram117_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram118_run box36647_6_gram118_left_eq box36647_6_gram118_right_eq box36647_6_gram119_checked box36647_6_gram126_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
