module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram15_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_7_gram16_run0 : Option (Grid 11) := box36647_7_gram16_run0Rows.map Grid.ofRows
private theorem box36647_7_gram16_run0_eq : (box36647_7_gram15_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_7_gram16_run0 := by decide +kernel

private theorem box36647_7_gram16_run : box36647_7_gram15_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_7_gram16_run0 :=
  box36647_7_gram16_run0_eq

private def box36647_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram16_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram16_left : Option (Grid 11) := box36647_7_gram16_leftRows.map Grid.ofRows
private theorem box36647_7_gram16_left_eq : splitChild? row36647Orientation.signs box36647_7_gram16_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram16_left := by decide +kernel

private def box36647_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram16_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram16_right : Option (Grid 11) := box36647_7_gram16_rightRows.map Grid.ofRows
private theorem box36647_7_gram16_right_eq : splitChild? row36647Orientation.signs box36647_7_gram16_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram16_right := by decide +kernel

private def box36647_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram16_left.bind (run row36647Orientation.signs 8 0xa45242a68564a45242a621a6426586946194))).map Grid.toRows)
private def box36647_7_gram17_run0 : Option (Grid 11) := box36647_7_gram17_run0Rows.map Grid.ofRows
private theorem box36647_7_gram17_run0_eq : (box36647_7_gram16_left.bind (run row36647Orientation.signs 8 0xa45242a68564a45242a621a6426586946194)) = box36647_7_gram17_run0 := by decide +kernel

private def box36647_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram17_run0.bind (run row36647Orientation.signs 1 0xa452))).map Grid.toRows)
private def box36647_7_gram17_run8 : Option (Grid 11) := box36647_7_gram17_run8Rows.map Grid.ofRows
private theorem box36647_7_gram17_run8_eq : (box36647_7_gram17_run0.bind (run row36647Orientation.signs 1 0xa452)) = box36647_7_gram17_run8 := by decide +kernel

private theorem box36647_7_gram17_run : box36647_7_gram16_left.bind (run row36647Orientation.signs 9 0xa45242a68564a45242a621a6426586946194) = box36647_7_gram17_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa45242a68564a45242a621a6426586946194 box36647_7_gram17_run0_eq (box36647_7_gram17_run8_eq)

private def box36647_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram17_run8 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram17_left : Option (Grid 11) := box36647_7_gram17_leftRows.map Grid.ofRows
private theorem box36647_7_gram17_left_eq : splitChild? row36647Orientation.signs box36647_7_gram17_run8 0 0 5 6 (70943010843551) false = box36647_7_gram17_left := by decide +kernel

private def box36647_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram17_run8 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram17_right : Option (Grid 11) := box36647_7_gram17_rightRows.map Grid.ofRows
private theorem box36647_7_gram17_right_eq : splitChild? row36647Orientation.signs box36647_7_gram17_run8 0 0 5 6 (70943010843551) true = box36647_7_gram17_right := by decide +kernel

private def box36647_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram17_left.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021312086a5a465a2654265216595648564))).map Grid.toRows)
private def box36647_7_gram18_run0 : Option (Grid 11) := box36647_7_gram18_run0Rows.map Grid.ofRows
private theorem box36647_7_gram18_run0_eq : (box36647_7_gram17_left.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021312086a5a465a2654265216595648564)) = box36647_7_gram18_run0 := by decide +kernel

private def box36647_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run0.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021))).map Grid.toRows)
private def box36647_7_gram18_run8 : Option (Grid 11) := box36647_7_gram18_run8Rows.map Grid.ofRows
private theorem box36647_7_gram18_run8_eq : (box36647_7_gram18_run0.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021)) = box36647_7_gram18_run8 := by decide +kernel

private def box36647_7_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run8.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041))).map Grid.toRows)
private def box36647_7_gram18_run16 : Option (Grid 11) := box36647_7_gram18_run16Rows.map Grid.ofRows
private theorem box36647_7_gram18_run16_eq : (box36647_7_gram18_run8.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041)) = box36647_7_gram18_run16 := by decide +kernel

private def box36647_7_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run16.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a695749864875486547254))).map Grid.toRows)
private def box36647_7_gram18_run24 : Option (Grid 11) := box36647_7_gram18_run24Rows.map Grid.ofRows
private theorem box36647_7_gram18_run24_eq : (box36647_7_gram18_run16.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a695749864875486547254)) = box36647_7_gram18_run24 := by decide +kernel

private def box36647_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run24.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273))).map Grid.toRows)
private def box36647_7_gram18_run32 : Option (Grid 11) := box36647_7_gram18_run32Rows.map Grid.ofRows
private theorem box36647_7_gram18_run32_eq : (box36647_7_gram18_run24.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a6928698648654725470838273809287428273)) = box36647_7_gram18_run32 := by decide +kernel

private def box36647_7_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run32.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a69286))).map Grid.toRows)
private def box36647_7_gram18_run40 : Option (Grid 11) := box36647_7_gram18_run40Rows.map Grid.ofRows
private theorem box36647_7_gram18_run40_eq : (box36647_7_gram18_run32.bind (run row36647Orientation.signs 8 0x6052605150977083807380929072874282a69286)) = box36647_7_gram18_run40 := by decide +kernel

private def box36647_7_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram18_run40.bind (run row36647Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36647_7_gram18_run48 : Option (Grid 11) := box36647_7_gram18_run48Rows.map Grid.ofRows
private theorem box36647_7_gram18_run48_eq : (box36647_7_gram18_run40.bind (run row36647Orientation.signs 2 0x60526051)) = box36647_7_gram18_run48 := by decide +kernel

private theorem box36647_7_gram18_run : box36647_7_gram17_left.bind (run row36647Orientation.signs 50 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021312086a5a465a2654265216595648564) = box36647_7_gram18_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021312086a5a465a2654265216595648564 box36647_7_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021 box36647_7_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041 box36647_7_gram18_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a695749864875486547254 box36647_7_gram18_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x6052605150977083807380929072874282a6928698648654725470838273809287428273 box36647_7_gram18_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x6052605150977083807380929072874282a69286 box36647_7_gram18_run40_eq (box36647_7_gram18_run48_eq))))))

def box36647_7_gram18 : Tree 11 := .close 50 0x6052605150977083807380929072874282a6928698648654725470838273809287428273749285a682a6957498648754865472547492874285a682a58654725474929041321085a692a6a984a964915440515021312086a5a465a2654265216595648564
private theorem box36647_7_gram18_checked : box36647_7_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram18_run (by decide +kernel)

private def box36647_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram17_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654312085a6a98486a5a4652165))).map Grid.toRows)
private def box36647_7_gram19_run0 : Option (Grid 11) := box36647_7_gram19_run0Rows.map Grid.ofRows
private theorem box36647_7_gram19_run0_eq : (box36647_7_gram17_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654312085a6a98486a5a4652165)) = box36647_7_gram19_run0 := by decide +kernel

private def box36647_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram19_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_7_gram19_run8 : Option (Grid 11) := box36647_7_gram19_run8Rows.map Grid.ofRows
private theorem box36647_7_gram19_run8_eq : (box36647_7_gram19_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_7_gram19_run8 := by decide +kernel

private theorem box36647_7_gram19_run : box36647_7_gram17_right.bind (run row36647Orientation.signs 14 0x85a6865485a6865485a6865485a68654312085a6a98486a5a4652165) = box36647_7_gram19_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a68654312085a6a98486a5a4652165 box36647_7_gram19_run0_eq (box36647_7_gram19_run8_eq)

private def box36647_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram19_run8 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram19_left : Option (Grid 11) := box36647_7_gram19_leftRows.map Grid.ofRows
private theorem box36647_7_gram19_left_eq : splitChild? row36647Orientation.signs box36647_7_gram19_run8 0 0 5 6 (83614375205027) false = box36647_7_gram19_left := by decide +kernel

private def box36647_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram19_run8 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram19_right : Option (Grid 11) := box36647_7_gram19_rightRows.map Grid.ofRows
private theorem box36647_7_gram19_right_eq : splitChild? row36647Orientation.signs box36647_7_gram19_run8 0 0 5 6 (83614375205027) true = box36647_7_gram19_right := by decide +kernel

private def box36647_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram19_left.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586a465a265426521659864856486546152))).map Grid.toRows)
private def box36647_7_gram20_run0 : Option (Grid 11) := box36647_7_gram20_run0Rows.map Grid.ofRows
private theorem box36647_7_gram20_run0_eq : (box36647_7_gram19_left.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586a465a265426521659864856486546152)) = box36647_7_gram20_run0 := by decide +kernel

private def box36647_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run0.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586))).map Grid.toRows)
private def box36647_7_gram20_run8 : Option (Grid 11) := box36647_7_gram20_run8Rows.map Grid.ofRows
private theorem box36647_7_gram20_run8_eq : (box36647_7_gram20_run0.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586)) = box36647_7_gram20_run8 := by decide +kernel

private def box36647_7_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run8.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a984865472549154749293826052605140515021))).map Grid.toRows)
private def box36647_7_gram20_run16 : Option (Grid 11) := box36647_7_gram20_run16Rows.map Grid.ofRows
private theorem box36647_7_gram20_run16_eq : (box36647_7_gram20_run8.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a984865472549154749293826052605140515021)) = box36647_7_gram20_run16 := by decide +kernel

private def box36647_7_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run16.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654))).map Grid.toRows)
private def box36647_7_gram20_run24 : Option (Grid 11) := box36647_7_gram20_run24Rows.map Grid.ofRows
private theorem box36647_7_gram20_run24_eq : (box36647_7_gram20_run16.bind (run row36647Orientation.signs 8 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654)) = box36647_7_gram20_run24 := by decide +kernel

private def box36647_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run24.bind (run row36647Orientation.signs 8 0x8073874374924392809243829372907298428742703243813251904182303120321053973297))).map Grid.toRows)
private def box36647_7_gram20_run32 : Option (Grid 11) := box36647_7_gram20_run32Rows.map Grid.ofRows
private theorem box36647_7_gram20_run32_eq : (box36647_7_gram20_run24.bind (run row36647Orientation.signs 8 0x8073874374924392809243829372907298428742703243813251904182303120321053973297)) = box36647_7_gram20_run32 := by decide +kernel

private def box36647_7_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run32.bind (run row36647Orientation.signs 8 0x80738743749243928092438293729072984287427032))).map Grid.toRows)
private def box36647_7_gram20_run40 : Option (Grid 11) := box36647_7_gram20_run40Rows.map Grid.ofRows
private theorem box36647_7_gram20_run40_eq : (box36647_7_gram20_run32.bind (run row36647Orientation.signs 8 0x80738743749243928092438293729072984287427032)) = box36647_7_gram20_run40 := by decide +kernel

private def box36647_7_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram20_run40.bind (run row36647Orientation.signs 3 0x807387437492))).map Grid.toRows)
private def box36647_7_gram20_run48 : Option (Grid 11) := box36647_7_gram20_run48Rows.map Grid.ofRows
private theorem box36647_7_gram20_run48_eq : (box36647_7_gram20_run40.bind (run row36647Orientation.signs 3 0x807387437492)) = box36647_7_gram20_run48 := by decide +kernel

private theorem box36647_7_gram20_run : box36647_7_gram19_left.bind (run row36647Orientation.signs 51 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586a465a265426521659864856486546152) = box36647_7_gram20_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586a465a265426521659864856486546152 box36647_7_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586 box36647_7_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a984865472549154749293826052605140515021 box36647_7_gram20_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654 box36647_7_gram20_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x8073874374924392809243829372907298428742703243813251904182303120321053973297 box36647_7_gram20_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x80738743749243928092438293729072984287427032 box36647_7_gram20_run40_eq (box36647_7_gram20_run48_eq))))))

def box36647_7_gram20 : Tree 11 := .close 51 0x807387437492439280924382937290729842874270324381325190418230312032105397329792a682a69586816580658194a9848654725491547492938260526051405150213120321085a692a682a642a6a9869586a465a265426521659864856486546152
private theorem box36647_7_gram20_checked : box36647_7_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram20_run (by decide +kernel)

private def box36647_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram19_right.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6a984986486549154405150213120321085a69586a465a2654265816521659864))).map Grid.toRows)
private def box36647_7_gram21_run0 : Option (Grid 11) := box36647_7_gram21_run0Rows.map Grid.ofRows
private theorem box36647_7_gram21_run0_eq : (box36647_7_gram19_right.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6a984986486549154405150213120321085a69586a465a2654265816521659864)) = box36647_7_gram21_run0 := by decide +kernel

private def box36647_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram21_run0.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6a9849864865491544051502131203210))).map Grid.toRows)
private def box36647_7_gram21_run8 : Option (Grid 11) := box36647_7_gram21_run8Rows.map Grid.ofRows
private theorem box36647_7_gram21_run8_eq : (box36647_7_gram21_run0.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6a9849864865491544051502131203210)) = box36647_7_gram21_run8 := by decide +kernel

private def box36647_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram21_run8.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6))).map Grid.toRows)
private def box36647_7_gram21_run16 : Option (Grid 11) := box36647_7_gram21_run16Rows.map Grid.ofRows
private theorem box36647_7_gram21_run16_eq : (box36647_7_gram21_run8.bind (run row36647Orientation.signs 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6)) = box36647_7_gram21_run16 := by decide +kernel

private def box36647_7_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram21_run16.bind (run row36647Orientation.signs 8 0x82303210329782a68654725474928092))).map Grid.toRows)
private def box36647_7_gram21_run24 : Option (Grid 11) := box36647_7_gram21_run24Rows.map Grid.ofRows
private theorem box36647_7_gram21_run24_eq : (box36647_7_gram21_run16.bind (run row36647Orientation.signs 8 0x82303210329782a68654725474928092)) = box36647_7_gram21_run24 := by decide +kernel

private theorem box36647_7_gram21_run : box36647_7_gram19_right.bind (run row36647Orientation.signs 32 0x82303210329782a686547254749280929382904180413120321085a692a682a6a984986486549154405150213120321085a69586a465a2654265816521659864) = box36647_7_gram21_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x82303210329782a686547254749280929382904180413120321085a692a682a6a984986486549154405150213120321085a69586a465a2654265816521659864 box36647_7_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x82303210329782a686547254749280929382904180413120321085a692a682a6a9849864865491544051502131203210 box36647_7_gram21_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x82303210329782a686547254749280929382904180413120321085a692a682a6 box36647_7_gram21_run16_eq (box36647_7_gram21_run24_eq)))

def box36647_7_gram21 : Tree 11 := .close 32 0x82303210329782a686547254749280929382904180413120321085a692a682a6a984986486549154405150213120321085a69586a465a2654265816521659864
private theorem box36647_7_gram21_checked : box36647_7_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram21_run (by decide +kernel)

def box36647_7_gram19 : Tree 11 := .split 14 0x85a6865485a6865485a6865485a68654312085a6a98486a5a4652165 5 6 (83614375205027) box36647_7_gram20 box36647_7_gram21
private theorem box36647_7_gram19_checked : box36647_7_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram19_run box36647_7_gram19_left_eq box36647_7_gram19_right_eq box36647_7_gram20_checked box36647_7_gram21_checked

def box36647_7_gram17 : Tree 11 := .split 9 0xa45242a68564a45242a621a6426586946194 5 6 (70943010843551) box36647_7_gram18 box36647_7_gram19
private theorem box36647_7_gram17_checked : box36647_7_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram17_run box36647_7_gram17_left_eq box36647_7_gram17_right_eq box36647_7_gram18_checked box36647_7_gram19_checked

private def box36647_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram16_right.bind (run row36647Orientation.signs 8 0x986486a443a8a4657154a45242a621a642656194))).map Grid.toRows)
private def box36647_7_gram22_run0 : Option (Grid 11) := box36647_7_gram22_run0Rows.map Grid.ofRows
private theorem box36647_7_gram22_run0_eq : (box36647_7_gram16_right.bind (run row36647Orientation.signs 8 0x986486a443a8a4657154a45242a621a642656194)) = box36647_7_gram22_run0 := by decide +kernel

private def box36647_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram22_run0.bind (run row36647Orientation.signs 2 0x986486a4))).map Grid.toRows)
private def box36647_7_gram22_run8 : Option (Grid 11) := box36647_7_gram22_run8Rows.map Grid.ofRows
private theorem box36647_7_gram22_run8_eq : (box36647_7_gram22_run0.bind (run row36647Orientation.signs 2 0x986486a4)) = box36647_7_gram22_run8 := by decide +kernel

private theorem box36647_7_gram22_run : box36647_7_gram16_right.bind (run row36647Orientation.signs 10 0x986486a443a8a4657154a45242a621a642656194) = box36647_7_gram22_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986486a443a8a4657154a45242a621a642656194 box36647_7_gram22_run0_eq (box36647_7_gram22_run8_eq)

private def box36647_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram22_run8 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram22_left : Option (Grid 11) := box36647_7_gram22_leftRows.map Grid.ofRows
private theorem box36647_7_gram22_left_eq : splitChild? row36647Orientation.signs box36647_7_gram22_run8 0 0 5 6 (70943010843551) false = box36647_7_gram22_left := by decide +kernel

private def box36647_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram22_run8 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram22_right : Option (Grid 11) := box36647_7_gram22_rightRows.map Grid.ofRows
private theorem box36647_7_gram22_right_eq : splitChild? row36647Orientation.signs box36647_7_gram22_run8 0 0 5 6 (70943010843551) true = box36647_7_gram22_right := by decide +kernel

private def box36647_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram22_left.bind (run row36647Orientation.signs 8 0x74967654749676547496765474967654769274967654749686a49254765140515021a465a2654265216595646152))).map Grid.toRows)
private def box36647_7_gram23_run0 : Option (Grid 11) := box36647_7_gram23_run0Rows.map Grid.ofRows
private theorem box36647_7_gram23_run0_eq : (box36647_7_gram22_left.bind (run row36647Orientation.signs 8 0x74967654749676547496765474967654769274967654749686a49254765140515021a465a2654265216595646152)) = box36647_7_gram23_run0 := by decide +kernel

private def box36647_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram23_run0.bind (run row36647Orientation.signs 8 0x74967654749676547496765474967654769274967654749686a492547651))).map Grid.toRows)
private def box36647_7_gram23_run8 : Option (Grid 11) := box36647_7_gram23_run8Rows.map Grid.ofRows
private theorem box36647_7_gram23_run8_eq : (box36647_7_gram23_run0.bind (run row36647Orientation.signs 8 0x74967654749676547496765474967654769274967654749686a492547651)) = box36647_7_gram23_run8 := by decide +kernel

private def box36647_7_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram23_run8.bind (run row36647Orientation.signs 7 0x7496765474967654749676547496))).map Grid.toRows)
private def box36647_7_gram23_run16 : Option (Grid 11) := box36647_7_gram23_run16Rows.map Grid.ofRows
private theorem box36647_7_gram23_run16_eq : (box36647_7_gram23_run8.bind (run row36647Orientation.signs 7 0x7496765474967654749676547496)) = box36647_7_gram23_run16 := by decide +kernel

private theorem box36647_7_gram23_run : box36647_7_gram22_left.bind (run row36647Orientation.signs 23 0x74967654749676547496765474967654769274967654749686a49254765140515021a465a2654265216595646152) = box36647_7_gram23_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x74967654749676547496765474967654769274967654749686a49254765140515021a465a2654265216595646152 box36647_7_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x74967654749676547496765474967654769274967654749686a492547651 box36647_7_gram23_run8_eq (box36647_7_gram23_run16_eq))

private def box36647_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram23_run16 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram23_left : Option (Grid 11) := box36647_7_gram23_leftRows.map Grid.ofRows
private theorem box36647_7_gram23_left_eq : splitChild? row36647Orientation.signs box36647_7_gram23_run16 0 0 4 6 (-159642561373887) false = box36647_7_gram23_left := by decide +kernel

private def box36647_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram23_run16 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram23_right : Option (Grid 11) := box36647_7_gram23_rightRows.map Grid.ofRows
private theorem box36647_7_gram23_right_eq : splitChild? row36647Orientation.signs box36647_7_gram23_run16 0 0 4 6 (-159642561373887) true = box36647_7_gram23_right := by decide +kernel

private def box36647_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram23_left.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265216586a4869481946194956491647654))).map Grid.toRows)
private def box36647_7_gram24_run0 : Option (Grid 11) := box36647_7_gram24_run0Rows.map Grid.ofRows
private theorem box36647_7_gram24_run0_eq : (box36647_7_gram23_left.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265216586a4869481946194956491647654)) = box36647_7_gram24_run0 := by decide +kernel

private def box36647_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram24_run0.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265))).map Grid.toRows)
private def box36647_7_gram24_run8 : Option (Grid 11) := box36647_7_gram24_run8Rows.map Grid.ofRows
private theorem box36647_7_gram24_run8_eq : (box36647_7_gram24_run0.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265)) = box36647_7_gram24_run8 := by decide +kernel

private def box36647_7_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram24_run8.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a96498648564765472549154))).map Grid.toRows)
private def box36647_7_gram24_run16 : Option (Grid 11) := box36647_7_gram24_run16Rows.map Grid.ofRows
private theorem box36647_7_gram24_run16_eq : (box36647_7_gram24_run8.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a57694a984a96498648564765472549154)) = box36647_7_gram24_run16 := by decide +kernel

private def box36647_7_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram24_run16.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a5))).map Grid.toRows)
private def box36647_7_gram24_run24 : Option (Grid 11) := box36647_7_gram24_run24Rows.map Grid.ofRows
private theorem box36647_7_gram24_run24_eq : (box36647_7_gram24_run16.bind (run row36647Orientation.signs 8 0x521050979574708380928742904182a992a6749682a5)) = box36647_7_gram24_run24 := by decide +kernel

private def box36647_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram24_run24.bind (run row36647Orientation.signs 3 0x521050979574))).map Grid.toRows)
private def box36647_7_gram24_run32 : Option (Grid 11) := box36647_7_gram24_run32Rows.map Grid.ofRows
private theorem box36647_7_gram24_run32_eq : (box36647_7_gram24_run24.bind (run row36647Orientation.signs 3 0x521050979574)) = box36647_7_gram24_run32 := by decide +kernel

private theorem box36647_7_gram24_run : box36647_7_gram23_left.bind (run row36647Orientation.signs 35 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265216586a4869481946194956491647654) = box36647_7_gram24_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265216586a4869481946194956491647654 box36647_7_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265 box36647_7_gram24_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x521050979574708380928742904182a992a6749682a57694a984a96498648564765472549154 box36647_7_gram24_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x521050979574708380928742904182a992a6749682a5 box36647_7_gram24_run24_eq (box36647_7_gram24_run32_eq))))

def box36647_7_gram24 : Tree 11 := .close 35 0x521050979574708380928742904182a992a6749682a57694a984a9649864856476547254915486a14051502185a642a67496a4654265216586a4869481946194956491647654
private theorem box36647_7_gram24_checked : box36647_7_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram24_run (by decide +kernel)

private def box36647_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram23_right.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a4654265216581946194a96498649564856491647654))).map Grid.toRows)
private def box36647_7_gram25_run0 : Option (Grid 11) := box36647_7_gram25_run0Rows.map Grid.ofRows
private theorem box36647_7_gram25_run0_eq : (box36647_7_gram23_right.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a4654265216581946194a96498649564856491647654)) = box36647_7_gram25_run0 := by decide +kernel

private def box36647_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram25_run0.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a46542652165))).map Grid.toRows)
private def box36647_7_gram25_run8 : Option (Grid 11) := box36647_7_gram25_run8Rows.map Grid.ofRows
private theorem box36647_7_gram25_run8_eq : (box36647_7_gram25_run0.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a46542652165)) = box36647_7_gram25_run8 := by decide +kernel

private def box36647_7_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram25_run8.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041))).map Grid.toRows)
private def box36647_7_gram25_run16 : Option (Grid 11) := box36647_7_gram25_run16Rows.map Grid.ofRows
private theorem box36647_7_gram25_run16_eq : (box36647_7_gram25_run8.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041)) = box36647_7_gram25_run16 := by decide +kernel

private def box36647_7_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram25_run16.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254))).map Grid.toRows)
private def box36647_7_gram25_run24 : Option (Grid 11) := box36647_7_gram25_run24Rows.map Grid.ofRows
private theorem box36647_7_gram25_run24_eq : (box36647_7_gram25_run16.bind (run row36647Orientation.signs 8 0x509770838073809290728742904182a992a67496a964986476547254)) = box36647_7_gram25_run24 := by decide +kernel

private def box36647_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram25_run24.bind (run row36647Orientation.signs 6 0x509770838073809290728742))).map Grid.toRows)
private def box36647_7_gram25_run32 : Option (Grid 11) := box36647_7_gram25_run32Rows.map Grid.ofRows
private theorem box36647_7_gram25_run32_eq : (box36647_7_gram25_run24.bind (run row36647Orientation.signs 6 0x509770838073809290728742)) = box36647_7_gram25_run32 := by decide +kernel

private theorem box36647_7_gram25_run : box36647_7_gram23_right.bind (run row36647Orientation.signs 38 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a4654265216581946194a96498649564856491647654) = box36647_7_gram25_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a4654265216581946194a96498649564856491647654 box36647_7_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a46542652165 box36647_7_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041 box36647_7_gram25_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x509770838073809290728742904182a992a67496a964986476547254 box36647_7_gram25_run24_eq (box36647_7_gram25_run32_eq))))

def box36647_7_gram25 : Tree 11 := .close 38 0x509770838073809290728742904182a992a67496a964986476547254708376928092874286a1405195419041502182a992a6749682a5a4654265216581946194a96498649564856491647654
private theorem box36647_7_gram25_checked : box36647_7_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram25_run (by decide +kernel)

def box36647_7_gram23 : Tree 11 := .split 23 0x74967654749676547496765474967654769274967654749686a49254765140515021a465a2654265216595646152 4 6 (-159642561373887) box36647_7_gram24 box36647_7_gram25
private theorem box36647_7_gram23_checked : box36647_7_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram23_run box36647_7_gram23_left_eq box36647_7_gram23_right_eq box36647_7_gram24_checked box36647_7_gram25_checked

private def box36647_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram22_right.bind (run row36647Orientation.signs 8 0x3210312032103120321086a1405150213120a465a2652165819491646152))).map Grid.toRows)
private def box36647_7_gram26_run0 : Option (Grid 11) := box36647_7_gram26_run0Rows.map Grid.ofRows
private theorem box36647_7_gram26_run0_eq : (box36647_7_gram22_right.bind (run row36647Orientation.signs 8 0x3210312032103120321086a1405150213120a465a2652165819491646152)) = box36647_7_gram26_run0 := by decide +kernel

private def box36647_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram26_run0.bind (run row36647Orientation.signs 7 0x3210312032103120321086a14051))).map Grid.toRows)
private def box36647_7_gram26_run8 : Option (Grid 11) := box36647_7_gram26_run8Rows.map Grid.ofRows
private theorem box36647_7_gram26_run8_eq : (box36647_7_gram26_run0.bind (run row36647Orientation.signs 7 0x3210312032103120321086a14051)) = box36647_7_gram26_run8 := by decide +kernel

private theorem box36647_7_gram26_run : box36647_7_gram22_right.bind (run row36647Orientation.signs 15 0x3210312032103120321086a1405150213120a465a2652165819491646152) = box36647_7_gram26_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x3210312032103120321086a1405150213120a465a2652165819491646152 box36647_7_gram26_run0_eq (box36647_7_gram26_run8_eq)

private def box36647_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram26_run8 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram26_left : Option (Grid 11) := box36647_7_gram26_leftRows.map Grid.ofRows
private theorem box36647_7_gram26_left_eq : splitChild? row36647Orientation.signs box36647_7_gram26_run8 0 0 4 6 (-159642561373887) false = box36647_7_gram26_left := by decide +kernel

private def box36647_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram26_run8 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram26_right : Option (Grid 11) := box36647_7_gram26_rightRows.map Grid.ofRows
private theorem box36647_7_gram26_right_eq : splitChild? row36647Orientation.signs box36647_7_gram26_run8 0 0 4 6 (-159642561373887) true = box36647_7_gram26_right := by decide +kernel

private def box36647_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram26_left.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a46542652165869481946194986495649164))).map Grid.toRows)
private def box36647_7_gram27_run0 : Option (Grid 11) := box36647_7_gram27_run0Rows.map Grid.ofRows
private theorem box36647_7_gram27_run0_eq : (box36647_7_gram26_left.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a46542652165869481946194986495649164)) = box36647_7_gram27_run0 := by decide +kernel

private def box36647_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run0.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a465))).map Grid.toRows)
private def box36647_7_gram27_run8 : Option (Grid 11) := box36647_7_gram27_run8Rows.map Grid.ofRows
private theorem box36647_7_gram27_run8_eq : (box36647_7_gram27_run0.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a465)) = box36647_7_gram27_run8 := by decide +kernel

private def box36647_7_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run8.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a964))).map Grid.toRows)
private def box36647_7_gram27_run16 : Option (Grid 11) := box36647_7_gram27_run16Rows.map Grid.ofRows
private theorem box36647_7_gram27_run16_eq : (box36647_7_gram27_run8.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a964)) = box36647_7_gram27_run16 := by decide +kernel

private def box36647_7_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run16.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864))).map Grid.toRows)
private def box36647_7_gram27_run24 : Option (Grid 11) := box36647_7_gram27_run24Rows.map Grid.ofRows
private theorem box36647_7_gram27_run24_eq : (box36647_7_gram27_run16.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864)) = box36647_7_gram27_run24 := by decide +kernel

private def box36647_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run24.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a68194986486548092))).map Grid.toRows)
private def box36647_7_gram27_run32 : Option (Grid 11) := box36647_7_gram27_run32Rows.map Grid.ofRows
private theorem box36647_7_gram27_run32_eq : (box36647_7_gram27_run24.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a68194986486548092)) = box36647_7_gram27_run32 := by decide +kernel

private def box36647_7_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run32.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a95397509798648654325470838792809293828210))).map Grid.toRows)
private def box36647_7_gram27_run40 : Option (Grid 11) := box36647_7_gram27_run40Rows.map Grid.ofRows
private theorem box36647_7_gram27_run40_eq : (box36647_7_gram27_run32.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a95397509798648654325470838792809293828210)) = box36647_7_gram27_run40 := by decide +kernel

private def box36647_7_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run40.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a953975097))).map Grid.toRows)
private def box36647_7_gram27_run48 : Option (Grid 11) := box36647_7_gram27_run48Rows.map Grid.ofRows
private theorem box36647_7_gram27_run48_eq : (box36647_7_gram27_run40.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a953975097)) = box36647_7_gram27_run48 := by decide +kernel

private def box36647_7_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run48.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a63254708387928092))).map Grid.toRows)
private def box36647_7_gram27_run56 : Option (Grid 11) := box36647_7_gram27_run56Rows.map Grid.ofRows
private theorem box36647_7_gram27_run56_eq : (box36647_7_gram27_run48.bind (run row36647Orientation.signs 8 0x50838073875380538792706250625342436163516051769082306320312032105397509785a63254708387928092)) = box36647_7_gram27_run56 := by decide +kernel

private def box36647_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run56.bind (run row36647Orientation.signs 8 0x508380738753805387927062506253424361635160517690823063203120))).map Grid.toRows)
private def box36647_7_gram27_run64 : Option (Grid 11) := box36647_7_gram27_run64Rows.map Grid.ofRows
private theorem box36647_7_gram27_run64_eq : (box36647_7_gram27_run56.bind (run row36647Orientation.signs 8 0x508380738753805387927062506253424361635160517690823063203120)) = box36647_7_gram27_run64 := by decide +kernel

private def box36647_7_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram27_run64.bind (run row36647Orientation.signs 7 0x5083807387538053879270625062))).map Grid.toRows)
private def box36647_7_gram27_run72 : Option (Grid 11) := box36647_7_gram27_run72Rows.map Grid.ofRows
private theorem box36647_7_gram27_run72_eq : (box36647_7_gram27_run64.bind (run row36647Orientation.signs 7 0x5083807387538053879270625062)) = box36647_7_gram27_run72 := by decide +kernel

private theorem box36647_7_gram27_run : box36647_7_gram26_left.bind (run row36647Orientation.signs 79 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a46542652165869481946194986495649164) = box36647_7_gram27_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a46542652165869481946194986495649164 box36647_7_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a465 box36647_7_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a964 box36647_7_gram27_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864 box36647_7_gram27_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a68194986486548092 box36647_7_gram27_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a95397509798648654325470838792809293828210 box36647_7_gram27_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a953975097 box36647_7_gram27_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x50838073875380538792706250625342436163516051769082306320312032105397509785a63254708387928092 box36647_7_gram27_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x508380738753805387927062506253424361635160517690823063203120 box36647_7_gram27_run64_eq (box36647_7_gram27_run72_eq)))))))))

def box36647_7_gram27 : Tree 11 := .close 79 0x50838073875380538792706250625342436163516051769082306320312032105397509785a632547083879280929382907260528230312082a9539750979864865432547083879280929382821082a9539785a681a681949864865480929382821082a985a681a6806581949864865460525061904185a692a6a984a9648564605286a14051502182a642a6a46542652165869481946194986495649164
private theorem box36647_7_gram27_checked : box36647_7_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram27_run (by decide +kernel)

private def box36647_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram26_right.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265216586a4819461949864956485649164))).map Grid.toRows)
private def box36647_7_gram28_run0 : Option (Grid 11) := box36647_7_gram28_run0Rows.map Grid.ofRows
private theorem box36647_7_gram28_run0_eq : (box36647_7_gram26_right.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265216586a4819461949864956485649164)) = box36647_7_gram28_run0 := by decide +kernel

private def box36647_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run0.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265))).map Grid.toRows)
private def box36647_7_gram28_run8 : Option (Grid 11) := box36647_7_gram28_run8Rows.map Grid.ofRows
private theorem box36647_7_gram28_run8_eq : (box36647_7_gram28_run0.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265)) = box36647_7_gram28_run8 := by decide +kernel

private def box36647_7_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run8.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a150614051))).map Grid.toRows)
private def box36647_7_gram28_run16 : Option (Grid 11) := box36647_7_gram28_run16Rows.map Grid.ofRows
private theorem box36647_7_gram28_run16_eq : (box36647_7_gram28_run8.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a150614051)) = box36647_7_gram28_run16 := by decide +kernel

private def box36647_7_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run16.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194))).map Grid.toRows)
private def box36647_7_gram28_run24 : Option (Grid 11) := box36647_7_gram28_run24Rows.map Grid.ofRows
private theorem box36647_7_gram28_run24_eq : (box36647_7_gram28_run16.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194)) = box36647_7_gram28_run24 := by decide +kernel

private def box36647_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run24.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a174968194))).map Grid.toRows)
private def box36647_7_gram28_run32 : Option (Grid 11) := box36647_7_gram28_run32Rows.map Grid.ofRows
private theorem box36647_7_gram28_run32_eq : (box36647_7_gram28_run24.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a174968194)) = box36647_7_gram28_run32 := by decide +kernel

private def box36647_7_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run32.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a9749681949864))).map Grid.toRows)
private def box36647_7_gram28_run40 : Option (Grid 11) := box36647_7_gram28_run40Rows.map Grid.ofRows
private theorem box36647_7_gram28_run40_eq : (box36647_7_gram28_run32.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a9749681949864)) = box36647_7_gram28_run40 := by decide +kernel

private def box36647_7_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run40.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a974969864816476547496))).map Grid.toRows)
private def box36647_7_gram28_run48 : Option (Grid 11) := box36647_7_gram28_run48Rows.map Grid.ofRows
private theorem box36647_7_gram28_run48_eq : (box36647_7_gram28_run40.bind (run row36647Orientation.signs 8 0x4061407260525097749676547083879280928210749676548092821082a974969864816476547496)) = box36647_7_gram28_run48 := by decide +kernel

private def box36647_7_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run48.bind (run row36647Orientation.signs 8 0x406140726052509774967654708387928092821074967654))).map Grid.toRows)
private def box36647_7_gram28_run56 : Option (Grid 11) := box36647_7_gram28_run56Rows.map Grid.ofRows
private theorem box36647_7_gram28_run56_eq : (box36647_7_gram28_run48.bind (run row36647Orientation.signs 8 0x406140726052509774967654708387928092821074967654)) = box36647_7_gram28_run56 := by decide +kernel

private def box36647_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_run56.bind (run row36647Orientation.signs 4 0x4061407260525097))).map Grid.toRows)
private def box36647_7_gram28_run64 : Option (Grid 11) := box36647_7_gram28_run64Rows.map Grid.ofRows
private theorem box36647_7_gram28_run64_eq : (box36647_7_gram28_run56.bind (run row36647Orientation.signs 4 0x4061407260525097)) = box36647_7_gram28_run64 := by decide +kernel

private theorem box36647_7_gram28_run : box36647_7_gram26_right.bind (run row36647Orientation.signs 68 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265216586a4819461949864956485649164) = box36647_7_gram28_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265216586a4819461949864956485649164 box36647_7_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265 box36647_7_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a150614051 box36647_7_gram28_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194 box36647_7_gram28_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a174968194 box36647_7_gram28_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a9749681949864 box36647_7_gram28_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x4061407260525097749676547083879280928210749676548092821082a974969864816476547496 box36647_7_gram28_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x406140726052509774967654708387928092821074967654 box36647_7_gram28_run56_eq (box36647_7_gram28_run64_eq))))))))

private def box36647_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram28_run64 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram28_left : Option (Grid 11) := box36647_7_gram28_leftRows.map Grid.ofRows
private theorem box36647_7_gram28_left_eq : splitChild? row36647Orientation.signs box36647_7_gram28_run64 0 0 5 6 (83614375205027) false = box36647_7_gram28_left := by decide +kernel

private def box36647_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram28_run64 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram28_right : Option (Grid 11) := box36647_7_gram28_rightRows.map Grid.ofRows
private theorem box36647_7_gram28_right_eq : splitChild? row36647Orientation.signs box36647_7_gram28_run64 0 0 5 6 (83614375205027) true = box36647_7_gram28_right := by decide +kernel

private def box36647_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_left.bind (run row36647Orientation.signs 8 0x90755074708380737492809287425021829082a992a6749682a5a265426521657654))).map Grid.toRows)
private def box36647_7_gram29_run0 : Option (Grid 11) := box36647_7_gram29_run0Rows.map Grid.ofRows
private theorem box36647_7_gram29_run0_eq : (box36647_7_gram28_left.bind (run row36647Orientation.signs 8 0x90755074708380737492809287425021829082a992a6749682a5a265426521657654)) = box36647_7_gram29_run0 := by decide +kernel

private def box36647_7_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram29_run0.bind (run row36647Orientation.signs 8 0x907550747083807374928092874250218290))).map Grid.toRows)
private def box36647_7_gram29_run8 : Option (Grid 11) := box36647_7_gram29_run8Rows.map Grid.ofRows
private theorem box36647_7_gram29_run8_eq : (box36647_7_gram29_run0.bind (run row36647Orientation.signs 8 0x907550747083807374928092874250218290)) = box36647_7_gram29_run8 := by decide +kernel

private def box36647_7_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram29_run8.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_7_gram29_run16 : Option (Grid 11) := box36647_7_gram29_run16Rows.map Grid.ofRows
private theorem box36647_7_gram29_run16_eq : (box36647_7_gram29_run8.bind (run row36647Orientation.signs 1 0x9075)) = box36647_7_gram29_run16 := by decide +kernel

private theorem box36647_7_gram29_run : box36647_7_gram28_left.bind (run row36647Orientation.signs 17 0x90755074708380737492809287425021829082a992a6749682a5a265426521657654) = box36647_7_gram29_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x90755074708380737492809287425021829082a992a6749682a5a265426521657654 box36647_7_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x907550747083807374928092874250218290 box36647_7_gram29_run8_eq (box36647_7_gram29_run16_eq))

def box36647_7_gram29 : Tree 11 := .close 17 0x90755074708380737492809287425021829082a992a6749682a5a265426521657654
private theorem box36647_7_gram29_checked : box36647_7_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram29_run (by decide +kernel)

private def box36647_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram28_right.bind (run row36647Orientation.signs 8 0x5097708380928742904150218290821082a981a992a642a621a6a265a1659164809261529041))).map Grid.toRows)
private def box36647_7_gram30_run0 : Option (Grid 11) := box36647_7_gram30_run0Rows.map Grid.ofRows
private theorem box36647_7_gram30_run0_eq : (box36647_7_gram28_right.bind (run row36647Orientation.signs 8 0x5097708380928742904150218290821082a981a992a642a621a6a265a1659164809261529041)) = box36647_7_gram30_run0 := by decide +kernel

private def box36647_7_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram30_run0.bind (run row36647Orientation.signs 8 0x5097708380928742904150218290821082a981a992a6))).map Grid.toRows)
private def box36647_7_gram30_run8 : Option (Grid 11) := box36647_7_gram30_run8Rows.map Grid.ofRows
private theorem box36647_7_gram30_run8_eq : (box36647_7_gram30_run0.bind (run row36647Orientation.signs 8 0x5097708380928742904150218290821082a981a992a6)) = box36647_7_gram30_run8 := by decide +kernel

private def box36647_7_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram30_run8.bind (run row36647Orientation.signs 3 0x509770838092))).map Grid.toRows)
private def box36647_7_gram30_run16 : Option (Grid 11) := box36647_7_gram30_run16Rows.map Grid.ofRows
private theorem box36647_7_gram30_run16_eq : (box36647_7_gram30_run8.bind (run row36647Orientation.signs 3 0x509770838092)) = box36647_7_gram30_run16 := by decide +kernel

private theorem box36647_7_gram30_run : box36647_7_gram28_right.bind (run row36647Orientation.signs 19 0x5097708380928742904150218290821082a981a992a642a621a6a265a1659164809261529041) = box36647_7_gram30_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5097708380928742904150218290821082a981a992a642a621a6a265a1659164809261529041 box36647_7_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5097708380928742904150218290821082a981a992a6 box36647_7_gram30_run8_eq (box36647_7_gram30_run16_eq))

def box36647_7_gram30 : Tree 11 := .close 19 0x5097708380928742904150218290821082a981a992a642a621a6a265a1659164809261529041
private theorem box36647_7_gram30_checked : box36647_7_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram30_run (by decide +kernel)

def box36647_7_gram28 : Tree 11 := .split 68 0x4061407260525097749676547083879280928210749676548092821082a9749698648164765474967654809286a1821082a97496819498648164765474967654809286a1749681949864769286a19041604182a980658194a964986476549254605286a1506140516041502185a642a682a57495a4654265216586a4819461949864956485649164 5 6 (83614375205027) box36647_7_gram29 box36647_7_gram30
private theorem box36647_7_gram28_checked : box36647_7_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram28_run box36647_7_gram28_left_eq box36647_7_gram28_right_eq box36647_7_gram29_checked box36647_7_gram30_checked

def box36647_7_gram26 : Tree 11 := .split 15 0x3210312032103120321086a1405150213120a465a2652165819491646152 4 6 (-159642561373887) box36647_7_gram27 box36647_7_gram28
private theorem box36647_7_gram26_checked : box36647_7_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram26_run box36647_7_gram26_left_eq box36647_7_gram26_right_eq box36647_7_gram27_checked box36647_7_gram28_checked

def box36647_7_gram22 : Tree 11 := .split 10 0x986486a443a8a4657154a45242a621a642656194 5 6 (70943010843551) box36647_7_gram23 box36647_7_gram26
private theorem box36647_7_gram22_checked : box36647_7_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram22_run box36647_7_gram22_left_eq box36647_7_gram22_right_eq box36647_7_gram23_checked box36647_7_gram26_checked

def box36647_7_gram16 : Tree 11 := .split 2 0x9154a451 4 6 (-172313925735363) box36647_7_gram17 box36647_7_gram22
theorem box36647_7_gram16_checked : box36647_7_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram16_run box36647_7_gram16_left_eq box36647_7_gram16_right_eq box36647_7_gram17_checked box36647_7_gram22_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
