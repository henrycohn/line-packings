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
private def box36647_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram15_left.bind (run row36647Orientation.signs 8 0x2165619491546152a265216595646152))).map Grid.toRows)
private def box36647_6_gram16_run0 : Option (Grid 11) := box36647_6_gram16_run0Rows.map Grid.ofRows
private theorem box36647_6_gram16_run0_eq : (box36647_6_gram15_left.bind (run row36647Orientation.signs 8 0x2165619491546152a265216595646152)) = box36647_6_gram16_run0 := by decide +kernel

private theorem box36647_6_gram16_run : box36647_6_gram15_left.bind (run row36647Orientation.signs 8 0x2165619491546152a265216595646152) = box36647_6_gram16_run0 :=
  box36647_6_gram16_run0_eq

private def box36647_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram16_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram16_left : Option (Grid 11) := box36647_6_gram16_leftRows.map Grid.ofRows
private theorem box36647_6_gram16_left_eq : splitChild? row36647Orientation.signs box36647_6_gram16_run0 0 0 4 5 (19150761106380) false = box36647_6_gram16_left := by decide +kernel

private def box36647_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram16_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram16_right : Option (Grid 11) := box36647_6_gram16_rightRows.map Grid.ofRows
private theorem box36647_6_gram16_right_eq : splitChild? row36647Orientation.signs box36647_6_gram16_run0 0 0 4 5 (19150761106380) true = box36647_6_gram16_right := by decide +kernel

private def box36647_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram16_left.bind (run row36647Orientation.signs 5 0xa465a452426591547154))).map Grid.toRows)
private def box36647_6_gram17_run0 : Option (Grid 11) := box36647_6_gram17_run0Rows.map Grid.ofRows
private theorem box36647_6_gram17_run0_eq : (box36647_6_gram16_left.bind (run row36647Orientation.signs 5 0xa465a452426591547154)) = box36647_6_gram17_run0 := by decide +kernel

private theorem box36647_6_gram17_run : box36647_6_gram16_left.bind (run row36647Orientation.signs 5 0xa465a452426591547154) = box36647_6_gram17_run0 :=
  box36647_6_gram17_run0_eq

private def box36647_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram17_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram17_left : Option (Grid 11) := box36647_6_gram17_leftRows.map Grid.ofRows
private theorem box36647_6_gram17_left_eq : splitChild? row36647Orientation.signs box36647_6_gram17_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram17_left := by decide +kernel

private def box36647_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram17_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram17_right : Option (Grid 11) := box36647_6_gram17_rightRows.map Grid.ofRows
private theorem box36647_6_gram17_right_eq : splitChild? row36647Orientation.signs box36647_6_gram17_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram17_right := by decide +kernel

private def box36647_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram17_left.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a9648654915440515021312085a6a4654265216586a4869461949564))).map Grid.toRows)
private def box36647_6_gram18_run0 : Option (Grid 11) := box36647_6_gram18_run0Rows.map Grid.ofRows
private theorem box36647_6_gram18_run0_eq : (box36647_6_gram17_left.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a9648654915440515021312085a6a4654265216586a4869461949564)) = box36647_6_gram18_run0 := by decide +kernel

private def box36647_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run0.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a96486549154405150213120))).map Grid.toRows)
private def box36647_6_gram18_run8 : Option (Grid 11) := box36647_6_gram18_run8Rows.map Grid.ofRows
private theorem box36647_6_gram18_run8_eq : (box36647_6_gram18_run0.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a96486549154405150213120)) = box36647_6_gram18_run8 := by decide +kernel

private def box36647_6_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run8.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a6))).map Grid.toRows)
private def box36647_6_gram18_run16 : Option (Grid 11) := box36647_6_gram18_run16Rows.map Grid.ofRows
private theorem box36647_6_gram18_run16_eq : (box36647_6_gram18_run8.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a6)) = box36647_6_gram18_run16 := by decide +kernel

private def box36647_6_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run16.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a698648654))).map Grid.toRows)
private def box36647_6_gram18_run24 : Option (Grid 11) := box36647_6_gram18_run24Rows.map Grid.ofRows
private theorem box36647_6_gram18_run24_eq : (box36647_6_gram18_run16.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a698648654)) = box36647_6_gram18_run24 := by decide +kernel

private def box36647_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run24.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492))).map Grid.toRows)
private def box36647_6_gram18_run32 : Option (Grid 11) := box36647_6_gram18_run32Rows.map Grid.ofRows
private theorem box36647_6_gram18_run32_eq : (box36647_6_gram18_run24.bind (run row36647Orientation.signs 8 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492)) = box36647_6_gram18_run32 := by decide +kernel

private def box36647_6_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run32.bind (run row36647Orientation.signs 8 0x209792868654725470838273807374928092907287429041))).map Grid.toRows)
private def box36647_6_gram18_run40 : Option (Grid 11) := box36647_6_gram18_run40Rows.map Grid.ofRows
private theorem box36647_6_gram18_run40_eq : (box36647_6_gram18_run32.bind (run row36647Orientation.signs 8 0x209792868654725470838273807374928092907287429041)) = box36647_6_gram18_run40 := by decide +kernel

private def box36647_6_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram18_run40.bind (run row36647Orientation.signs 4 0x2097928686547254))).map Grid.toRows)
private def box36647_6_gram18_run48 : Option (Grid 11) := box36647_6_gram18_run48Rows.map Grid.ofRows
private theorem box36647_6_gram18_run48_eq : (box36647_6_gram18_run40.bind (run row36647Orientation.signs 4 0x2097928686547254)) = box36647_6_gram18_run48 := by decide +kernel

private theorem box36647_6_gram18_run : box36647_6_gram17_left.bind (run row36647Orientation.signs 52 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a9648654915440515021312085a6a4654265216586a4869461949564) = box36647_6_gram18_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a9648654915440515021312085a6a4654265216586a4869461949564 box36647_6_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a96486549154405150213120 box36647_6_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a6 box36647_6_gram18_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a698648654 box36647_6_gram18_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492 box36647_6_gram18_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x209792868654725470838273807374928092907287429041 box36647_6_gram18_run40_eq (box36647_6_gram18_run48_eq))))))

def box36647_6_gram18 : Tree 11 := .close 52 0x20979286865472547083827380737492809290728742904140313120329872547083827387927492809293724372321085a682a69864865472547492904180413120321085a692a681a6a984a9648654915440515021312085a6a4654265216586a4869461949564
private theorem box36647_6_gram18_checked : box36647_6_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram18_run (by decide +kernel)

private def box36647_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram17_right.bind (run row36647Orientation.signs 8 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a9647651405150213120a465426521656194))).map Grid.toRows)
private def box36647_6_gram19_run0 : Option (Grid 11) := box36647_6_gram19_run0Rows.map Grid.ofRows
private theorem box36647_6_gram19_run0_eq : (box36647_6_gram17_right.bind (run row36647Orientation.signs 8 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a9647651405150213120a465426521656194)) = box36647_6_gram19_run0 := by decide +kernel

private def box36647_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram19_run0.bind (run row36647Orientation.signs 8 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a964))).map Grid.toRows)
private def box36647_6_gram19_run8 : Option (Grid 11) := box36647_6_gram19_run8Rows.map Grid.ofRows
private theorem box36647_6_gram19_run8_eq : (box36647_6_gram19_run0.bind (run row36647Orientation.signs 8 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a964)) = box36647_6_gram19_run8 := by decide +kernel

private def box36647_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram19_run8.bind (run row36647Orientation.signs 8 0x7496765476923210749676547254749676547496))).map Grid.toRows)
private def box36647_6_gram19_run16 : Option (Grid 11) := box36647_6_gram19_run16Rows.map Grid.ofRows
private theorem box36647_6_gram19_run16_eq : (box36647_6_gram19_run8.bind (run row36647Orientation.signs 8 0x7496765476923210749676547254749676547496)) = box36647_6_gram19_run16 := by decide +kernel

private def box36647_6_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram19_run16.bind (run row36647Orientation.signs 2 0x74967654))).map Grid.toRows)
private def box36647_6_gram19_run24 : Option (Grid 11) := box36647_6_gram19_run24Rows.map Grid.ofRows
private theorem box36647_6_gram19_run24_eq : (box36647_6_gram19_run16.bind (run row36647Orientation.signs 2 0x74967654)) = box36647_6_gram19_run24 := by decide +kernel

private theorem box36647_6_gram19_run : box36647_6_gram17_right.bind (run row36647Orientation.signs 26 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a9647651405150213120a465426521656194) = box36647_6_gram19_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a9647651405150213120a465426521656194 box36647_6_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a964 box36647_6_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7496765476923210749676547254749676547496 box36647_6_gram19_run16_eq (box36647_6_gram19_run24_eq)))

private def box36647_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram19_run24 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram19_left : Option (Grid 11) := box36647_6_gram19_leftRows.map Grid.ofRows
private theorem box36647_6_gram19_left_eq : splitChild? row36647Orientation.signs box36647_6_gram19_run24 0 0 4 6 (-159067640473905) false = box36647_6_gram19_left := by decide +kernel

private def box36647_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram19_run24 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram19_right : Option (Grid 11) := box36647_6_gram19_rightRows.map Grid.ofRows
private theorem box36647_6_gram19_right_eq : splitChild? row36647Orientation.signs box36647_6_gram19_run24 0 0 4 6 (-159067640473905) true = box36647_6_gram19_right := by decide +kernel

private def box36647_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram19_left.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a465426521658694769481946194986495648564916476547254))).map Grid.toRows)
private def box36647_6_gram20_run0 : Option (Grid 11) := box36647_6_gram20_run0Rows.map Grid.ofRows
private theorem box36647_6_gram20_run0_eq : (box36647_6_gram19_left.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a465426521658694769481946194986495648564916476547254)) = box36647_6_gram20_run0 := by decide +kernel

private def box36647_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram20_run0.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a4654265216586947694))).map Grid.toRows)
private def box36647_6_gram20_run8 : Option (Grid 11) := box36647_6_gram20_run8Rows.map Grid.ofRows
private theorem box36647_6_gram20_run8_eq : (box36647_6_gram20_run0.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a4654265216586947694)) = box36647_6_gram20_run8 := by decide +kernel

private def box36647_6_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram20_run8.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a6))).map Grid.toRows)
private def box36647_6_gram20_run16 : Option (Grid 11) := box36647_6_gram20_run16Rows.map Grid.ofRows
private theorem box36647_6_gram20_run16_eq : (box36647_6_gram20_run8.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a6)) = box36647_6_gram20_run16 := by decide +kernel

private def box36647_6_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram20_run16.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a964986476549254725491547083))).map Grid.toRows)
private def box36647_6_gram20_run24 : Option (Grid 11) := box36647_6_gram20_run24Rows.map Grid.ofRows
private theorem box36647_6_gram20_run24_eq : (box36647_6_gram20_run16.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694a984a964986476549254725491547083)) = box36647_6_gram20_run24 := by decide +kernel

private def box36647_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram20_run24.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694))).map Grid.toRows)
private def box36647_6_gram20_run32 : Option (Grid 11) := box36647_6_gram20_run32Rows.map Grid.ofRows
private theorem box36647_6_gram20_run32_eq : (box36647_6_gram20_run24.bind (run row36647Orientation.signs 8 0x90759574507470838073809290728742904182a974967694)) = box36647_6_gram20_run32 := by decide +kernel

private def box36647_6_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram20_run32.bind (run row36647Orientation.signs 4 0x9075957450747083))).map Grid.toRows)
private def box36647_6_gram20_run40 : Option (Grid 11) := box36647_6_gram20_run40Rows.map Grid.ofRows
private theorem box36647_6_gram20_run40_eq : (box36647_6_gram20_run32.bind (run row36647Orientation.signs 4 0x9075957450747083)) = box36647_6_gram20_run40 := by decide +kernel

private theorem box36647_6_gram20_run : box36647_6_gram19_left.bind (run row36647Orientation.signs 44 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a465426521658694769481946194986495648564916476547254) = box36647_6_gram20_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a465426521658694769481946194986495648564916476547254 box36647_6_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a4654265216586947694 box36647_6_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a6 box36647_6_gram20_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x90759574507470838073809290728742904182a974967694a984a964986476549254725491547083 box36647_6_gram20_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x90759574507470838073809290728742904182a974967694 box36647_6_gram20_run32_eq (box36647_6_gram20_run40_eq)))))

def box36647_6_gram20 : Tree 11 := .close 44 0x90759574507470838073809290728742904182a974967694a984a9649864765492547254915470838273874286a140518041502182a942a681a6749682a5a465426521658694769481946194986495648564916476547254
private theorem box36647_6_gram20_checked : box36647_6_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram20_run (by decide +kernel)

private def box36647_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram19_right.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a6749682a521656194a96498649564856491647654))).map Grid.toRows)
private def box36647_6_gram21_run0 : Option (Grid 11) := box36647_6_gram21_run0Rows.map Grid.ofRows
private theorem box36647_6_gram21_run0_eq : (box36647_6_gram19_right.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a6749682a521656194a96498649564856491647654)) = box36647_6_gram21_run0 := by decide +kernel

private def box36647_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram21_run0.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a6749682a5))).map Grid.toRows)
private def box36647_6_gram21_run8 : Option (Grid 11) := box36647_6_gram21_run8Rows.map Grid.ofRows
private theorem box36647_6_gram21_run8_eq : (box36647_6_gram21_run0.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a6749682a5)) = box36647_6_gram21_run8 := by decide +kernel

private def box36647_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram21_run8.bind (run row36647Orientation.signs 2 0x52105097))).map Grid.toRows)
private def box36647_6_gram21_run16 : Option (Grid 11) := box36647_6_gram21_run16Rows.map Grid.ofRows
private theorem box36647_6_gram21_run16_eq : (box36647_6_gram21_run8.bind (run row36647Orientation.signs 2 0x52105097)) = box36647_6_gram21_run16 := by decide +kernel

private theorem box36647_6_gram21_run : box36647_6_gram19_right.bind (run row36647Orientation.signs 18 0x52105097708380928742904182a992a6749682a521656194a96498649564856491647654) = box36647_6_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x52105097708380928742904182a992a6749682a521656194a96498649564856491647654 box36647_6_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x52105097708380928742904182a992a6749682a5 box36647_6_gram21_run8_eq (box36647_6_gram21_run16_eq))

def box36647_6_gram21 : Tree 11 := .close 18 0x52105097708380928742904182a992a6749682a521656194a96498649564856491647654
private theorem box36647_6_gram21_checked : box36647_6_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram21_run (by decide +kernel)

def box36647_6_gram19 : Tree 11 := .split 26 0x749676547692321074967654725474967654749676547692749292a6749686a4a984a9647651405150213120a465426521656194 4 6 (-159067640473905) box36647_6_gram20 box36647_6_gram21
private theorem box36647_6_gram19_checked : box36647_6_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram19_run box36647_6_gram19_left_eq box36647_6_gram19_right_eq box36647_6_gram20_checked box36647_6_gram21_checked

def box36647_6_gram17 : Tree 11 := .split 5 0xa465a452426591547154 4 6 (-171787356780043) box36647_6_gram18 box36647_6_gram19
private theorem box36647_6_gram17_checked : box36647_6_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram17_run box36647_6_gram17_left_eq box36647_6_gram17_right_eq box36647_6_gram18_checked box36647_6_gram19_checked

private def box36647_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram16_right.bind (run row36647Orientation.signs 8 0xa465a4524265915442a69564a4524251))).map Grid.toRows)
private def box36647_6_gram22_run0 : Option (Grid 11) := box36647_6_gram22_run0Rows.map Grid.ofRows
private theorem box36647_6_gram22_run0_eq : (box36647_6_gram16_right.bind (run row36647Orientation.signs 8 0xa465a4524265915442a69564a4524251)) = box36647_6_gram22_run0 := by decide +kernel

private theorem box36647_6_gram22_run : box36647_6_gram16_right.bind (run row36647Orientation.signs 8 0xa465a4524265915442a69564a4524251) = box36647_6_gram22_run0 :=
  box36647_6_gram22_run0_eq

private def box36647_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram22_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram22_left : Option (Grid 11) := box36647_6_gram22_leftRows.map Grid.ofRows
private theorem box36647_6_gram22_left_eq : splitChild? row36647Orientation.signs box36647_6_gram22_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram22_left := by decide +kernel

private def box36647_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram22_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram22_right : Option (Grid 11) := box36647_6_gram22_rightRows.map Grid.ofRows
private theorem box36647_6_gram22_right_eq : splitChild? row36647Orientation.signs box36647_6_gram22_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram22_right := by decide +kernel

private def box36647_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram22_left.bind (run row36647Orientation.signs 4 0x86a443a8a4658694))).map Grid.toRows)
private def box36647_6_gram23_run0 : Option (Grid 11) := box36647_6_gram23_run0Rows.map Grid.ofRows
private theorem box36647_6_gram23_run0_eq : (box36647_6_gram22_left.bind (run row36647Orientation.signs 4 0x86a443a8a4658694)) = box36647_6_gram23_run0 := by decide +kernel

private theorem box36647_6_gram23_run : box36647_6_gram22_left.bind (run row36647Orientation.signs 4 0x86a443a8a4658694) = box36647_6_gram23_run0 :=
  box36647_6_gram23_run0_eq

private def box36647_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram23_run0 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram23_left : Option (Grid 11) := box36647_6_gram23_leftRows.map Grid.ofRows
private theorem box36647_6_gram23_left_eq : splitChild? row36647Orientation.signs box36647_6_gram23_run0 0 0 4 5 (31870477412518) false = box36647_6_gram23_left := by decide +kernel

private def box36647_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram23_run0 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram23_right : Option (Grid 11) := box36647_6_gram23_rightRows.map Grid.ofRows
private theorem box36647_6_gram23_right_eq : splitChild? row36647Orientation.signs box36647_6_gram23_run0 0 0 4 5 (31870477412518) true = box36647_6_gram23_right := by decide +kernel

private def box36647_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram23_left.bind (run row36647Orientation.signs 8 0x321085a68654725474923120321072547492312085a672547492925421547495426595644251))).map Grid.toRows)
private def box36647_6_gram24_run0 : Option (Grid 11) := box36647_6_gram24_run0Rows.map Grid.ofRows
private theorem box36647_6_gram24_run0_eq : (box36647_6_gram23_left.bind (run row36647Orientation.signs 8 0x321085a68654725474923120321072547492312085a672547492925421547495426595644251)) = box36647_6_gram24_run0 := by decide +kernel

private def box36647_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram24_run0.bind (run row36647Orientation.signs 8 0x321085a68654725474923120321072547492312085a6))).map Grid.toRows)
private def box36647_6_gram24_run8 : Option (Grid 11) := box36647_6_gram24_run8Rows.map Grid.ofRows
private theorem box36647_6_gram24_run8_eq : (box36647_6_gram24_run0.bind (run row36647Orientation.signs 8 0x321085a68654725474923120321072547492312085a6)) = box36647_6_gram24_run8 := by decide +kernel

private def box36647_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram24_run8.bind (run row36647Orientation.signs 3 0x321085a68654))).map Grid.toRows)
private def box36647_6_gram24_run16 : Option (Grid 11) := box36647_6_gram24_run16Rows.map Grid.ofRows
private theorem box36647_6_gram24_run16_eq : (box36647_6_gram24_run8.bind (run row36647Orientation.signs 3 0x321085a68654)) = box36647_6_gram24_run16 := by decide +kernel

private theorem box36647_6_gram24_run : box36647_6_gram23_left.bind (run row36647Orientation.signs 19 0x321085a68654725474923120321072547492312085a672547492925421547495426595644251) = box36647_6_gram24_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x321085a68654725474923120321072547492312085a672547492925421547495426595644251 box36647_6_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x321085a68654725474923120321072547492312085a6 box36647_6_gram24_run8_eq (box36647_6_gram24_run16_eq))

private def box36647_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram24_run16 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram24_left : Option (Grid 11) := box36647_6_gram24_leftRows.map Grid.ofRows
private theorem box36647_6_gram24_left_eq : splitChild? row36647Orientation.signs box36647_6_gram24_run16 0 0 5 6 (57309910024795) false = box36647_6_gram24_left := by decide +kernel

private def box36647_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram24_run16 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram24_right : Option (Grid 11) := box36647_6_gram24_rightRows.map Grid.ofRows
private theorem box36647_6_gram24_right_eq : splitChild? row36647Orientation.signs box36647_6_gram24_run16 0 0 5 6 (57309910024795) true = box36647_6_gram24_right := by decide +kernel

private def box36647_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram24_left.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904192a682a6a984a964865491544051502185a6a465a2654265))).map Grid.toRows)
private def box36647_6_gram25_run0 : Option (Grid 11) := box36647_6_gram25_run0Rows.map Grid.ofRows
private theorem box36647_6_gram25_run0_eq : (box36647_6_gram24_left.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904192a682a6a984a964865491544051502185a6a465a2654265)) = box36647_6_gram25_run0 := by decide +kernel

private def box36647_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram25_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904192a682a6a984a964))).map Grid.toRows)
private def box36647_6_gram25_run8 : Option (Grid 11) := box36647_6_gram25_run8Rows.map Grid.ofRows
private theorem box36647_6_gram25_run8_eq : (box36647_6_gram25_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904192a682a6a984a964)) = box36647_6_gram25_run8 := by decide +kernel

private def box36647_6_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram25_run8.bind (run row36647Orientation.signs 5 0x72107254715470838792))).map Grid.toRows)
private def box36647_6_gram25_run16 : Option (Grid 11) := box36647_6_gram25_run16Rows.map Grid.ofRows
private theorem box36647_6_gram25_run16_eq : (box36647_6_gram25_run8.bind (run row36647Orientation.signs 5 0x72107254715470838792)) = box36647_6_gram25_run16 := by decide +kernel

private theorem box36647_6_gram25_run : box36647_6_gram24_left.bind (run row36647Orientation.signs 21 0x72107254715470838792749280929842904192a682a6a984a964865491544051502185a6a465a2654265) = box36647_6_gram25_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72107254715470838792749280929842904192a682a6a984a964865491544051502185a6a465a2654265 box36647_6_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470838792749280929842904192a682a6a984a964 box36647_6_gram25_run8_eq (box36647_6_gram25_run16_eq))

def box36647_6_gram25 : Tree 11 := .close 21 0x72107254715470838792749280929842904192a682a6a984a964865491544051502185a6a465a2654265
private theorem box36647_6_gram25_checked : box36647_6_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram25_run (by decide +kernel)

private def box36647_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram24_right.bind (run row36647Orientation.signs 8 0x32103274317471547492438243a892a682a6a984a384a964865482734372874285a682a6a465a265426586547492))).map Grid.toRows)
private def box36647_6_gram26_run0 : Option (Grid 11) := box36647_6_gram26_run0Rows.map Grid.ofRows
private theorem box36647_6_gram26_run0_eq : (box36647_6_gram24_right.bind (run row36647Orientation.signs 8 0x32103274317471547492438243a892a682a6a984a384a964865482734372874285a682a6a465a265426586547492)) = box36647_6_gram26_run0 := by decide +kernel

private def box36647_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram26_run0.bind (run row36647Orientation.signs 8 0x32103274317471547492438243a892a682a6a984a384a964865482734372))).map Grid.toRows)
private def box36647_6_gram26_run8 : Option (Grid 11) := box36647_6_gram26_run8Rows.map Grid.ofRows
private theorem box36647_6_gram26_run8_eq : (box36647_6_gram26_run0.bind (run row36647Orientation.signs 8 0x32103274317471547492438243a892a682a6a984a384a964865482734372)) = box36647_6_gram26_run8 := by decide +kernel

private def box36647_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram26_run8.bind (run row36647Orientation.signs 7 0x32103274317471547492438243a8))).map Grid.toRows)
private def box36647_6_gram26_run16 : Option (Grid 11) := box36647_6_gram26_run16Rows.map Grid.ofRows
private theorem box36647_6_gram26_run16_eq : (box36647_6_gram26_run8.bind (run row36647Orientation.signs 7 0x32103274317471547492438243a8)) = box36647_6_gram26_run16 := by decide +kernel

private theorem box36647_6_gram26_run : box36647_6_gram24_right.bind (run row36647Orientation.signs 23 0x32103274317471547492438243a892a682a6a984a384a964865482734372874285a682a6a465a265426586547492) = box36647_6_gram26_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x32103274317471547492438243a892a682a6a984a384a964865482734372874285a682a6a465a265426586547492 box36647_6_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x32103274317471547492438243a892a682a6a984a384a964865482734372 box36647_6_gram26_run8_eq (box36647_6_gram26_run16_eq))

def box36647_6_gram26 : Tree 11 := .close 23 0x32103274317471547492438243a892a682a6a984a384a964865482734372874285a682a6a465a265426586547492
private theorem box36647_6_gram26_checked : box36647_6_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram26_run (by decide +kernel)

def box36647_6_gram24 : Tree 11 := .split 19 0x321085a68654725474923120321072547492312085a672547492925421547495426595644251 5 6 (57309910024795) box36647_6_gram25 box36647_6_gram26
private theorem box36647_6_gram24_checked : box36647_6_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram24_run box36647_6_gram24_left_eq box36647_6_gram24_right_eq box36647_6_gram25_checked box36647_6_gram26_checked

private def box36647_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram23_right.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a4925431207495a46542652165956461544251))).map Grid.toRows)
private def box36647_6_gram27_run0 : Option (Grid 11) := box36647_6_gram27_run0Rows.map Grid.ofRows
private theorem box36647_6_gram27_run0_eq : (box36647_6_gram23_right.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a4925431207495a46542652165956461544251)) = box36647_6_gram27_run0 := by decide +kernel

private def box36647_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_run0.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a49254))).map Grid.toRows)
private def box36647_6_gram27_run8 : Option (Grid 11) := box36647_6_gram27_run8Rows.map Grid.ofRows
private theorem box36647_6_gram27_run8_eq : (box36647_6_gram27_run0.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a49254)) = box36647_6_gram27_run8 := by decide +kernel

private def box36647_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_run8.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a6))).map Grid.toRows)
private def box36647_6_gram27_run16 : Option (Grid 11) := box36647_6_gram27_run16Rows.map Grid.ofRows
private theorem box36647_6_gram27_run16_eq : (box36647_6_gram27_run8.bind (run row36647Orientation.signs 8 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a6)) = box36647_6_gram27_run16 := by decide +kernel

private def box36647_6_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_run16.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285427254827387428273749287423210725482737492874231203210))).map Grid.toRows)
private def box36647_6_gram27_run24 : Option (Grid 11) := box36647_6_gram27_run24Rows.map Grid.ofRows
private theorem box36647_6_gram27_run24_eq : (box36647_6_gram27_run16.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285427254827387428273749287423210725482737492874231203210)) = box36647_6_gram27_run24 := by decide +kernel

private def box36647_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_run24.bind (run row36647Orientation.signs 8 0x85a682a686547254827374928742854272548273874282737492))).map Grid.toRows)
private def box36647_6_gram27_run32 : Option (Grid 11) := box36647_6_gram27_run32Rows.map Grid.ofRows
private theorem box36647_6_gram27_run32_eq : (box36647_6_gram27_run24.bind (run row36647Orientation.signs 8 0x85a682a686547254827374928742854272548273874282737492)) = box36647_6_gram27_run32 := by decide +kernel

private def box36647_6_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_run32.bind (run row36647Orientation.signs 5 0x85a682a6865472548273))).map Grid.toRows)
private def box36647_6_gram27_run40 : Option (Grid 11) := box36647_6_gram27_run40Rows.map Grid.ofRows
private theorem box36647_6_gram27_run40_eq : (box36647_6_gram27_run32.bind (run row36647Orientation.signs 5 0x85a682a6865472548273)) = box36647_6_gram27_run40 := by decide +kernel

private theorem box36647_6_gram27_run : box36647_6_gram23_right.bind (run row36647Orientation.signs 45 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a4925431207495a46542652165956461544251) = box36647_6_gram27_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a4925431207495a46542652165956461544251 box36647_6_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a49254 box36647_6_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a6 box36647_6_gram27_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x85a682a68654725482737492874285427254827387428273749287423210725482737492874231203210 box36647_6_gram27_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x85a682a686547254827374928742854272548273874282737492 box36647_6_gram27_run32_eq (box36647_6_gram27_run40_eq)))))

private def box36647_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram27_run40 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram27_left : Option (Grid 11) := box36647_6_gram27_leftRows.map Grid.ofRows
private theorem box36647_6_gram27_left_eq : splitChild? row36647Orientation.signs box36647_6_gram27_run40 0 0 5 6 (57309910024795) false = box36647_6_gram27_left := by decide +kernel

private def box36647_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram27_run40 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram27_right : Option (Grid 11) := box36647_6_gram27_rightRows.map Grid.ofRows
private theorem box36647_6_gram27_right_eq : splitChild? row36647Orientation.signs box36647_6_gram27_run40 0 0 5 6 (57309910024795) true = box36647_6_gram27_right := by decide +kernel

private def box36647_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_left.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051502185a6426521659564865461546152))).map Grid.toRows)
private def box36647_6_gram28_run0 : Option (Grid 11) := box36647_6_gram28_run0Rows.map Grid.ofRows
private theorem box36647_6_gram28_run0_eq : (box36647_6_gram27_left.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051502185a6426521659564865461546152)) = box36647_6_gram28_run0 := by decide +kernel

private def box36647_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram28_run0.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051))).map Grid.toRows)
private def box36647_6_gram28_run8 : Option (Grid 11) := box36647_6_gram28_run8Rows.map Grid.ofRows
private theorem box36647_6_gram28_run8_eq : (box36647_6_gram28_run0.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051)) = box36647_6_gram28_run8 := by decide +kernel

private def box36647_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram28_run8.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742))).map Grid.toRows)
private def box36647_6_gram28_run16 : Option (Grid 11) := box36647_6_gram28_run16Rows.map Grid.ofRows
private theorem box36647_6_gram28_run16_eq : (box36647_6_gram28_run8.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708374928742)) = box36647_6_gram28_run16 := by decide +kernel

private def box36647_6_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram28_run16.bind (run row36647Orientation.signs 5 0x80738072874274517021))).map Grid.toRows)
private def box36647_6_gram28_run24 : Option (Grid 11) := box36647_6_gram28_run24Rows.map Grid.ofRows
private theorem box36647_6_gram28_run24_eq : (box36647_6_gram28_run16.bind (run row36647Orientation.signs 5 0x80738072874274517021)) = box36647_6_gram28_run24 := by decide +kernel

private theorem box36647_6_gram28_run : box36647_6_gram27_left.bind (run row36647Orientation.signs 29 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051502185a6426521659564865461546152) = box36647_6_gram28_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051502185a6426521659564865461546152 box36647_6_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051 box36647_6_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x80738072874274517021712082a6865472547154708374928742 box36647_6_gram28_run16_eq (box36647_6_gram28_run24_eq)))

def box36647_6_gram28 : Tree 11 := .close 29 0x80738072874274517021712082a6865472547154708374928742804185a682a681a68654925472544051502185a6426521659564865461546152
private theorem box36647_6_gram28_checked : box36647_6_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram28_run (by decide +kernel)

private def box36647_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram27_right.bind (run row36647Orientation.signs 8 0x8732321082a686a5318481544372854285a682a681a686a5a265426561548273615287428542))).map Grid.toRows)
private def box36647_6_gram29_run0 : Option (Grid 11) := box36647_6_gram29_run0Rows.map Grid.ofRows
private theorem box36647_6_gram29_run0_eq : (box36647_6_gram27_right.bind (run row36647Orientation.signs 8 0x8732321082a686a5318481544372854285a682a681a686a5a265426561548273615287428542)) = box36647_6_gram29_run0 := by decide +kernel

private def box36647_6_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram29_run0.bind (run row36647Orientation.signs 8 0x8732321082a686a5318481544372854285a682a681a6))).map Grid.toRows)
private def box36647_6_gram29_run8 : Option (Grid 11) := box36647_6_gram29_run8Rows.map Grid.ofRows
private theorem box36647_6_gram29_run8_eq : (box36647_6_gram29_run0.bind (run row36647Orientation.signs 8 0x8732321082a686a5318481544372854285a682a681a6)) = box36647_6_gram29_run8 := by decide +kernel

private def box36647_6_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram29_run8.bind (run row36647Orientation.signs 3 0x8732321082a6))).map Grid.toRows)
private def box36647_6_gram29_run16 : Option (Grid 11) := box36647_6_gram29_run16Rows.map Grid.ofRows
private theorem box36647_6_gram29_run16_eq : (box36647_6_gram29_run8.bind (run row36647Orientation.signs 3 0x8732321082a6)) = box36647_6_gram29_run16 := by decide +kernel

private theorem box36647_6_gram29_run : box36647_6_gram27_right.bind (run row36647Orientation.signs 19 0x8732321082a686a5318481544372854285a682a681a686a5a265426561548273615287428542) = box36647_6_gram29_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x8732321082a686a5318481544372854285a682a681a686a5a265426561548273615287428542 box36647_6_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x8732321082a686a5318481544372854285a682a681a6 box36647_6_gram29_run8_eq (box36647_6_gram29_run16_eq))

def box36647_6_gram29 : Tree 11 := .close 19 0x8732321082a686a5318481544372854285a682a681a686a5a265426561548273615287428542
private theorem box36647_6_gram29_checked : box36647_6_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram29_run (by decide +kernel)

def box36647_6_gram27 : Tree 11 := .split 45 0x85a682a6865472548273749287428542725482738742827374928742321072548273749287423120321072548273749287423120321085a682a672547492312032107254749286a4925431207495a46542652165956461544251 5 6 (57309910024795) box36647_6_gram28 box36647_6_gram29
private theorem box36647_6_gram27_checked : box36647_6_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram27_run box36647_6_gram27_left_eq box36647_6_gram27_right_eq box36647_6_gram28_checked box36647_6_gram29_checked

def box36647_6_gram23 : Tree 11 := .split 4 0x86a443a8a4658694 4 5 (31870477412518) box36647_6_gram24 box36647_6_gram27
private theorem box36647_6_gram23_checked : box36647_6_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram23_run box36647_6_gram23_left_eq box36647_6_gram23_right_eq box36647_6_gram24_checked box36647_6_gram27_checked

private def box36647_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram22_right.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a54265216586a48194619498649564856491646154))).map Grid.toRows)
private def box36647_6_gram30_run0 : Option (Grid 11) := box36647_6_gram30_run0Rows.map Grid.ofRows
private theorem box36647_6_gram30_run0_eq : (box36647_6_gram22_right.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a54265216586a48194619498649564856491646154)) = box36647_6_gram30_run0 := by decide +kernel

private def box36647_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_run0.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a542652165))).map Grid.toRows)
private def box36647_6_gram30_run8 : Option (Grid 11) := box36647_6_gram30_run8Rows.map Grid.ofRows
private theorem box36647_6_gram30_run8_eq : (box36647_6_gram30_run0.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a542652165)) = box36647_6_gram30_run8 := by decide +kernel

private def box36647_6_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_run8.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864))).map Grid.toRows)
private def box36647_6_gram30_run16 : Option (Grid 11) := box36647_6_gram30_run16Rows.map Grid.ofRows
private theorem box36647_6_gram30_run16_eq : (box36647_6_gram30_run8.bind (run row36647Orientation.signs 8 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864)) = box36647_6_gram30_run16 := by decide +kernel

private def box36647_6_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_run16.bind (run row36647Orientation.signs 8 0x82737492874272548273749287423210725474923120321072547492))).map Grid.toRows)
private def box36647_6_gram30_run24 : Option (Grid 11) := box36647_6_gram30_run24Rows.map Grid.ofRows
private theorem box36647_6_gram30_run24_eq : (box36647_6_gram30_run16.bind (run row36647Orientation.signs 8 0x82737492874272548273749287423210725474923120321072547492)) = box36647_6_gram30_run24 := by decide +kernel

private def box36647_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_run24.bind (run row36647Orientation.signs 6 0x827374928742725482737492))).map Grid.toRows)
private def box36647_6_gram30_run32 : Option (Grid 11) := box36647_6_gram30_run32Rows.map Grid.ofRows
private theorem box36647_6_gram30_run32_eq : (box36647_6_gram30_run24.bind (run row36647Orientation.signs 6 0x827374928742725482737492)) = box36647_6_gram30_run32 := by decide +kernel

private theorem box36647_6_gram30_run : box36647_6_gram22_right.bind (run row36647Orientation.signs 38 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a54265216586a48194619498649564856491646154) = box36647_6_gram30_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a54265216586a48194619498649564856491646154 box36647_6_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a542652165 box36647_6_gram30_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864 box36647_6_gram30_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x82737492874272548273749287423210725474923120321072547492 box36647_6_gram30_run24_eq (box36647_6_gram30_run32_eq))))

private def box36647_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram30_run32 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram30_left : Option (Grid 11) := box36647_6_gram30_leftRows.map Grid.ofRows
private theorem box36647_6_gram30_left_eq : splitChild? row36647Orientation.signs box36647_6_gram30_run32 0 0 4 5 (31870477412518) false = box36647_6_gram30_left := by decide +kernel

private def box36647_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram30_run32 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram30_right : Option (Grid 11) := box36647_6_gram30_rightRows.map Grid.ofRows
private theorem box36647_6_gram30_right_eq : splitChild? row36647Orientation.signs box36647_6_gram30_run32 0 0 4 5 (31870477412518) true = box36647_6_gram30_right := by decide +kernel

private def box36647_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_left.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a46542659564765492547254769274924251))).map Grid.toRows)
private def box36647_6_gram31_run0 : Option (Grid 11) := box36647_6_gram31_run0Rows.map Grid.ofRows
private theorem box36647_6_gram31_run0_eq : (box36647_6_gram30_left.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a46542659564765492547254769274924251)) = box36647_6_gram31_run0 := by decide +kernel

private def box36647_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram31_run0.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a465))).map Grid.toRows)
private def box36647_6_gram31_run8 : Option (Grid 11) := box36647_6_gram31_run8Rows.map Grid.ofRows
private theorem box36647_6_gram31_run8_eq : (box36647_6_gram31_run0.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a465)) = box36647_6_gram31_run8 := by decide +kernel

private def box36647_6_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram31_run8.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a384))).map Grid.toRows)
private def box36647_6_gram31_run16 : Option (Grid 11) := box36647_6_gram31_run16Rows.map Grid.ofRows
private theorem box36647_6_gram31_run16_eq : (box36647_6_gram31_run8.bind (run row36647Orientation.signs 8 0x3172713232713120327472547154749243a8a384)) = box36647_6_gram31_run16 := by decide +kernel

private def box36647_6_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram31_run16.bind (run row36647Orientation.signs 2 0x31727132))).map Grid.toRows)
private def box36647_6_gram31_run24 : Option (Grid 11) := box36647_6_gram31_run24Rows.map Grid.ofRows
private theorem box36647_6_gram31_run24_eq : (box36647_6_gram31_run16.bind (run row36647Orientation.signs 2 0x31727132)) = box36647_6_gram31_run24 := by decide +kernel

private theorem box36647_6_gram31_run : box36647_6_gram30_left.bind (run row36647Orientation.signs 26 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a46542659564765492547254769274924251) = box36647_6_gram31_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a46542659564765492547254769274924251 box36647_6_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a465 box36647_6_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x3172713232713120327472547154749243a8a384 box36647_6_gram31_run16_eq (box36647_6_gram31_run24_eq)))

def box36647_6_gram31 : Tree 11 := .close 26 0x3172713232713120327472547154749243a8a3849254725421547492437243a87496a46542659564765492547254769274924251
private theorem box36647_6_gram31_checked : box36647_6_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram31_run (by decide +kernel)

private def box36647_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram30_right.bind (run row36647Orientation.signs 8 0x42104075507421547083807387927492809298424051502182a942652165a964926492547254615482737492a452874242519541))).map Grid.toRows)
private def box36647_6_gram32_run0 : Option (Grid 11) := box36647_6_gram32_run0Rows.map Grid.ofRows
private theorem box36647_6_gram32_run0_eq : (box36647_6_gram30_right.bind (run row36647Orientation.signs 8 0x42104075507421547083807387927492809298424051502182a942652165a964926492547254615482737492a452874242519541)) = box36647_6_gram32_run0 := by decide +kernel

private def box36647_6_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram32_run0.bind (run row36647Orientation.signs 8 0x42104075507421547083807387927492809298424051502182a942652165a96492649254))).map Grid.toRows)
private def box36647_6_gram32_run8 : Option (Grid 11) := box36647_6_gram32_run8Rows.map Grid.ofRows
private theorem box36647_6_gram32_run8_eq : (box36647_6_gram32_run0.bind (run row36647Orientation.signs 8 0x42104075507421547083807387927492809298424051502182a942652165a96492649254)) = box36647_6_gram32_run8 := by decide +kernel

private def box36647_6_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram32_run8.bind (run row36647Orientation.signs 8 0x4210407550742154708380738792749280929842))).map Grid.toRows)
private def box36647_6_gram32_run16 : Option (Grid 11) := box36647_6_gram32_run16Rows.map Grid.ofRows
private theorem box36647_6_gram32_run16_eq : (box36647_6_gram32_run8.bind (run row36647Orientation.signs 8 0x4210407550742154708380738792749280929842)) = box36647_6_gram32_run16 := by decide +kernel

private def box36647_6_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram32_run16.bind (run row36647Orientation.signs 2 0x42104075))).map Grid.toRows)
private def box36647_6_gram32_run24 : Option (Grid 11) := box36647_6_gram32_run24Rows.map Grid.ofRows
private theorem box36647_6_gram32_run24_eq : (box36647_6_gram32_run16.bind (run row36647Orientation.signs 2 0x42104075)) = box36647_6_gram32_run24 := by decide +kernel

private theorem box36647_6_gram32_run : box36647_6_gram30_right.bind (run row36647Orientation.signs 26 0x42104075507421547083807387927492809298424051502182a942652165a964926492547254615482737492a452874242519541) = box36647_6_gram32_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x42104075507421547083807387927492809298424051502182a942652165a964926492547254615482737492a452874242519541 box36647_6_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x42104075507421547083807387927492809298424051502182a942652165a96492649254 box36647_6_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4210407550742154708380738792749280929842 box36647_6_gram32_run16_eq (box36647_6_gram32_run24_eq)))

def box36647_6_gram32 : Tree 11 := .close 26 0x42104075507421547083807387927492809298424051502182a942652165a964926492547254615482737492a452874242519541
private theorem box36647_6_gram32_checked : box36647_6_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram32_run (by decide +kernel)

def box36647_6_gram30 : Tree 11 := .split 38 0x827374928742725482737492874232107254749231203210725474927254749290413120321082a674959864925486a140515021312082a54265216586a48194619498649564856491646154 4 5 (31870477412518) box36647_6_gram31 box36647_6_gram32
private theorem box36647_6_gram30_checked : box36647_6_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram30_run box36647_6_gram30_left_eq box36647_6_gram30_right_eq box36647_6_gram31_checked box36647_6_gram32_checked

def box36647_6_gram22 : Tree 11 := .split 8 0xa465a4524265915442a69564a4524251 4 6 (-171787356780043) box36647_6_gram23 box36647_6_gram30
private theorem box36647_6_gram22_checked : box36647_6_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram22_run box36647_6_gram22_left_eq box36647_6_gram22_right_eq box36647_6_gram23_checked box36647_6_gram30_checked

def box36647_6_gram16 : Tree 11 := .split 8 0x2165619491546152a265216595646152 4 5 (19150761106380) box36647_6_gram17 box36647_6_gram22
theorem box36647_6_gram16_checked : box36647_6_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram16_run box36647_6_gram16_left_eq box36647_6_gram16_right_eq box36647_6_gram17_checked box36647_6_gram22_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
