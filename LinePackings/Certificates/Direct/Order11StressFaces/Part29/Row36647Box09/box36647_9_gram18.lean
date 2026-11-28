module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram17_left.bind (run row36647Orientation.signs 8 0x2165615221a661949154a26595646152))).map Grid.toRows)
private def box36647_9_gram18_run0 : Option (Grid 11) := box36647_9_gram18_run0Rows.map Grid.ofRows
private theorem box36647_9_gram18_run0_eq : (box36647_9_gram17_left.bind (run row36647Orientation.signs 8 0x2165615221a661949154a26595646152)) = box36647_9_gram18_run0 := by decide +kernel

private theorem box36647_9_gram18_run : box36647_9_gram17_left.bind (run row36647Orientation.signs 8 0x2165615221a661949154a26595646152) = box36647_9_gram18_run0 :=
  box36647_9_gram18_run0_eq

private def box36647_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram18_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram18_left : Option (Grid 11) := box36647_9_gram18_leftRows.map Grid.ofRows
private theorem box36647_9_gram18_left_eq : splitChild? row36647Orientation.signs box36647_9_gram18_run0 0 0 4 5 (22478031068008) false = box36647_9_gram18_left := by decide +kernel

private def box36647_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram18_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram18_right : Option (Grid 11) := box36647_9_gram18_rightRows.map Grid.ofRows
private theorem box36647_9_gram18_right_eq : splitChild? row36647Orientation.signs box36647_9_gram18_run0 0 0 4 5 (22478031068008) true = box36647_9_gram18_right := by decide +kernel

private def box36647_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram18_left.bind (run row36647Orientation.signs 6 0xa4659154a452426542519541))).map Grid.toRows)
private def box36647_9_gram19_run0 : Option (Grid 11) := box36647_9_gram19_run0Rows.map Grid.ofRows
private theorem box36647_9_gram19_run0_eq : (box36647_9_gram18_left.bind (run row36647Orientation.signs 6 0xa4659154a452426542519541)) = box36647_9_gram19_run0 := by decide +kernel

private theorem box36647_9_gram19_run : box36647_9_gram18_left.bind (run row36647Orientation.signs 6 0xa4659154a452426542519541) = box36647_9_gram19_run0 :=
  box36647_9_gram19_run0_eq

private def box36647_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram19_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram19_left : Option (Grid 11) := box36647_9_gram19_leftRows.map Grid.ofRows
private theorem box36647_9_gram19_left_eq : splitChild? row36647Orientation.signs box36647_9_gram19_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram19_left := by decide +kernel

private def box36647_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram19_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram19_right : Option (Grid 11) := box36647_9_gram19_rightRows.map Grid.ofRows
private theorem box36647_9_gram19_right_eq : splitChild? row36647Orientation.signs box36647_9_gram19_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram19_right := by decide +kernel

private def box36647_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram19_left.bind (run row36647Orientation.signs 8 0x85a6865485a6a984a96486549154312085a67495a465216586a4869461949564))).map Grid.toRows)
private def box36647_9_gram20_run0 : Option (Grid 11) := box36647_9_gram20_run0Rows.map Grid.ofRows
private theorem box36647_9_gram20_run0_eq : (box36647_9_gram19_left.bind (run row36647Orientation.signs 8 0x85a6865485a6a984a96486549154312085a67495a465216586a4869461949564)) = box36647_9_gram20_run0 := by decide +kernel

private def box36647_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram20_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6a984a964865491543120))).map Grid.toRows)
private def box36647_9_gram20_run8 : Option (Grid 11) := box36647_9_gram20_run8Rows.map Grid.ofRows
private theorem box36647_9_gram20_run8_eq : (box36647_9_gram20_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6a984a964865491543120)) = box36647_9_gram20_run8 := by decide +kernel

private theorem box36647_9_gram20_run : box36647_9_gram19_left.bind (run row36647Orientation.signs 16 0x85a6865485a6a984a96486549154312085a67495a465216586a4869461949564) = box36647_9_gram20_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6a984a96486549154312085a67495a465216586a4869461949564 box36647_9_gram20_run0_eq (box36647_9_gram20_run8_eq)

private def box36647_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram20_run8 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram20_left : Option (Grid 11) := box36647_9_gram20_leftRows.map Grid.ofRows
private theorem box36647_9_gram20_left_eq : splitChild? row36647Orientation.signs box36647_9_gram20_run8 0 0 5 6 (60200535394214) false = box36647_9_gram20_left := by decide +kernel

private def box36647_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram20_run8 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram20_right : Option (Grid 11) := box36647_9_gram20_rightRows.map Grid.ofRows
private theorem box36647_9_gram20_right_eq : splitChild? row36647Orientation.signs box36647_9_gram20_run8 0 0 5 6 (60200535394214) true = box36647_9_gram20_right := by decide +kernel

private def box36647_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram20_left.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a692a6a465a26542652165956485648654))).map Grid.toRows)
private def box36647_9_gram21_run0 : Option (Grid 11) := box36647_9_gram21_run0Rows.map Grid.ofRows
private theorem box36647_9_gram21_run0_eq : (box36647_9_gram20_left.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a692a6a465a26542652165956485648654)) = box36647_9_gram21_run0 := by decide +kernel

private def box36647_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run0.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a6))).map Grid.toRows)
private def box36647_9_gram21_run8 : Option (Grid 11) := box36647_9_gram21_run8Rows.map Grid.ofRows
private theorem box36647_9_gram21_run8_eq : (box36647_9_gram21_run0.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a6)) = box36647_9_gram21_run8 := by decide +kernel

private def box36647_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run8.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654))).map Grid.toRows)
private def box36647_9_gram21_run16 : Option (Grid 11) := box36647_9_gram21_run16Rows.map Grid.ofRows
private theorem box36647_9_gram21_run16_eq : (box36647_9_gram21_run8.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654)) = box36647_9_gram21_run16 := by decide +kernel

private def box36647_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run16.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041))).map Grid.toRows)
private def box36647_9_gram21_run24 : Option (Grid 11) := box36647_9_gram21_run24Rows.map Grid.ofRows
private theorem box36647_9_gram21_run24_eq : (box36647_9_gram21_run16.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041)) = box36647_9_gram21_run24 := by decide +kernel

private def box36647_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run24.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a6716576948654))).map Grid.toRows)
private def box36647_9_gram21_run32 : Option (Grid 11) := box36647_9_gram21_run32Rows.map Grid.ofRows
private theorem box36647_9_gram21_run32_eq : (box36647_9_gram21_run24.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742705160517120509785a6716576948654)) = box36647_9_gram21_run32 := by decide +kernel

private def box36647_9_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run32.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742))).map Grid.toRows)
private def box36647_9_gram21_run40 : Option (Grid 11) := box36647_9_gram21_run40Rows.map Grid.ofRows
private theorem box36647_9_gram21_run40_eq : (box36647_9_gram21_run32.bind (run row36647Orientation.signs 8 0x80655074865470838073749280929072607250628742)) = box36647_9_gram21_run40 := by decide +kernel

private def box36647_9_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram21_run40.bind (run row36647Orientation.signs 3 0x806550748654))).map Grid.toRows)
private def box36647_9_gram21_run48 : Option (Grid 11) := box36647_9_gram21_run48Rows.map Grid.ofRows
private theorem box36647_9_gram21_run48_eq : (box36647_9_gram21_run40.bind (run row36647Orientation.signs 3 0x806550748654)) = box36647_9_gram21_run48 := by decide +kernel

private theorem box36647_9_gram21_run : box36647_9_gram20_left.bind (run row36647Orientation.signs 51 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a692a6a465a26542652165956485648654) = box36647_9_gram21_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a692a6a465a26542652165956485648654 box36647_9_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a6 box36647_9_gram21_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654 box36647_9_gram21_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041 box36647_9_gram21_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x80655074865470838073749280929072607250628742705160517120509785a6716576948654 box36647_9_gram21_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x80655074865470838073749280929072607250628742 box36647_9_gram21_run40_eq (box36647_9_gram21_run48_eq))))))

def box36647_9_gram21 : Tree 11 := .close 51 0x80655074865470838073749280929072607250628742705160517120509785a671657694865472547154708382738792749280929041321085a692a682a6a984a96498648654725491547492405150213120321085a692a6a465a26542652165956485648654
private theorem box36647_9_gram21_checked : box36647_9_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram21_run (by decide +kernel)

private def box36647_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram20_right.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a96498648654405150213120321085a6a465a26542652165))).map Grid.toRows)
private def box36647_9_gram22_run0 : Option (Grid 11) := box36647_9_gram22_run0Rows.map Grid.ofRows
private theorem box36647_9_gram22_run0_eq : (box36647_9_gram20_right.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a96498648654405150213120321085a6a465a26542652165)) = box36647_9_gram22_run0 := by decide +kernel

private def box36647_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram22_run0.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a964986486544051))).map Grid.toRows)
private def box36647_9_gram22_run8 : Option (Grid 11) := box36647_9_gram22_run8Rows.map Grid.ofRows
private theorem box36647_9_gram22_run8_eq : (box36647_9_gram22_run0.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a964986486544051)) = box36647_9_gram22_run8 := by decide +kernel

private def box36647_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram22_run8.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a986865472547083879274928092938290413210))).map Grid.toRows)
private def box36647_9_gram22_run16 : Option (Grid 11) := box36647_9_gram22_run16Rows.map Grid.ofRows
private theorem box36647_9_gram22_run16_eq : (box36647_9_gram22_run8.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a986865472547083879274928092938290413210)) = box36647_9_gram22_run16 := by decide +kernel

private def box36647_9_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram22_run16.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a9868654))).map Grid.toRows)
private def box36647_9_gram22_run24 : Option (Grid 11) := box36647_9_gram22_run24Rows.map Grid.ofRows
private theorem box36647_9_gram22_run24_eq : (box36647_9_gram22_run16.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072984287428230329792a682a6a9868654)) = box36647_9_gram22_run24 := by decide +kernel

private def box36647_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram22_run24.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072))).map Grid.toRows)
private def box36647_9_gram22_run32 : Option (Grid 11) := box36647_9_gram22_run32Rows.map Grid.ofRows
private theorem box36647_9_gram22_run32_eq : (box36647_9_gram22_run24.bind (run row36647Orientation.signs 8 0x209772549283708380737492809293729072)) = box36647_9_gram22_run32 := by decide +kernel

private def box36647_9_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram22_run32.bind (run row36647Orientation.signs 1 0x2097))).map Grid.toRows)
private def box36647_9_gram22_run40 : Option (Grid 11) := box36647_9_gram22_run40Rows.map Grid.ofRows
private theorem box36647_9_gram22_run40_eq : (box36647_9_gram22_run32.bind (run row36647Orientation.signs 1 0x2097)) = box36647_9_gram22_run40 := by decide +kernel

private theorem box36647_9_gram22_run : box36647_9_gram20_right.bind (run row36647Orientation.signs 41 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a96498648654405150213120321085a6a465a26542652165) = box36647_9_gram22_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a96498648654405150213120321085a6a465a26542652165 box36647_9_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a964986486544051 box36647_9_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x209772549283708380737492809293729072984287428230329792a682a6a986865472547083879274928092938290413210 box36647_9_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x209772549283708380737492809293729072984287428230329792a682a6a9868654 box36647_9_gram22_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x209772549283708380737492809293729072 box36647_9_gram22_run32_eq (box36647_9_gram22_run40_eq)))))

def box36647_9_gram22 : Tree 11 := .close 41 0x209772549283708380737492809293729072984287428230329792a682a6a98686547254708387927492809293829041321085a692a682a6a984a96498648654405150213120321085a6a465a26542652165
private theorem box36647_9_gram22_checked : box36647_9_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram22_run (by decide +kernel)

def box36647_9_gram20 : Tree 11 := .split 16 0x85a6865485a6a984a96486549154312085a67495a465216586a4869461949564 5 6 (60200535394214) box36647_9_gram21 box36647_9_gram22
private theorem box36647_9_gram20_checked : box36647_9_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram20_run box36647_9_gram20_left_eq box36647_9_gram20_right_eq box36647_9_gram21_checked box36647_9_gram22_checked

private def box36647_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram19_right.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967692765492547495a4654265216561949564))).map Grid.toRows)
private def box36647_9_gram23_run0 : Option (Grid 11) := box36647_9_gram23_run0Rows.map Grid.ofRows
private theorem box36647_9_gram23_run0_eq : (box36647_9_gram19_right.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967692765492547495a4654265216561949564)) = box36647_9_gram23_run0 := by decide +kernel

private def box36647_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram23_run0.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967692))).map Grid.toRows)
private def box36647_9_gram23_run8 : Option (Grid 11) := box36647_9_gram23_run8Rows.map Grid.ofRows
private theorem box36647_9_gram23_run8_eq : (box36647_9_gram23_run0.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967692)) = box36647_9_gram23_run8 := by decide +kernel

private def box36647_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram23_run8.bind (run row36647Orientation.signs 6 0x749676547496765432107496))).map Grid.toRows)
private def box36647_9_gram23_run16 : Option (Grid 11) := box36647_9_gram23_run16Rows.map Grid.ofRows
private theorem box36647_9_gram23_run16_eq : (box36647_9_gram23_run8.bind (run row36647Orientation.signs 6 0x749676547496765432107496)) = box36647_9_gram23_run16 := by decide +kernel

private theorem box36647_9_gram23_run : box36647_9_gram19_right.bind (run row36647Orientation.signs 22 0x74967654749676543210749676543120321074967654312074967692765492547495a4654265216561949564) = box36647_9_gram23_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x74967654749676543210749676543120321074967654312074967692765492547495a4654265216561949564 box36647_9_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x74967654749676543210749676543120321074967654312074967692 box36647_9_gram23_run8_eq (box36647_9_gram23_run16_eq))

private def box36647_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram23_run16 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram23_left : Option (Grid 11) := box36647_9_gram23_leftRows.map Grid.ofRows
private theorem box36647_9_gram23_left_eq : splitChild? row36647Orientation.signs box36647_9_gram23_run16 0 0 4 6 (-160793880264100) false = box36647_9_gram23_left := by decide +kernel

private def box36647_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram23_run16 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram23_right : Option (Grid 11) := box36647_9_gram23_rightRows.map Grid.ofRows
private theorem box36647_9_gram23_right_eq : splitChild? row36647Orientation.signs box36647_9_gram23_run16 0 0 4 6 (-160793880264100) true = box36647_9_gram23_right := by decide +kernel

private def box36647_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram23_left.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496a4654265216586a48694619495647654))).map Grid.toRows)
private def box36647_9_gram24_run0 : Option (Grid 11) := box36647_9_gram24_run0Rows.map Grid.ofRows
private theorem box36647_9_gram24_run0_eq : (box36647_9_gram23_left.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496a4654265216586a48694619495647654)) = box36647_9_gram24_run0 := by decide +kernel

private def box36647_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run0.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496))).map Grid.toRows)
private def box36647_9_gram24_run8 : Option (Grid 11) := box36647_9_gram24_run8Rows.map Grid.ofRows
private theorem box36647_9_gram24_run8_eq : (box36647_9_gram24_run0.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496)) = box36647_9_gram24_run8 := by decide +kernel

private def box36647_9_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run8.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a964))).map Grid.toRows)
private def box36647_9_gram24_run16 : Option (Grid 11) := box36647_9_gram24_run16Rows.map Grid.ofRows
private theorem box36647_9_gram24_run16_eq : (box36647_9_gram24_run8.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a964)) = box36647_9_gram24_run16 := by decide +kernel

private def box36647_9_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run16.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a59864))).map Grid.toRows)
private def box36647_9_gram24_run24 : Option (Grid 11) := box36647_9_gram24_run24Rows.map Grid.ofRows
private theorem box36647_9_gram24_run24_eq : (box36647_9_gram24_run16.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a59864)) = box36647_9_gram24_run24 := by decide +kernel

private def box36647_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run24.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083))).map Grid.toRows)
private def box36647_9_gram24_run32 : Option (Grid 11) := box36647_9_gram24_run32Rows.map Grid.ofRows
private theorem box36647_9_gram24_run32_eq : (box36647_9_gram24_run24.bind (run row36647Orientation.signs 8 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083)) = box36647_9_gram24_run32 := by decide +kernel

private def box36647_9_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run32.bind (run row36647Orientation.signs 8 0x6052605150977083807287429041749676947654725470838273))).map Grid.toRows)
private def box36647_9_gram24_run40 : Option (Grid 11) := box36647_9_gram24_run40Rows.map Grid.ofRows
private theorem box36647_9_gram24_run40_eq : (box36647_9_gram24_run32.bind (run row36647Orientation.signs 8 0x6052605150977083807287429041749676947654725470838273)) = box36647_9_gram24_run40 := by decide +kernel

private def box36647_9_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram24_run40.bind (run row36647Orientation.signs 5 0x60526051509770838072))).map Grid.toRows)
private def box36647_9_gram24_run48 : Option (Grid 11) := box36647_9_gram24_run48Rows.map Grid.ofRows
private theorem box36647_9_gram24_run48_eq : (box36647_9_gram24_run40.bind (run row36647Orientation.signs 5 0x60526051509770838072)) = box36647_9_gram24_run48 := by decide +kernel

private theorem box36647_9_gram24_run : box36647_9_gram23_left.bind (run row36647Orientation.signs 53 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496a4654265216586a48694619495647654) = box36647_9_gram24_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496a4654265216586a48694619495647654 box36647_9_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496 box36647_9_gram24_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a964 box36647_9_gram24_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a59864 box36647_9_gram24_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083 box36647_9_gram24_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x6052605150977083807287429041749676947654725470838273 box36647_9_gram24_run40_eq (box36647_9_gram24_run48_eq))))))

def box36647_9_gram24 : Tree 11 := .close 53 0x605260515097708380728742904174967694765472547083827380929072407287427496765472547083827376928092874282a9749682a598647654725476927492904186a4a984a96485649254725491544051502185a67496a4654265216586a48694619495647654
private theorem box36647_9_gram24_checked : box36647_9_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram24_run (by decide +kernel)

private def box36647_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram23_right.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654))).map Grid.toRows)
private def box36647_9_gram25_run0 : Option (Grid 11) := box36647_9_gram25_run0Rows.map Grid.ofRows
private theorem box36647_9_gram25_run0_eq : (box36647_9_gram23_right.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654)) = box36647_9_gram25_run0 := by decide +kernel

private def box36647_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run0.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4))).map Grid.toRows)
private def box36647_9_gram25_run8 : Option (Grid 11) := box36647_9_gram25_run8Rows.map Grid.ofRows
private theorem box36647_9_gram25_run8_eq : (box36647_9_gram25_run0.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4)) = box36647_9_gram25_run8 := by decide +kernel

private def box36647_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run8.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051))).map Grid.toRows)
private def box36647_9_gram25_run16 : Option (Grid 11) := box36647_9_gram25_run16Rows.map Grid.ofRows
private theorem box36647_9_gram25_run16_eq : (box36647_9_gram25_run8.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051)) = box36647_9_gram25_run16 := by decide +kernel

private def box36647_9_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run16.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496))).map Grid.toRows)
private def box36647_9_gram25_run24 : Option (Grid 11) := box36647_9_gram25_run24Rows.map Grid.ofRows
private theorem box36647_9_gram25_run24_eq : (box36647_9_gram25_run16.bind (run row36647Orientation.signs 8 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496)) = box36647_9_gram25_run24 := by decide +kernel

private def box36647_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run24.bind (run row36647Orientation.signs 8 0x90757083807380929072506287429051605150977496957476547254708382737692809290728742749676547254))).map Grid.toRows)
private def box36647_9_gram25_run32 : Option (Grid 11) := box36647_9_gram25_run32Rows.map Grid.ofRows
private theorem box36647_9_gram25_run32_eq : (box36647_9_gram25_run24.bind (run row36647Orientation.signs 8 0x90757083807380929072506287429051605150977496957476547254708382737692809290728742749676547254)) = box36647_9_gram25_run32 := by decide +kernel

private def box36647_9_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run32.bind (run row36647Orientation.signs 8 0x907570838073809290725062874290516051509774969574765472547083))).map Grid.toRows)
private def box36647_9_gram25_run40 : Option (Grid 11) := box36647_9_gram25_run40Rows.map Grid.ofRows
private theorem box36647_9_gram25_run40_eq : (box36647_9_gram25_run32.bind (run row36647Orientation.signs 8 0x907570838073809290725062874290516051509774969574765472547083)) = box36647_9_gram25_run40 := by decide +kernel

private def box36647_9_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram25_run40.bind (run row36647Orientation.signs 7 0x9075708380738092907250628742))).map Grid.toRows)
private def box36647_9_gram25_run48 : Option (Grid 11) := box36647_9_gram25_run48Rows.map Grid.ofRows
private theorem box36647_9_gram25_run48_eq : (box36647_9_gram25_run40.bind (run row36647Orientation.signs 7 0x9075708380738092907250628742)) = box36647_9_gram25_run48 := by decide +kernel

private theorem box36647_9_gram25_run : box36647_9_gram23_right.bind (run row36647Orientation.signs 55 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654) = box36647_9_gram25_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654 box36647_9_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4 box36647_9_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051 box36647_9_gram25_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496 box36647_9_gram25_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x90757083807380929072506287429051605150977496957476547254708382737692809290728742749676547254 box36647_9_gram25_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x907570838073809290725062874290516051509774969574765472547083 box36647_9_gram25_run40_eq (box36647_9_gram25_run48_eq))))))

def box36647_9_gram25 : Tree 11 := .close 55 0x9075708380738092907250628742905160515097749695747654725470838273769280929072874274967654725470838273769280928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654
private theorem box36647_9_gram25_checked : box36647_9_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram25_run (by decide +kernel)

def box36647_9_gram23 : Tree 11 := .split 22 0x74967654749676543210749676543120321074967654312074967692765492547495a4654265216561949564 4 6 (-160793880264100) box36647_9_gram24 box36647_9_gram25
private theorem box36647_9_gram23_checked : box36647_9_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram23_run box36647_9_gram23_left_eq box36647_9_gram23_right_eq box36647_9_gram24_checked box36647_9_gram25_checked

def box36647_9_gram19 : Tree 11 := .split 6 0xa4659154a452426542519541 4 6 (-173368048372835) box36647_9_gram20 box36647_9_gram23
private theorem box36647_9_gram19_checked : box36647_9_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram19_run box36647_9_gram19_left_eq box36647_9_gram19_right_eq box36647_9_gram20_checked box36647_9_gram23_checked

private def box36647_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram18_right.bind (run row36647Orientation.signs 3 0x425121656154))).map Grid.toRows)
private def box36647_9_gram26_run0 : Option (Grid 11) := box36647_9_gram26_run0Rows.map Grid.ofRows
private theorem box36647_9_gram26_run0_eq : (box36647_9_gram18_right.bind (run row36647Orientation.signs 3 0x425121656154)) = box36647_9_gram26_run0 := by decide +kernel

private theorem box36647_9_gram26_run : box36647_9_gram18_right.bind (run row36647Orientation.signs 3 0x425121656154) = box36647_9_gram26_run0 :=
  box36647_9_gram26_run0_eq

private def box36647_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram26_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram26_left : Option (Grid 11) := box36647_9_gram26_leftRows.map Grid.ofRows
private theorem box36647_9_gram26_left_eq : splitChild? row36647Orientation.signs box36647_9_gram26_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram26_left := by decide +kernel

private def box36647_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram26_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram26_right : Option (Grid 11) := box36647_9_gram26_rightRows.map Grid.ofRows
private theorem box36647_9_gram26_right_eq : splitChild? row36647Orientation.signs box36647_9_gram26_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram26_right := by decide +kernel

private def box36647_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram26_left.bind (run row36647Orientation.signs 3 0xa45242658694))).map Grid.toRows)
private def box36647_9_gram27_run0 : Option (Grid 11) := box36647_9_gram27_run0Rows.map Grid.ofRows
private theorem box36647_9_gram27_run0_eq : (box36647_9_gram26_left.bind (run row36647Orientation.signs 3 0xa45242658694)) = box36647_9_gram27_run0 := by decide +kernel

private theorem box36647_9_gram27_run : box36647_9_gram26_left.bind (run row36647Orientation.signs 3 0xa45242658694) = box36647_9_gram27_run0 :=
  box36647_9_gram27_run0_eq

private def box36647_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram27_run0 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram27_left : Option (Grid 11) := box36647_9_gram27_leftRows.map Grid.ofRows
private theorem box36647_9_gram27_left_eq : splitChild? row36647Orientation.signs box36647_9_gram27_run0 0 0 4 5 (35052199176743) false = box36647_9_gram27_left := by decide +kernel

private def box36647_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram27_run0 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram27_right : Option (Grid 11) := box36647_9_gram27_rightRows.map Grid.ofRows
private theorem box36647_9_gram27_right_eq : splitChild? row36647Orientation.signs box36647_9_gram27_run0 0 0 4 5 (35052199176743) true = box36647_9_gram27_right := by decide +kernel

private def box36647_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram27_left.bind (run row36647Orientation.signs 8 0x85a68654312085a686a491542154a465426595644251))).map Grid.toRows)
private def box36647_9_gram28_run0 : Option (Grid 11) := box36647_9_gram28_run0Rows.map Grid.ofRows
private theorem box36647_9_gram28_run0_eq : (box36647_9_gram27_left.bind (run row36647Orientation.signs 8 0x85a68654312085a686a491542154a465426595644251)) = box36647_9_gram28_run0 := by decide +kernel

private def box36647_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram28_run0.bind (run row36647Orientation.signs 3 0x85a686543120))).map Grid.toRows)
private def box36647_9_gram28_run8 : Option (Grid 11) := box36647_9_gram28_run8Rows.map Grid.ofRows
private theorem box36647_9_gram28_run8_eq : (box36647_9_gram28_run0.bind (run row36647Orientation.signs 3 0x85a686543120)) = box36647_9_gram28_run8 := by decide +kernel

private theorem box36647_9_gram28_run : box36647_9_gram27_left.bind (run row36647Orientation.signs 11 0x85a68654312085a686a491542154a465426595644251) = box36647_9_gram28_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a68654312085a686a491542154a465426595644251 box36647_9_gram28_run0_eq (box36647_9_gram28_run8_eq)

private def box36647_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram28_run8 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram28_left : Option (Grid 11) := box36647_9_gram28_leftRows.map Grid.ofRows
private theorem box36647_9_gram28_left_eq : splitChild? row36647Orientation.signs box36647_9_gram28_run8 0 0 5 6 (60200535394214) false = box36647_9_gram28_left := by decide +kernel

private def box36647_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram28_run8 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram28_right : Option (Grid 11) := box36647_9_gram28_rightRows.map Grid.ofRows
private theorem box36647_9_gram28_right_eq : splitChild? row36647Orientation.signs box36647_9_gram28_run8 0 0 5 6 (60200535394214) true = box36647_9_gram28_right := by decide +kernel

private def box36647_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram28_left.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964865485a6a465a2654265216586546154))).map Grid.toRows)
private def box36647_9_gram29_run0 : Option (Grid 11) := box36647_9_gram29_run0Rows.map Grid.ofRows
private theorem box36647_9_gram29_run0_eq : (box36647_9_gram28_left.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964865485a6a465a2654265216586546154)) = box36647_9_gram29_run0 := by decide +kernel

private def box36647_9_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run0.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964))).map Grid.toRows)
private def box36647_9_gram29_run8 : Option (Grid 11) := box36647_9_gram29_run8Rows.map Grid.ofRows
private theorem box36647_9_gram29_run8_eq : (box36647_9_gram29_run0.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964)) = box36647_9_gram29_run8 := by decide +kernel

private def box36647_9_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a6))).map Grid.toRows)
private def box36647_9_gram29_run16 : Option (Grid 11) := box36647_9_gram29_run16Rows.map Grid.ofRows
private theorem box36647_9_gram29_run16_eq : (box36647_9_gram29_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a6)) = box36647_9_gram29_run16 := by decide +kernel

private def box36647_9_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run16.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742))).map Grid.toRows)
private def box36647_9_gram29_run24 : Option (Grid 11) := box36647_9_gram29_run24Rows.map Grid.ofRows
private theorem box36647_9_gram29_run24_eq : (box36647_9_gram29_run16.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742)) = box36647_9_gram29_run24 := by decide +kernel

private def box36647_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run24.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a6))).map Grid.toRows)
private def box36647_9_gram29_run32 : Option (Grid 11) := box36647_9_gram29_run32Rows.map Grid.ofRows
private theorem box36647_9_gram29_run32_eq : (box36647_9_gram29_run24.bind (run row36647Orientation.signs 8 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a6)) = box36647_9_gram29_run32 := by decide +kernel

private def box36647_9_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run32.bind (run row36647Orientation.signs 8 0x3210329882a6928686a531755374715474924382))).map Grid.toRows)
private def box36647_9_gram29_run40 : Option (Grid 11) := box36647_9_gram29_run40Rows.map Grid.ofRows
private theorem box36647_9_gram29_run40_eq : (box36647_9_gram29_run32.bind (run row36647Orientation.signs 8 0x3210329882a6928686a531755374715474924382)) = box36647_9_gram29_run40 := by decide +kernel

private def box36647_9_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram29_run40.bind (run row36647Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box36647_9_gram29_run48 : Option (Grid 11) := box36647_9_gram29_run48Rows.map Grid.ofRows
private theorem box36647_9_gram29_run48_eq : (box36647_9_gram29_run40.bind (run row36647Orientation.signs 2 0x32103298)) = box36647_9_gram29_run48 := by decide +kernel

private theorem box36647_9_gram29_run : box36647_9_gram28_left.bind (run row36647Orientation.signs 50 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964865485a6a465a2654265216586546154) = box36647_9_gram29_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964865485a6a465a2654265216586546154 box36647_9_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964 box36647_9_gram29_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a6 box36647_9_gram29_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742 box36647_9_gram29_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a6 box36647_9_gram29_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x3210329882a6928686a531755374715474924382 box36647_9_gram29_run40_eq (box36647_9_gram29_run48_eq))))))

def box36647_9_gram29 : Tree 11 := .close 50 0x3210329882a6928686a5317553747154749243829372984285425341312043a8538782a69286a384328486548273437298428742321072548273749287423120321085a682a686547254749285a692a6a984a964865485a6a465a2654265216586546154
private theorem box36647_9_gram29_checked : box36647_9_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram29_run (by decide +kernel)

private def box36647_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram28_right.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a9648654405150213120321085a6a465a26542652165865461546152))).map Grid.toRows)
private def box36647_9_gram30_run0 : Option (Grid 11) := box36647_9_gram30_run0Rows.map Grid.ofRows
private theorem box36647_9_gram30_run0_eq : (box36647_9_gram28_right.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a9648654405150213120321085a6a465a26542652165865461546152)) = box36647_9_gram30_run0 := by decide +kernel

private def box36647_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run0.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a96486544051502131203210))).map Grid.toRows)
private def box36647_9_gram30_run8 : Option (Grid 11) := box36647_9_gram30_run8Rows.map Grid.ofRows
private theorem box36647_9_gram30_run8_eq : (box36647_9_gram30_run0.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a96486544051502131203210)) = box36647_9_gram30_run8 := by decide +kernel

private def box36647_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run8.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a6))).map Grid.toRows)
private def box36647_9_gram30_run16 : Option (Grid 11) := box36647_9_gram30_run16Rows.map Grid.ofRows
private theorem box36647_9_gram30_run16_eq : (box36647_9_gram30_run8.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a6)) = box36647_9_gram30_run16 := by decide +kernel

private def box36647_9_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run16.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6))).map Grid.toRows)
private def box36647_9_gram30_run24 : Option (Grid 11) := box36647_9_gram30_run24Rows.map Grid.ofRows
private theorem box36647_9_gram30_run24_eq : (box36647_9_gram30_run16.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6)) = box36647_9_gram30_run24 := by decide +kernel

private def box36647_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run24.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a68165865472547083))).map Grid.toRows)
private def box36647_9_gram30_run32 : Option (Grid 11) := box36647_9_gram30_run32Rows.map Grid.ofRows
private theorem box36647_9_gram30_run32_eq : (box36647_9_gram30_run24.bind (run row36647Orientation.signs 8 0x217021303184327472547154708380737492809243824372907298428742321043a882a68165865472547083)) = box36647_9_gram30_run32 := by decide +kernel

private def box36647_9_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run32.bind (run row36647Orientation.signs 8 0x21702130318432747254715470838073749280924382437290729842))).map Grid.toRows)
private def box36647_9_gram30_run40 : Option (Grid 11) := box36647_9_gram30_run40Rows.map Grid.ofRows
private theorem box36647_9_gram30_run40_eq : (box36647_9_gram30_run32.bind (run row36647Orientation.signs 8 0x21702130318432747254715470838073749280924382437290729842)) = box36647_9_gram30_run40 := by decide +kernel

private def box36647_9_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram30_run40.bind (run row36647Orientation.signs 6 0x217021303184327472547154))).map Grid.toRows)
private def box36647_9_gram30_run48 : Option (Grid 11) := box36647_9_gram30_run48Rows.map Grid.ofRows
private theorem box36647_9_gram30_run48_eq : (box36647_9_gram30_run40.bind (run row36647Orientation.signs 6 0x217021303184327472547154)) = box36647_9_gram30_run48 := by decide +kernel

private theorem box36647_9_gram30_run : box36647_9_gram28_right.bind (run row36647Orientation.signs 54 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a9648654405150213120321085a6a465a26542652165865461546152) = box36647_9_gram30_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a9648654405150213120321085a6a465a26542652165865461546152 box36647_9_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a96486544051502131203210 box36647_9_gram30_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a6 box36647_9_gram30_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6 box36647_9_gram30_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x217021303184327472547154708380737492809243824372907298428742321043a882a68165865472547083 box36647_9_gram30_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x21702130318432747254715470838073749280924382437290729842 box36647_9_gram30_run40_eq (box36647_9_gram30_run48_eq))))))

def box36647_9_gram30 : Tree 11 := .close 54 0x217021303184327472547154708380737492809243824372907298428742321043a882a6816586547254708382737492874280413120321085a682a6816586547254749290413120321085a692a6a984a9648654405150213120321085a6a465a26542652165865461546152
private theorem box36647_9_gram30_checked : box36647_9_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram30_run (by decide +kernel)

def box36647_9_gram28 : Tree 11 := .split 11 0x85a68654312085a686a491542154a465426595644251 5 6 (60200535394214) box36647_9_gram29 box36647_9_gram30
private theorem box36647_9_gram28_checked : box36647_9_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram28_run box36647_9_gram28_left_eq box36647_9_gram28_right_eq box36647_9_gram29_checked box36647_9_gram30_checked

private def box36647_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram27_right.bind (run row36647Orientation.signs 8 0x32103120321031202165956461544251))).map Grid.toRows)
private def box36647_9_gram31_run0 : Option (Grid 11) := box36647_9_gram31_run0Rows.map Grid.ofRows
private theorem box36647_9_gram31_run0_eq : (box36647_9_gram27_right.bind (run row36647Orientation.signs 8 0x32103120321031202165956461544251)) = box36647_9_gram31_run0 := by decide +kernel

private theorem box36647_9_gram31_run : box36647_9_gram27_right.bind (run row36647Orientation.signs 8 0x32103120321031202165956461544251) = box36647_9_gram31_run0 :=
  box36647_9_gram31_run0_eq

private def box36647_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram31_run0 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram31_left : Option (Grid 11) := box36647_9_gram31_leftRows.map Grid.ofRows
private theorem box36647_9_gram31_left_eq : splitChild? row36647Orientation.signs box36647_9_gram31_run0 0 0 5 6 (60200535394214) false = box36647_9_gram31_left := by decide +kernel

private def box36647_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram31_run0 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram31_right : Option (Grid 11) := box36647_9_gram31_rightRows.map Grid.ofRows
private theorem box36647_9_gram31_right_eq : splitChild? row36647Orientation.signs box36647_9_gram31_run0 0 0 5 6 (60200535394214) true = box36647_9_gram31_right := by decide +kernel

private def box36647_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram31_left.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a49254405150217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_9_gram32_run0 : Option (Grid 11) := box36647_9_gram32_run0Rows.map Grid.ofRows
private theorem box36647_9_gram32_run0_eq : (box36647_9_gram31_left.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a49254405150217495a465a26542652165956461546152)) = box36647_9_gram32_run0 := by decide +kernel

private def box36647_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_run0.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a4925440515021))).map Grid.toRows)
private def box36647_9_gram32_run8 : Option (Grid 11) := box36647_9_gram32_run8Rows.map Grid.ofRows
private theorem box36647_9_gram32_run8_eq : (box36647_9_gram32_run0.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a4925440515021)) = box36647_9_gram32_run8 := by decide +kernel

private def box36647_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_run8.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a686547254827374928742725482737492874272547492))).map Grid.toRows)
private def box36647_9_gram32_run16 : Option (Grid 11) := box36647_9_gram32_run16Rows.map Grid.ofRows
private theorem box36647_9_gram32_run16_eq : (box36647_9_gram32_run8.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a686547254827374928742725482737492874272547492)) = box36647_9_gram32_run16 := by decide +kernel

private def box36647_9_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_run16.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273))).map Grid.toRows)
private def box36647_9_gram32_run24 : Option (Grid 11) := box36647_9_gram32_run24Rows.map Grid.ofRows
private theorem box36647_9_gram32_run24_eq : (box36647_9_gram32_run16.bind (run row36647Orientation.signs 8 0x85a682a68654725482737492874285a682a6865472548273)) = box36647_9_gram32_run24 := by decide +kernel

private def box36647_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_run24.bind (run row36647Orientation.signs 4 0x85a682a686547254))).map Grid.toRows)
private def box36647_9_gram32_run32 : Option (Grid 11) := box36647_9_gram32_run32Rows.map Grid.ofRows
private theorem box36647_9_gram32_run32_eq : (box36647_9_gram32_run24.bind (run row36647Orientation.signs 4 0x85a682a686547254)) = box36647_9_gram32_run32 := by decide +kernel

private theorem box36647_9_gram32_run : box36647_9_gram31_left.bind (run row36647Orientation.signs 36 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a49254405150217495a465a26542652165956461546152) = box36647_9_gram32_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a49254405150217495a465a26542652165956461546152 box36647_9_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a4925440515021 box36647_9_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x85a682a68654725482737492874285a682a686547254827374928742725482737492874272547492 box36647_9_gram32_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x85a682a68654725482737492874285a682a6865472548273 box36647_9_gram32_run24_eq (box36647_9_gram32_run32_eq))))

private def box36647_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram32_run32 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram32_left : Option (Grid 11) := box36647_9_gram32_leftRows.map Grid.ofRows
private theorem box36647_9_gram32_left_eq : splitChild? row36647Orientation.signs box36647_9_gram32_run32 0 0 4 6 (-185942216481570) false = box36647_9_gram32_left := by decide +kernel

private def box36647_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram32_run32 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram32_right : Option (Grid 11) := box36647_9_gram32_rightRows.map Grid.ofRows
private theorem box36647_9_gram32_right_eq : splitChild? row36647Orientation.signs box36647_9_gram32_run32 0 0 4 6 (-185942216481570) true = box36647_9_gram32_right := by decide +kernel

private def box36647_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_left.bind (run row36647Orientation.signs 8 0x8732321082a631848654815443728742854285a682a681a686a486946154))).map Grid.toRows)
private def box36647_9_gram33_run0 : Option (Grid 11) := box36647_9_gram33_run0Rows.map Grid.ofRows
private theorem box36647_9_gram33_run0_eq : (box36647_9_gram32_left.bind (run row36647Orientation.signs 8 0x8732321082a631848654815443728742854285a682a681a686a486946154)) = box36647_9_gram33_run0 := by decide +kernel

private def box36647_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram33_run0.bind (run row36647Orientation.signs 7 0x8732321082a63184865481544372))).map Grid.toRows)
private def box36647_9_gram33_run8 : Option (Grid 11) := box36647_9_gram33_run8Rows.map Grid.ofRows
private theorem box36647_9_gram33_run8_eq : (box36647_9_gram33_run0.bind (run row36647Orientation.signs 7 0x8732321082a63184865481544372)) = box36647_9_gram33_run8 := by decide +kernel

private theorem box36647_9_gram33_run : box36647_9_gram32_left.bind (run row36647Orientation.signs 15 0x8732321082a631848654815443728742854285a682a681a686a486946154) = box36647_9_gram33_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x8732321082a631848654815443728742854285a682a681a686a486946154 box36647_9_gram33_run0_eq (box36647_9_gram33_run8_eq)

def box36647_9_gram33 : Tree 11 := .close 15 0x8732321082a631848654815443728742854285a682a681a686a486946154
private theorem box36647_9_gram33_checked : box36647_9_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram33_run (by decide +kernel)

private def box36647_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram32_right.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a46542652165956485647654725471546154827374928742))).map Grid.toRows)
private def box36647_9_gram34_run0 : Option (Grid 11) := box36647_9_gram34_run0Rows.map Grid.ofRows
private theorem box36647_9_gram34_run0_eq : (box36647_9_gram32_right.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a46542652165956485647654725471546154827374928742)) = box36647_9_gram34_run0 := by decide +kernel

private def box36647_9_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run0.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a465426521659564))).map Grid.toRows)
private def box36647_9_gram34_run8 : Option (Grid 11) := box36647_9_gram34_run8Rows.map Grid.ofRows
private theorem box36647_9_gram34_run8_eq : (box36647_9_gram34_run0.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a465426521659564)) = box36647_9_gram34_run8 := by decide +kernel

private def box36647_9_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run8.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a6))).map Grid.toRows)
private def box36647_9_gram34_run16 : Option (Grid 11) := box36647_9_gram34_run16Rows.map Grid.ofRows
private theorem box36647_9_gram34_run16_eq : (box36647_9_gram34_run8.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a6)) = box36647_9_gram34_run16 := by decide +kernel

private def box36647_9_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run16.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154))).map Grid.toRows)
private def box36647_9_gram34_run24 : Option (Grid 11) := box36647_9_gram34_run24Rows.map Grid.ofRows
private theorem box36647_9_gram34_run24_eq : (box36647_9_gram34_run16.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154)) = box36647_9_gram34_run24 := by decide +kernel

private def box36647_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run24.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496))).map Grid.toRows)
private def box36647_9_gram34_run32 : Option (Grid 11) := box36647_9_gram34_run32Rows.map Grid.ofRows
private theorem box36647_9_gram34_run32_eq : (box36647_9_gram34_run24.bind (run row36647Orientation.signs 8 0x7054708340838073879274928092438290724072984290417021712082a943a87496)) = box36647_9_gram34_run32 := by decide +kernel

private def box36647_9_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run32.bind (run row36647Orientation.signs 8 0x705470834083807387927492809243829072))).map Grid.toRows)
private def box36647_9_gram34_run40 : Option (Grid 11) := box36647_9_gram34_run40Rows.map Grid.ofRows
private theorem box36647_9_gram34_run40_eq : (box36647_9_gram34_run32.bind (run row36647Orientation.signs 8 0x705470834083807387927492809243829072)) = box36647_9_gram34_run40 := by decide +kernel

private def box36647_9_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram34_run40.bind (run row36647Orientation.signs 1 0x7054))).map Grid.toRows)
private def box36647_9_gram34_run48 : Option (Grid 11) := box36647_9_gram34_run48Rows.map Grid.ofRows
private theorem box36647_9_gram34_run48_eq : (box36647_9_gram34_run40.bind (run row36647Orientation.signs 1 0x7054)) = box36647_9_gram34_run48 := by decide +kernel

private theorem box36647_9_gram34_run : box36647_9_gram32_right.bind (run row36647Orientation.signs 49 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a46542652165956485647654725471546154827374928742) = box36647_9_gram34_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a46542652165956485647654725471546154827374928742 box36647_9_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a465426521659564 box36647_9_gram34_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a6 box36647_9_gram34_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154 box36647_9_gram34_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x7054708340838073879274928092438290724072984290417021712082a943a87496 box36647_9_gram34_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x705470834083807387927492809243829072 box36647_9_gram34_run40_eq (box36647_9_gram34_run48_eq))))))

def box36647_9_gram34 : Tree 11 := .close 49 0x7054708340838073879274928092438290724072984290417021712082a943a87496a9649864865476549254725491547154708382738742405180417021502185a682a681a6749686a5a46542652165956485647654725471546154827374928742
private theorem box36647_9_gram34_checked : box36647_9_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram34_run (by decide +kernel)

def box36647_9_gram32 : Tree 11 := .split 36 0x85a682a68654725482737492874285a682a6865472548273749287427254827374928742725474927254749285a682a686a49254405150217495a465a26542652165956461546152 4 6 (-185942216481570) box36647_9_gram33 box36647_9_gram34
private theorem box36647_9_gram32_checked : box36647_9_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram32_run box36647_9_gram32_left_eq box36647_9_gram32_right_eq box36647_9_gram33_checked box36647_9_gram34_checked

private def box36647_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram31_right.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254749285a6749586a49254a465a2654265))).map Grid.toRows)
private def box36647_9_gram35_run0 : Option (Grid 11) := box36647_9_gram35_run0Rows.map Grid.ofRows
private theorem box36647_9_gram35_run0_eq : (box36647_9_gram31_right.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254749285a6749586a49254a465a2654265)) = box36647_9_gram35_run0 := by decide +kernel

private def box36647_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run0.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254))).map Grid.toRows)
private def box36647_9_gram35_run8 : Option (Grid 11) := box36647_9_gram35_run8Rows.map Grid.ofRows
private theorem box36647_9_gram35_run8_eq : (box36647_9_gram35_run0.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254)) = box36647_9_gram35_run8 := by decide +kernel

private def box36647_9_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run8.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a6865472548273))).map Grid.toRows)
private def box36647_9_gram35_run16 : Option (Grid 11) := box36647_9_gram35_run16Rows.map Grid.ofRows
private theorem box36647_9_gram35_run16_eq : (box36647_9_gram35_run8.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a6865472548273)) = box36647_9_gram35_run16 := by decide +kernel

private def box36647_9_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run16.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654))).map Grid.toRows)
private def box36647_9_gram35_run24 : Option (Grid 11) := box36647_9_gram35_run24Rows.map Grid.ofRows
private theorem box36647_9_gram35_run24_eq : (box36647_9_gram35_run16.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654)) = box36647_9_gram35_run24 := by decide +kernel

private def box36647_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run24.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a6))).map Grid.toRows)
private def box36647_9_gram35_run32 : Option (Grid 11) := box36647_9_gram35_run32Rows.map Grid.ofRows
private theorem box36647_9_gram35_run32_eq : (box36647_9_gram35_run24.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a6)) = box36647_9_gram35_run32 := by decide +kernel

private def box36647_9_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run32.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6))).map Grid.toRows)
private def box36647_9_gram35_run40 : Option (Grid 11) := box36647_9_gram35_run40Rows.map Grid.ofRows
private theorem box36647_9_gram35_run40_eq : (box36647_9_gram35_run32.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254749293824382437298423120328782a6)) = box36647_9_gram35_run40 := by decide +kernel

private def box36647_9_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram35_run40.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254))).map Grid.toRows)
private def box36647_9_gram35_run48 : Option (Grid 11) := box36647_9_gram35_run48Rows.map Grid.ofRows
private theorem box36647_9_gram35_run48_eq : (box36647_9_gram35_run40.bind (run row36647Orientation.signs 8 0x43515341312032105397957432747254)) = box36647_9_gram35_run48 := by decide +kernel

private theorem box36647_9_gram35_run : box36647_9_gram31_right.bind (run row36647Orientation.signs 56 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254749285a6749586a49254a465a2654265) = box36647_9_gram35_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254749285a6749586a49254a465a2654265 box36647_9_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254 box36647_9_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a6865472548273 box36647_9_gram35_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654 box36647_9_gram35_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a6 box36647_9_gram35_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x43515341312032105397957432747254749293824382437298423120328782a6 box36647_9_gram35_run40_eq (box36647_9_gram35_run48_eq))))))

def box36647_9_gram35 : Tree 11 := .close 56 0x43515341312032105397957432747254749293824382437298423120328782a6928686a5827398428742854243a885a682a68654725482737492874285a68654725482737492874285a68654725482737492874285a682a68654725474927254749285a6749586a49254a465a2654265
private theorem box36647_9_gram35_checked : box36647_9_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram35_run (by decide +kernel)

def box36647_9_gram31 : Tree 11 := .split 8 0x32103120321031202165956461544251 5 6 (60200535394214) box36647_9_gram32 box36647_9_gram35
private theorem box36647_9_gram31_checked : box36647_9_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram31_run box36647_9_gram31_left_eq box36647_9_gram31_right_eq box36647_9_gram32_checked box36647_9_gram35_checked

def box36647_9_gram27 : Tree 11 := .split 3 0xa45242658694 4 5 (35052199176743) box36647_9_gram28 box36647_9_gram31
private theorem box36647_9_gram27_checked : box36647_9_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram27_run box36647_9_gram27_left_eq box36647_9_gram27_right_eq box36647_9_gram28_checked box36647_9_gram31_checked

private theorem box36647_9_gram36_run : box36647_9_gram26_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram26_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram26_right

private def box36647_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram26_right 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram36_left : Option (Grid 11) := box36647_9_gram36_leftRows.map Grid.ofRows
private theorem box36647_9_gram36_left_eq : splitChild? row36647Orientation.signs box36647_9_gram26_right 0 0 4 5 (35052199176743) false = box36647_9_gram36_left := by decide +kernel

private def box36647_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram26_right 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram36_right : Option (Grid 11) := box36647_9_gram36_rightRows.map Grid.ofRows
private theorem box36647_9_gram36_right_eq : splitChild? row36647Orientation.signs box36647_9_gram26_right 0 0 4 5 (35052199176743) true = box36647_9_gram36_right := by decide +kernel

private def box36647_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram36_left.bind (run row36647Orientation.signs 8 0x7254749282a99864725474924051502186a4a9649254215482a5a465426595648564a4524251))).map Grid.toRows)
private def box36647_9_gram37_run0 : Option (Grid 11) := box36647_9_gram37_run0Rows.map Grid.ofRows
private theorem box36647_9_gram37_run0_eq : (box36647_9_gram36_left.bind (run row36647Orientation.signs 8 0x7254749282a99864725474924051502186a4a9649254215482a5a465426595648564a4524251)) = box36647_9_gram37_run0 := by decide +kernel

private def box36647_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram37_run0.bind (run row36647Orientation.signs 8 0x7254749282a99864725474924051502186a4a9649254))).map Grid.toRows)
private def box36647_9_gram37_run8 : Option (Grid 11) := box36647_9_gram37_run8Rows.map Grid.ofRows
private theorem box36647_9_gram37_run8_eq : (box36647_9_gram37_run0.bind (run row36647Orientation.signs 8 0x7254749282a99864725474924051502186a4a9649254)) = box36647_9_gram37_run8 := by decide +kernel

private def box36647_9_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram37_run8.bind (run row36647Orientation.signs 3 0x7254749282a9))).map Grid.toRows)
private def box36647_9_gram37_run16 : Option (Grid 11) := box36647_9_gram37_run16Rows.map Grid.ofRows
private theorem box36647_9_gram37_run16_eq : (box36647_9_gram37_run8.bind (run row36647Orientation.signs 3 0x7254749282a9)) = box36647_9_gram37_run16 := by decide +kernel

private theorem box36647_9_gram37_run : box36647_9_gram36_left.bind (run row36647Orientation.signs 19 0x7254749282a99864725474924051502186a4a9649254215482a5a465426595648564a4524251) = box36647_9_gram37_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7254749282a99864725474924051502186a4a9649254215482a5a465426595648564a4524251 box36647_9_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x7254749282a99864725474924051502186a4a9649254 box36647_9_gram37_run8_eq (box36647_9_gram37_run16_eq))

private def box36647_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram37_run16 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram37_left : Option (Grid 11) := box36647_9_gram37_leftRows.map Grid.ofRows
private theorem box36647_9_gram37_left_eq : splitChild? row36647Orientation.signs box36647_9_gram37_run16 0 0 4 6 (-160793880264100) false = box36647_9_gram37_left := by decide +kernel

private def box36647_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram37_run16 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram37_right : Option (Grid 11) := box36647_9_gram37_rightRows.map Grid.ofRows
private theorem box36647_9_gram37_right_eq : splitChild? row36647Orientation.signs box36647_9_gram37_run16 0 0 4 6 (-160793880264100) true = box36647_9_gram37_right := by decide +kernel

private def box36647_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram37_left.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9a9649864926492549154827387429564))).map Grid.toRows)
private def box36647_9_gram38_run0 : Option (Grid 11) := box36647_9_gram38_run0Rows.map Grid.ofRows
private theorem box36647_9_gram38_run0_eq : (box36647_9_gram37_left.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9a9649864926492549154827387429564)) = box36647_9_gram38_run0 := by decide +kernel

private def box36647_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram38_run0.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9))).map Grid.toRows)
private def box36647_9_gram38_run8 : Option (Grid 11) := box36647_9_gram38_run8Rows.map Grid.ofRows
private theorem box36647_9_gram38_run8_eq : (box36647_9_gram38_run0.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9)) = box36647_9_gram38_run8 := by decide +kernel

private def box36647_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram38_run8.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_9_gram38_run16 : Option (Grid 11) := box36647_9_gram38_run16Rows.map Grid.ofRows
private theorem box36647_9_gram38_run16_eq : (box36647_9_gram38_run8.bind (run row36647Orientation.signs 1 0x7210)) = box36647_9_gram38_run16 := by decide +kernel

private theorem box36647_9_gram38_run : box36647_9_gram37_left.bind (run row36647Orientation.signs 17 0x7210715470837492809298428742904182a9a9649864926492549154827387429564) = box36647_9_gram38_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x7210715470837492809298428742904182a9a9649864926492549154827387429564 box36647_9_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x7210715470837492809298428742904182a9 box36647_9_gram38_run8_eq (box36647_9_gram38_run16_eq))

def box36647_9_gram38 : Tree 11 := .close 17 0x7210715470837492809298428742904182a9a9649864926492549154827387429564
private theorem box36647_9_gram38_checked : box36647_9_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram38_run (by decide +kernel)

private def box36647_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram37_right.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092984290417021502182a92165a964986492649164725471546154827374928742))).map Grid.toRows)
private def box36647_9_gram39_run0 : Option (Grid 11) := box36647_9_gram39_run0Rows.map Grid.ofRows
private theorem box36647_9_gram39_run0_eq : (box36647_9_gram37_right.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092984290417021502182a92165a964986492649164725471546154827374928742)) = box36647_9_gram39_run0 := by decide +kernel

private def box36647_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram39_run0.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092984290417021502182a92165a9649864))).map Grid.toRows)
private def box36647_9_gram39_run8 : Option (Grid 11) := box36647_9_gram39_run8Rows.map Grid.ofRows
private theorem box36647_9_gram39_run8_eq : (box36647_9_gram39_run0.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092984290417021502182a92165a9649864)) = box36647_9_gram39_run8 := by decide +kernel

private def box36647_9_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram39_run8.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092))).map Grid.toRows)
private def box36647_9_gram39_run16 : Option (Grid 11) := box36647_9_gram39_run16Rows.map Grid.ofRows
private theorem box36647_9_gram39_run16_eq : (box36647_9_gram39_run8.bind (run row36647Orientation.signs 8 0x107550747154705470838073879274928092)) = box36647_9_gram39_run16 := by decide +kernel

private def box36647_9_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram39_run16.bind (run row36647Orientation.signs 1 0x1075))).map Grid.toRows)
private def box36647_9_gram39_run24 : Option (Grid 11) := box36647_9_gram39_run24Rows.map Grid.ofRows
private theorem box36647_9_gram39_run24_eq : (box36647_9_gram39_run16.bind (run row36647Orientation.signs 1 0x1075)) = box36647_9_gram39_run24 := by decide +kernel

private theorem box36647_9_gram39_run : box36647_9_gram37_right.bind (run row36647Orientation.signs 25 0x107550747154705470838073879274928092984290417021502182a92165a964986492649164725471546154827374928742) = box36647_9_gram39_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x107550747154705470838073879274928092984290417021502182a92165a964986492649164725471546154827374928742 box36647_9_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x107550747154705470838073879274928092984290417021502182a92165a9649864 box36647_9_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x107550747154705470838073879274928092 box36647_9_gram39_run16_eq (box36647_9_gram39_run24_eq)))

def box36647_9_gram39 : Tree 11 := .close 25 0x107550747154705470838073879274928092984290417021502182a92165a964986492649164725471546154827374928742
private theorem box36647_9_gram39_checked : box36647_9_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram39_run (by decide +kernel)

def box36647_9_gram37 : Tree 11 := .split 19 0x7254749282a99864725474924051502186a4a9649254215482a5a465426595648564a4524251 4 6 (-160793880264100) box36647_9_gram38 box36647_9_gram39
private theorem box36647_9_gram37_checked : box36647_9_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram37_run box36647_9_gram37_left_eq box36647_9_gram37_right_eq box36647_9_gram38_checked box36647_9_gram39_checked

private def box36647_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram36_right.bind (run row36647Orientation.signs 8 0x7492702143a8725471547492725474924051502182a686a492542154a452426595644251))).map Grid.toRows)
private def box36647_9_gram40_run0 : Option (Grid 11) := box36647_9_gram40_run0Rows.map Grid.ofRows
private theorem box36647_9_gram40_run0_eq : (box36647_9_gram36_right.bind (run row36647Orientation.signs 8 0x7492702143a8725471547492725474924051502182a686a492542154a452426595644251)) = box36647_9_gram40_run0 := by decide +kernel

private def box36647_9_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram40_run0.bind (run row36647Orientation.signs 8 0x7492702143a87254715474927254749240515021))).map Grid.toRows)
private def box36647_9_gram40_run8 : Option (Grid 11) := box36647_9_gram40_run8Rows.map Grid.ofRows
private theorem box36647_9_gram40_run8_eq : (box36647_9_gram40_run0.bind (run row36647Orientation.signs 8 0x7492702143a87254715474927254749240515021)) = box36647_9_gram40_run8 := by decide +kernel

private def box36647_9_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram40_run8.bind (run row36647Orientation.signs 2 0x74927021))).map Grid.toRows)
private def box36647_9_gram40_run16 : Option (Grid 11) := box36647_9_gram40_run16Rows.map Grid.ofRows
private theorem box36647_9_gram40_run16_eq : (box36647_9_gram40_run8.bind (run row36647Orientation.signs 2 0x74927021)) = box36647_9_gram40_run16 := by decide +kernel

private theorem box36647_9_gram40_run : box36647_9_gram36_right.bind (run row36647Orientation.signs 18 0x7492702143a8725471547492725474924051502182a686a492542154a452426595644251) = box36647_9_gram40_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x7492702143a8725471547492725474924051502182a686a492542154a452426595644251 box36647_9_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7492702143a87254715474927254749240515021 box36647_9_gram40_run8_eq (box36647_9_gram40_run16_eq))

private def box36647_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram40_run16 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram40_left : Option (Grid 11) := box36647_9_gram40_leftRows.map Grid.ofRows
private theorem box36647_9_gram40_left_eq : splitChild? row36647Orientation.signs box36647_9_gram40_run16 0 0 4 6 (-160793880264100) false = box36647_9_gram40_left := by decide +kernel

private def box36647_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram40_run16 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram40_right : Option (Grid 11) := box36647_9_gram40_rightRows.map Grid.ofRows
private theorem box36647_9_gram40_right_eq : splitChild? row36647Orientation.signs box36647_9_gram40_run16 0 0 4 6 (-160793880264100) true = box36647_9_gram40_right := by decide +kernel

private def box36647_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram40_left.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809293729842904182a9a9649864926491646154827387423270))).map Grid.toRows)
private def box36647_9_gram41_run0 : Option (Grid 11) := box36647_9_gram41_run0Rows.map Grid.ofRows
private theorem box36647_9_gram41_run0_eq : (box36647_9_gram40_left.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809293729842904182a9a9649864926491646154827387423270)) = box36647_9_gram41_run0 := by decide +kernel

private def box36647_9_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram41_run0.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809293729842904182a9))).map Grid.toRows)
private def box36647_9_gram41_run8 : Option (Grid 11) := box36647_9_gram41_run8Rows.map Grid.ofRows
private theorem box36647_9_gram41_run8_eq : (box36647_9_gram41_run0.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809293729842904182a9)) = box36647_9_gram41_run8 := by decide +kernel

private def box36647_9_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram41_run8.bind (run row36647Orientation.signs 4 0x7054708340838073))).map Grid.toRows)
private def box36647_9_gram41_run16 : Option (Grid 11) := box36647_9_gram41_run16Rows.map Grid.ofRows
private theorem box36647_9_gram41_run16_eq : (box36647_9_gram41_run8.bind (run row36647Orientation.signs 4 0x7054708340838073)) = box36647_9_gram41_run16 := by decide +kernel

private theorem box36647_9_gram41_run : box36647_9_gram40_left.bind (run row36647Orientation.signs 20 0x7054708340838073879274924392809293729842904182a9a9649864926491646154827387423270) = box36647_9_gram41_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x7054708340838073879274924392809293729842904182a9a9649864926491646154827387423270 box36647_9_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x7054708340838073879274924392809293729842904182a9 box36647_9_gram41_run8_eq (box36647_9_gram41_run16_eq))

def box36647_9_gram41 : Tree 11 := .close 20 0x7054708340838073879274924392809293729842904182a9a9649864926491646154827387423270
private theorem box36647_9_gram41_checked : box36647_9_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram41_run (by decide +kernel)

private def box36647_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram40_right.bind (run row36647Orientation.signs 8 0x87428732321082a931a7a765a165a384a96498649264615482734372a462874276426542a75132703120))).map Grid.toRows)
private def box36647_9_gram42_run0 : Option (Grid 11) := box36647_9_gram42_run0Rows.map Grid.ofRows
private theorem box36647_9_gram42_run0_eq : (box36647_9_gram40_right.bind (run row36647Orientation.signs 8 0x87428732321082a931a7a765a165a384a96498649264615482734372a462874276426542a75132703120)) = box36647_9_gram42_run0 := by decide +kernel

private def box36647_9_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram42_run0.bind (run row36647Orientation.signs 8 0x87428732321082a931a7a765a165a384a9649864926461548273))).map Grid.toRows)
private def box36647_9_gram42_run8 : Option (Grid 11) := box36647_9_gram42_run8Rows.map Grid.ofRows
private theorem box36647_9_gram42_run8_eq : (box36647_9_gram42_run0.bind (run row36647Orientation.signs 8 0x87428732321082a931a7a765a165a384a9649864926461548273)) = box36647_9_gram42_run8 := by decide +kernel

private def box36647_9_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram42_run8.bind (run row36647Orientation.signs 5 0x87428732321082a931a7))).map Grid.toRows)
private def box36647_9_gram42_run16 : Option (Grid 11) := box36647_9_gram42_run16Rows.map Grid.ofRows
private theorem box36647_9_gram42_run16_eq : (box36647_9_gram42_run8.bind (run row36647Orientation.signs 5 0x87428732321082a931a7)) = box36647_9_gram42_run16 := by decide +kernel

private theorem box36647_9_gram42_run : box36647_9_gram40_right.bind (run row36647Orientation.signs 21 0x87428732321082a931a7a765a165a384a96498649264615482734372a462874276426542a75132703120) = box36647_9_gram42_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x87428732321082a931a7a765a165a384a96498649264615482734372a462874276426542a75132703120 box36647_9_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x87428732321082a931a7a765a165a384a9649864926461548273 box36647_9_gram42_run8_eq (box36647_9_gram42_run16_eq))

def box36647_9_gram42 : Tree 11 := .close 21 0x87428732321082a931a7a765a165a384a96498649264615482734372a462874276426542a75132703120
private theorem box36647_9_gram42_checked : box36647_9_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram42_run (by decide +kernel)

def box36647_9_gram40 : Tree 11 := .split 18 0x7492702143a8725471547492725474924051502182a686a492542154a452426595644251 4 6 (-160793880264100) box36647_9_gram41 box36647_9_gram42
private theorem box36647_9_gram40_checked : box36647_9_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram40_run box36647_9_gram40_left_eq box36647_9_gram40_right_eq box36647_9_gram41_checked box36647_9_gram42_checked

def box36647_9_gram36 : Tree 11 := .split 0 0x0 4 5 (35052199176743) box36647_9_gram37 box36647_9_gram40
private theorem box36647_9_gram36_checked : box36647_9_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram36_run box36647_9_gram36_left_eq box36647_9_gram36_right_eq box36647_9_gram37_checked box36647_9_gram40_checked

def box36647_9_gram26 : Tree 11 := .split 3 0x425121656154 4 6 (-173368048372835) box36647_9_gram27 box36647_9_gram36
private theorem box36647_9_gram26_checked : box36647_9_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram26_run box36647_9_gram26_left_eq box36647_9_gram26_right_eq box36647_9_gram27_checked box36647_9_gram36_checked

def box36647_9_gram18 : Tree 11 := .split 8 0x2165615221a661949154a26595646152 4 5 (22478031068008) box36647_9_gram19 box36647_9_gram26
theorem box36647_9_gram18_checked : box36647_9_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram18_run box36647_9_gram18_left_eq box36647_9_gram18_right_eq box36647_9_gram19_checked box36647_9_gram26_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
