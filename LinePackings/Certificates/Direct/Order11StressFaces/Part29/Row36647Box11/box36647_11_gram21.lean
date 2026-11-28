module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram20_left.bind (run row36647Orientation.signs 6 0xa452426542a69154a4519541))).map Grid.toRows)
private def box36647_11_gram21_run0 : Option (Grid 11) := box36647_11_gram21_run0Rows.map Grid.ofRows
private theorem box36647_11_gram21_run0_eq : (box36647_11_gram20_left.bind (run row36647Orientation.signs 6 0xa452426542a69154a4519541)) = box36647_11_gram21_run0 := by decide +kernel

private theorem box36647_11_gram21_run : box36647_11_gram20_left.bind (run row36647Orientation.signs 6 0xa452426542a69154a4519541) = box36647_11_gram21_run0 :=
  box36647_11_gram21_run0_eq

private def box36647_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram21_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram21_left : Option (Grid 11) := box36647_11_gram21_leftRows.map Grid.ofRows
private theorem box36647_11_gram21_left_eq : splitChild? row36647Orientation.signs box36647_11_gram21_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram21_left := by decide +kernel

private def box36647_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram21_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram21_right : Option (Grid 11) := box36647_11_gram21_rightRows.map Grid.ofRows
private theorem box36647_11_gram21_right_eq : splitChild? row36647Orientation.signs box36647_11_gram21_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram21_right := by decide +kernel

private def box36647_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram21_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a4a4652165869461946154))).map Grid.toRows)
private def box36647_11_gram22_run0 : Option (Grid 11) := box36647_11_gram22_run0Rows.map Grid.ofRows
private theorem box36647_11_gram22_run0_eq : (box36647_11_gram21_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a4a4652165869461946154)) = box36647_11_gram22_run0 := by decide +kernel

private def box36647_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram22_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_11_gram22_run8 : Option (Grid 11) := box36647_11_gram22_run8Rows.map Grid.ofRows
private theorem box36647_11_gram22_run8_eq : (box36647_11_gram22_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_11_gram22_run8 := by decide +kernel

private theorem box36647_11_gram22_run : box36647_11_gram21_left.bind (run row36647Orientation.signs 9 0x85a6865485a686a4a4652165869461946154) = box36647_11_gram22_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a6865485a686a4a4652165869461946154 box36647_11_gram22_run0_eq (box36647_11_gram22_run8_eq)

private def box36647_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram22_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram22_left : Option (Grid 11) := box36647_11_gram22_leftRows.map Grid.ofRows
private theorem box36647_11_gram22_left_eq : splitChild? row36647Orientation.signs box36647_11_gram22_run8 0 0 4 5 (12231384150709) false = box36647_11_gram22_left := by decide +kernel

private def box36647_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram22_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram22_right : Option (Grid 11) := box36647_11_gram22_rightRows.map Grid.ofRows
private theorem box36647_11_gram22_right_eq : splitChild? row36647Orientation.signs box36647_11_gram22_run8 0 0 4 5 (12231384150709) true = box36647_11_gram22_right := by decide +kernel

private def box36647_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram22_left.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a682a67495a46542659564856486549541))).map Grid.toRows)
private def box36647_11_gram23_run0 : Option (Grid 11) := box36647_11_gram23_run0Rows.map Grid.ofRows
private theorem box36647_11_gram23_run0_eq : (box36647_11_gram22_left.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a682a67495a46542659564856486549541)) = box36647_11_gram23_run0 := by decide +kernel

private def box36647_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run0.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a6))).map Grid.toRows)
private def box36647_11_gram23_run8 : Option (Grid 11) := box36647_11_gram23_run8Rows.map Grid.ofRows
private theorem box36647_11_gram23_run8_eq : (box36647_11_gram23_run0.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a6)) = box36647_11_gram23_run8 := by decide +kernel

private def box36647_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run8.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964))).map Grid.toRows)
private def box36647_11_gram23_run16 : Option (Grid 11) := box36647_11_gram23_run16Rows.map Grid.ofRows
private theorem box36647_11_gram23_run16_eq : (box36647_11_gram23_run8.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964)) = box36647_11_gram23_run16 := by decide +kernel

private def box36647_11_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run16.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273))).map Grid.toRows)
private def box36647_11_gram23_run24 : Option (Grid 11) := box36647_11_gram23_run24Rows.map Grid.ofRows
private theorem box36647_11_gram23_run24_eq : (box36647_11_gram23_run16.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273)) = box36647_11_gram23_run24 := by decide +kernel

private def box36647_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run24.bind (run row36647Orientation.signs 8 0x90729062605192705097928686547254708382738073749280728742725470838273749280928742))).map Grid.toRows)
private def box36647_11_gram23_run32 : Option (Grid 11) := box36647_11_gram23_run32Rows.map Grid.ofRows
private theorem box36647_11_gram23_run32_eq : (box36647_11_gram23_run24.bind (run row36647Orientation.signs 8 0x90729062605192705097928686547254708382738073749280728742725470838273749280928742)) = box36647_11_gram23_run32 := by decide +kernel

private def box36647_11_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run32.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492))).map Grid.toRows)
private def box36647_11_gram23_run40 : Option (Grid 11) := box36647_11_gram23_run40Rows.map Grid.ofRows
private theorem box36647_11_gram23_run40_eq : (box36647_11_gram23_run32.bind (run row36647Orientation.signs 8 0x907290626051927050979286865472547083827380737492)) = box36647_11_gram23_run40 := by decide +kernel

private def box36647_11_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram23_run40.bind (run row36647Orientation.signs 4 0x9072906260519270))).map Grid.toRows)
private def box36647_11_gram23_run48 : Option (Grid 11) := box36647_11_gram23_run48Rows.map Grid.ofRows
private theorem box36647_11_gram23_run48_eq : (box36647_11_gram23_run40.bind (run row36647Orientation.signs 4 0x9072906260519270)) = box36647_11_gram23_run48 := by decide +kernel

private theorem box36647_11_gram23_run : box36647_11_gram22_left.bind (run row36647Orientation.signs 52 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a682a67495a46542659564856486549541) = box36647_11_gram23_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a682a67495a46542659564856486549541 box36647_11_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a6 box36647_11_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964 box36647_11_gram23_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273 box36647_11_gram23_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x90729062605192705097928686547254708382738073749280728742725470838273749280928742 box36647_11_gram23_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x907290626051927050979286865472547083827380737492 box36647_11_gram23_run40_eq (box36647_11_gram23_run48_eq))))))

def box36647_11_gram23 : Tree 11 := .close 52 0x907290626051927050979286865472547083827380737492807287427254708382737492809287429041327085a682a69864865472548273749240517041502185a692a6a984a964875486547254915471542154874285a682a67495a46542659564856486549541
private theorem box36647_11_gram23_checked : box36647_11_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram23_run (by decide +kernel)

private theorem box36647_11_gram24_run : box36647_11_gram22_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram22_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram22_right

private def box36647_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram22_right 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram24_left : Option (Grid 11) := box36647_11_gram24_leftRows.map Grid.ofRows
private theorem box36647_11_gram24_left_eq : splitChild? row36647Orientation.signs box36647_11_gram22_right 0 0 4 6 (-186899799350857) false = box36647_11_gram24_left := by decide +kernel

private def box36647_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram22_right 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram24_right : Option (Grid 11) := box36647_11_gram24_rightRows.map Grid.ofRows
private theorem box36647_11_gram24_right_eq : splitChild? row36647Orientation.signs box36647_11_gram22_right 0 0 4 6 (-186899799350857) true = box36647_11_gram24_right := by decide +kernel

private def box36647_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram24_left.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564))).map Grid.toRows)
private def box36647_11_gram25_run0 : Option (Grid 11) := box36647_11_gram25_run0Rows.map Grid.ofRows
private theorem box36647_11_gram25_run0_eq : (box36647_11_gram24_left.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564)) = box36647_11_gram25_run0 := by decide +kernel

private def box36647_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram25_run0.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a9849864856486547254915440515021))).map Grid.toRows)
private def box36647_11_gram25_run8 : Option (Grid 11) := box36647_11_gram25_run8Rows.map Grid.ofRows
private theorem box36647_11_gram25_run8_eq : (box36647_11_gram25_run0.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a9849864856486547254915440515021)) = box36647_11_gram25_run8 := by decide +kernel

private def box36647_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram25_run8.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265))).map Grid.toRows)
private def box36647_11_gram25_run16 : Option (Grid 11) := box36647_11_gram25_run16Rows.map Grid.ofRows
private theorem box36647_11_gram25_run16_eq : (box36647_11_gram25_run8.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265)) = box36647_11_gram25_run16 := by decide +kernel

private def box36647_11_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram25_run16.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a692869574986486547254715470838273879274928092))).map Grid.toRows)
private def box36647_11_gram25_run24 : Option (Grid 11) := box36647_11_gram25_run24Rows.map Grid.ofRows
private theorem box36647_11_gram25_run24_eq : (box36647_11_gram25_run16.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a692869574986486547254715470838273879274928092)) = box36647_11_gram25_run24 := by decide +kernel

private def box36647_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram25_run24.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a6928695749864))).map Grid.toRows)
private def box36647_11_gram25_run32 : Option (Grid 11) := box36647_11_gram25_run32Rows.map Grid.ofRows
private theorem box36647_11_gram25_run32_eq : (box36647_11_gram25_run24.bind (run row36647Orientation.signs 8 0x321032973197937293517120312032985397329782a6928695749864)) = box36647_11_gram25_run32 := by decide +kernel

private def box36647_11_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram25_run32.bind (run row36647Orientation.signs 6 0x321032973197937293517120))).map Grid.toRows)
private def box36647_11_gram25_run40 : Option (Grid 11) := box36647_11_gram25_run40Rows.map Grid.ofRows
private theorem box36647_11_gram25_run40_eq : (box36647_11_gram25_run32.bind (run row36647Orientation.signs 6 0x321032973197937293517120)) = box36647_11_gram25_run40 := by decide +kernel

private theorem box36647_11_gram25_run : box36647_11_gram24_left.bind (run row36647Orientation.signs 46 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564) = box36647_11_gram25_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564 box36647_11_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a9849864856486547254915440515021 box36647_11_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265 box36647_11_gram25_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x321032973197937293517120312032985397329782a692869574986486547254715470838273879274928092 box36647_11_gram25_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x321032973197937293517120312032985397329782a6928695749864 box36647_11_gram25_run32_eq (box36647_11_gram25_run40_eq)))))

def box36647_11_gram25 : Tree 11 := .close 46 0x321032973197937293517120312032985397329782a69286957498648654725471547083827387927492809293829372904185a692a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564
private theorem box36647_11_gram25_checked : box36647_11_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram25_run (by decide +kernel)

private def box36647_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram24_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a682659864865492547254915440515021312085a67495426521656194956485648654))).map Grid.toRows)
private def box36647_11_gram26_run0 : Option (Grid 11) := box36647_11_gram26_run0Rows.map Grid.ofRows
private theorem box36647_11_gram26_run0_eq : (box36647_11_gram24_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a682659864865492547254915440515021312085a67495426521656194956485648654)) = box36647_11_gram26_run0 := by decide +kernel

private def box36647_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram26_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a6826598648654925472549154405150213120))).map Grid.toRows)
private def box36647_11_gram26_run8 : Option (Grid 11) := box36647_11_gram26_run8Rows.map Grid.ofRows
private theorem box36647_11_gram26_run8_eq : (box36647_11_gram26_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a6826598648654925472549154405150213120)) = box36647_11_gram26_run8 := by decide +kernel

private def box36647_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram26_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a68265))).map Grid.toRows)
private def box36647_11_gram26_run16 : Option (Grid 11) := box36647_11_gram26_run16Rows.map Grid.ofRows
private theorem box36647_11_gram26_run16_eq : (box36647_11_gram26_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a68265)) = box36647_11_gram26_run16 := by decide +kernel

private def box36647_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram26_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a686547254715470838273))).map Grid.toRows)
private def box36647_11_gram26_run24 : Option (Grid 11) := box36647_11_gram26_run24Rows.map Grid.ofRows
private theorem box36647_11_gram26_run24_eq : (box36647_11_gram26_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092867083827380929072874282a686547254715470838273)) = box36647_11_gram26_run24 := by decide +kernel

private def box36647_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram26_run24.bind (run row36647Orientation.signs 8 0x659495747492745171209286708382738092))).map Grid.toRows)
private def box36647_11_gram26_run32 : Option (Grid 11) := box36647_11_gram26_run32Rows.map Grid.ofRows
private theorem box36647_11_gram26_run32_eq : (box36647_11_gram26_run24.bind (run row36647Orientation.signs 8 0x659495747492745171209286708382738092)) = box36647_11_gram26_run32 := by decide +kernel

private def box36647_11_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram26_run32.bind (run row36647Orientation.signs 1 0x6594))).map Grid.toRows)
private def box36647_11_gram26_run40 : Option (Grid 11) := box36647_11_gram26_run40Rows.map Grid.ofRows
private theorem box36647_11_gram26_run40_eq : (box36647_11_gram26_run32.bind (run row36647Orientation.signs 1 0x6594)) = box36647_11_gram26_run40 := by decide +kernel

private theorem box36647_11_gram26_run : box36647_11_gram24_right.bind (run row36647Orientation.signs 41 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a682659864865492547254915440515021312085a67495426521656194956485648654) = box36647_11_gram26_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a682659864865492547254915440515021312085a67495426521656194956485648654 box36647_11_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a6826598648654925472549154405150213120 box36647_11_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a68265 box36647_11_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x6594957474927451712092867083827380929072874282a686547254715470838273 box36647_11_gram26_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x659495747492745171209286708382738092 box36647_11_gram26_run32_eq (box36647_11_gram26_run40_eq)))))

def box36647_11_gram26 : Tree 11 := .close 41 0x6594957474927451712092867083827380929072874282a6865472547154708382738792749280929041321085a682a682659864865492547254915440515021312085a67495426521656194956485648654
private theorem box36647_11_gram26_checked : box36647_11_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram26_run (by decide +kernel)

def box36647_11_gram24 : Tree 11 := .split 0 0x0 4 6 (-186899799350857) box36647_11_gram25 box36647_11_gram26
private theorem box36647_11_gram24_checked : box36647_11_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram24_run box36647_11_gram24_left_eq box36647_11_gram24_right_eq box36647_11_gram25_checked box36647_11_gram26_checked

def box36647_11_gram22 : Tree 11 := .split 9 0x85a6865485a686a4a4652165869461946154 4 5 (12231384150709) box36647_11_gram23 box36647_11_gram24
private theorem box36647_11_gram22_checked : box36647_11_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram22_run box36647_11_gram22_left_eq box36647_11_gram22_right_eq box36647_11_gram23_checked box36647_11_gram24_checked

private def box36647_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram21_right.bind (run row36647Orientation.signs 3 0x502121656194))).map Grid.toRows)
private def box36647_11_gram27_run0 : Option (Grid 11) := box36647_11_gram27_run0Rows.map Grid.ofRows
private theorem box36647_11_gram27_run0_eq : (box36647_11_gram21_right.bind (run row36647Orientation.signs 3 0x502121656194)) = box36647_11_gram27_run0 := by decide +kernel

private theorem box36647_11_gram27_run : box36647_11_gram21_right.bind (run row36647Orientation.signs 3 0x502121656194) = box36647_11_gram27_run0 :=
  box36647_11_gram27_run0_eq

private def box36647_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram27_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram27_left : Option (Grid 11) := box36647_11_gram27_leftRows.map Grid.ofRows
private theorem box36647_11_gram27_left_eq : splitChild? row36647Orientation.signs box36647_11_gram27_run0 0 0 4 5 (12231384150709) false = box36647_11_gram27_left := by decide +kernel

private def box36647_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram27_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram27_right : Option (Grid 11) := box36647_11_gram27_rightRows.map Grid.ofRows
private theorem box36647_11_gram27_right_eq : splitChild? row36647Orientation.signs box36647_11_gram27_run0 0 0 4 5 (12231384150709) true = box36647_11_gram27_right := by decide +kernel

private def box36647_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram27_left.bind (run row36647Orientation.signs 8 0x8273874282a99864904186a4a96492547254915482a57495a465426595648564a052405195415041))).map Grid.toRows)
private def box36647_11_gram28_run0 : Option (Grid 11) := box36647_11_gram28_run0Rows.map Grid.ofRows
private theorem box36647_11_gram28_run0_eq : (box36647_11_gram27_left.bind (run row36647Orientation.signs 8 0x8273874282a99864904186a4a96492547254915482a57495a465426595648564a052405195415041)) = box36647_11_gram28_run0 := by decide +kernel

private def box36647_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram28_run0.bind (run row36647Orientation.signs 8 0x8273874282a99864904186a4a96492547254915482a57495))).map Grid.toRows)
private def box36647_11_gram28_run8 : Option (Grid 11) := box36647_11_gram28_run8Rows.map Grid.ofRows
private theorem box36647_11_gram28_run8_eq : (box36647_11_gram28_run0.bind (run row36647Orientation.signs 8 0x8273874282a99864904186a4a96492547254915482a57495)) = box36647_11_gram28_run8 := by decide +kernel

private def box36647_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram28_run8.bind (run row36647Orientation.signs 4 0x8273874282a99864))).map Grid.toRows)
private def box36647_11_gram28_run16 : Option (Grid 11) := box36647_11_gram28_run16Rows.map Grid.ofRows
private theorem box36647_11_gram28_run16_eq : (box36647_11_gram28_run8.bind (run row36647Orientation.signs 4 0x8273874282a99864)) = box36647_11_gram28_run16 := by decide +kernel

private theorem box36647_11_gram28_run : box36647_11_gram27_left.bind (run row36647Orientation.signs 20 0x8273874282a99864904186a4a96492547254915482a57495a465426595648564a052405195415041) = box36647_11_gram28_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x8273874282a99864904186a4a96492547254915482a57495a465426595648564a052405195415041 box36647_11_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x8273874282a99864904186a4a96492547254915482a57495 box36647_11_gram28_run8_eq (box36647_11_gram28_run16_eq))

private def box36647_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram28_run16 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram28_left : Option (Grid 11) := box36647_11_gram28_leftRows.map Grid.ofRows
private theorem box36647_11_gram28_left_eq : splitChild? row36647Orientation.signs box36647_11_gram28_run16 0 0 4 6 (-161947168607979) false = box36647_11_gram28_left := by decide +kernel

private def box36647_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram28_run16 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram28_right : Option (Grid 11) := box36647_11_gram28_rightRows.map Grid.ofRows
private theorem box36647_11_gram28_right_eq : splitChild? row36647Orientation.signs box36647_11_gram28_run16 0 0 4 6 (-161947168607979) true = box36647_11_gram28_right := by decide +kernel

private def box36647_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram28_left.bind (run row36647Orientation.signs 8 0x60526051509770838073874282a980a974954265a96498649564))).map Grid.toRows)
private def box36647_11_gram29_run0 : Option (Grid 11) := box36647_11_gram29_run0Rows.map Grid.ofRows
private theorem box36647_11_gram29_run0_eq : (box36647_11_gram28_left.bind (run row36647Orientation.signs 8 0x60526051509770838073874282a980a974954265a96498649564)) = box36647_11_gram29_run0 := by decide +kernel

private def box36647_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram29_run0.bind (run row36647Orientation.signs 5 0x60526051509770838073))).map Grid.toRows)
private def box36647_11_gram29_run8 : Option (Grid 11) := box36647_11_gram29_run8Rows.map Grid.ofRows
private theorem box36647_11_gram29_run8_eq : (box36647_11_gram29_run0.bind (run row36647Orientation.signs 5 0x60526051509770838073)) = box36647_11_gram29_run8 := by decide +kernel

private theorem box36647_11_gram29_run : box36647_11_gram28_left.bind (run row36647Orientation.signs 13 0x60526051509770838073874282a980a974954265a96498649564) = box36647_11_gram29_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x60526051509770838073874282a980a974954265a96498649564 box36647_11_gram29_run0_eq (box36647_11_gram29_run8_eq)

def box36647_11_gram29 : Tree 11 := .close 13 0x60526051509770838073874282a980a974954265a96498649564
private theorem box36647_11_gram29_checked : box36647_11_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram29_run (by decide +kernel)

private def box36647_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram28_right.bind (run row36647Orientation.signs 8 0x6052605150977083807380928742904182a992a6749542656194a9649864956491646154))).map Grid.toRows)
private def box36647_11_gram30_run0 : Option (Grid 11) := box36647_11_gram30_run0Rows.map Grid.ofRows
private theorem box36647_11_gram30_run0_eq : (box36647_11_gram28_right.bind (run row36647Orientation.signs 8 0x6052605150977083807380928742904182a992a6749542656194a9649864956491646154)) = box36647_11_gram30_run0 := by decide +kernel

private def box36647_11_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram30_run0.bind (run row36647Orientation.signs 8 0x6052605150977083807380928742904182a992a6))).map Grid.toRows)
private def box36647_11_gram30_run8 : Option (Grid 11) := box36647_11_gram30_run8Rows.map Grid.ofRows
private theorem box36647_11_gram30_run8_eq : (box36647_11_gram30_run0.bind (run row36647Orientation.signs 8 0x6052605150977083807380928742904182a992a6)) = box36647_11_gram30_run8 := by decide +kernel

private def box36647_11_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram30_run8.bind (run row36647Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36647_11_gram30_run16 : Option (Grid 11) := box36647_11_gram30_run16Rows.map Grid.ofRows
private theorem box36647_11_gram30_run16_eq : (box36647_11_gram30_run8.bind (run row36647Orientation.signs 2 0x60526051)) = box36647_11_gram30_run16 := by decide +kernel

private theorem box36647_11_gram30_run : box36647_11_gram28_right.bind (run row36647Orientation.signs 18 0x6052605150977083807380928742904182a992a6749542656194a9649864956491646154) = box36647_11_gram30_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6052605150977083807380928742904182a992a6749542656194a9649864956491646154 box36647_11_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6052605150977083807380928742904182a992a6 box36647_11_gram30_run8_eq (box36647_11_gram30_run16_eq))

def box36647_11_gram30 : Tree 11 := .close 18 0x6052605150977083807380928742904182a992a6749542656194a9649864956491646154
private theorem box36647_11_gram30_checked : box36647_11_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram30_run (by decide +kernel)

def box36647_11_gram28 : Tree 11 := .split 20 0x8273874282a99864904186a4a96492547254915482a57495a465426595648564a052405195415041 4 6 (-161947168607979) box36647_11_gram29 box36647_11_gram30
private theorem box36647_11_gram28_checked : box36647_11_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram28_run box36647_11_gram28_left_eq box36647_11_gram28_right_eq box36647_11_gram29_checked box36647_11_gram30_checked

private def box36647_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram27_right.bind (run row36647Orientation.signs 8 0x7496765472547692749676547254769274967654725474967692765492547495a465426595644251))).map Grid.toRows)
private def box36647_11_gram31_run0 : Option (Grid 11) := box36647_11_gram31_run0Rows.map Grid.ofRows
private theorem box36647_11_gram31_run0_eq : (box36647_11_gram27_right.bind (run row36647Orientation.signs 8 0x7496765472547692749676547254769274967654725474967692765492547495a465426595644251)) = box36647_11_gram31_run0 := by decide +kernel

private def box36647_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram31_run0.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547496))).map Grid.toRows)
private def box36647_11_gram31_run8 : Option (Grid 11) := box36647_11_gram31_run8Rows.map Grid.ofRows
private theorem box36647_11_gram31_run8_eq : (box36647_11_gram31_run0.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547496)) = box36647_11_gram31_run8 := by decide +kernel

private def box36647_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram31_run8.bind (run row36647Orientation.signs 4 0x7496765472547692))).map Grid.toRows)
private def box36647_11_gram31_run16 : Option (Grid 11) := box36647_11_gram31_run16Rows.map Grid.ofRows
private theorem box36647_11_gram31_run16_eq : (box36647_11_gram31_run8.bind (run row36647Orientation.signs 4 0x7496765472547692)) = box36647_11_gram31_run16 := by decide +kernel

private theorem box36647_11_gram31_run : box36647_11_gram27_right.bind (run row36647Orientation.signs 20 0x7496765472547692749676547254769274967654725474967692765492547495a465426595644251) = box36647_11_gram31_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x7496765472547692749676547254769274967654725474967692765492547495a465426595644251 box36647_11_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x749676547254769274967654725476927496765472547496 box36647_11_gram31_run8_eq (box36647_11_gram31_run16_eq))

private def box36647_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram31_run16 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram31_left : Option (Grid 11) := box36647_11_gram31_leftRows.map Grid.ofRows
private theorem box36647_11_gram31_left_eq : splitChild? row36647Orientation.signs box36647_11_gram31_run16 0 0 4 6 (-161947168607979) false = box36647_11_gram31_left := by decide +kernel

private def box36647_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram31_run16 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram31_right : Option (Grid 11) := box36647_11_gram31_rightRows.map Grid.ofRows
private theorem box36647_11_gram31_right_eq : splitChild? row36647Orientation.signs box36647_11_gram31_run16 0 0 4 6 (-161947168607979) true = box36647_11_gram31_right := by decide +kernel

private def box36647_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram31_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265216586a4869461949564765472547692))).map Grid.toRows)
private def box36647_11_gram32_run0 : Option (Grid 11) := box36647_11_gram32_run0Rows.map Grid.ofRows
private theorem box36647_11_gram32_run0_eq : (box36647_11_gram31_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265216586a4869461949564765472547692)) = box36647_11_gram32_run0 := by decide +kernel

private def box36647_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram32_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265))).map Grid.toRows)
private def box36647_11_gram32_run8 : Option (Grid 11) := box36647_11_gram32_run8Rows.map Grid.ofRows
private theorem box36647_11_gram32_run8_eq : (box36647_11_gram32_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265)) = box36647_11_gram32_run8 := by decide +kernel

private def box36647_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram32_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254))).map Grid.toRows)
private def box36647_11_gram32_run16 : Option (Grid 11) := box36647_11_gram32_run16Rows.map Grid.ofRows
private theorem box36647_11_gram32_run16_eq : (box36647_11_gram32_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254)) = box36647_11_gram32_run16 := by decide +kernel

private def box36647_11_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram32_run16.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a5))).map Grid.toRows)
private def box36647_11_gram32_run24 : Option (Grid 11) := box36647_11_gram32_run24Rows.map Grid.ofRows
private theorem box36647_11_gram32_run24_eq : (box36647_11_gram32_run16.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a5)) = box36647_11_gram32_run24 := by decide +kernel

private def box36647_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram32_run24.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a9986472547083))).map Grid.toRows)
private def box36647_11_gram32_run32 : Option (Grid 11) := box36647_11_gram32_run32Rows.map Grid.ofRows
private theorem box36647_11_gram32_run32_eq : (box36647_11_gram32_run24.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a9986472547083)) = box36647_11_gram32_run32 := by decide +kernel

private def box36647_11_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram32_run32.bind (run row36647Orientation.signs 6 0x217021505097715470838073))).map Grid.toRows)
private def box36647_11_gram32_run40 : Option (Grid 11) := box36647_11_gram32_run40Rows.map Grid.ofRows
private theorem box36647_11_gram32_run40_eq : (box36647_11_gram32_run32.bind (run row36647Orientation.signs 6 0x217021505097715470838073)) = box36647_11_gram32_run40 := by decide +kernel

private theorem box36647_11_gram32_run : box36647_11_gram31_left.bind (run row36647Orientation.signs 46 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265216586a4869461949564765472547692) = box36647_11_gram32_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265216586a4869461949564765472547692 box36647_11_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265 box36647_11_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254 box36647_11_gram32_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a5 box36647_11_gram32_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x217021505097715470838073749280929072874282a9986472547083 box36647_11_gram32_run32_eq (box36647_11_gram32_run40_eq)))))

def box36647_11_gram32 : Tree 11 := .close 46 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a9749682a586a4a984a96498648564765492547254915476924051502185a67496a4654265216586a4869461949564765472547692
private theorem box36647_11_gram32_checked : box36647_11_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram32_run (by decide +kernel)

private def box36647_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram31_right.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5a4654265216586a46194956485647654))).map Grid.toRows)
private def box36647_11_gram33_run0 : Option (Grid 11) := box36647_11_gram33_run0Rows.map Grid.ofRows
private theorem box36647_11_gram33_run0_eq : (box36647_11_gram31_right.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5a4654265216586a46194956485647654)) = box36647_11_gram33_run0 := by decide +kernel

private def box36647_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram33_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5))).map Grid.toRows)
private def box36647_11_gram33_run8 : Option (Grid 11) := box36647_11_gram33_run8Rows.map Grid.ofRows
private theorem box36647_11_gram33_run8_eq : (box36647_11_gram33_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5)) = box36647_11_gram33_run8 := by decide +kernel

private def box36647_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram33_run8.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864))).map Grid.toRows)
private def box36647_11_gram33_run16 : Option (Grid 11) := box36647_11_gram33_run16Rows.map Grid.ofRows
private theorem box36647_11_gram33_run16_eq : (box36647_11_gram33_run8.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864)) = box36647_11_gram33_run16 := by decide +kernel

private def box36647_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram33_run16.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273))).map Grid.toRows)
private def box36647_11_gram33_run24 : Option (Grid 11) := box36647_11_gram33_run24Rows.map Grid.ofRows
private theorem box36647_11_gram33_run24_eq : (box36647_11_gram33_run16.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742725470838273)) = box36647_11_gram33_run24 := by decide +kernel

private def box36647_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram33_run24.bind (run row36647Orientation.signs 2 0x52105097))).map Grid.toRows)
private def box36647_11_gram33_run32 : Option (Grid 11) := box36647_11_gram33_run32Rows.map Grid.ofRows
private theorem box36647_11_gram33_run32_eq : (box36647_11_gram33_run24.bind (run row36647Orientation.signs 2 0x52105097)) = box36647_11_gram33_run32 := by decide +kernel

private theorem box36647_11_gram33_run : box36647_11_gram31_right.bind (run row36647Orientation.signs 34 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5a4654265216586a46194956485647654) = box36647_11_gram33_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5a4654265216586a46194956485647654 box36647_11_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5 box36647_11_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864 box36647_11_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x5210509770838073809290728742725470838273 box36647_11_gram33_run24_eq (box36647_11_gram33_run32_eq))))

def box36647_11_gram33 : Tree 11 := .close 34 0x5210509770838073809290728742725470838273749280928742904182a97496a9649864765492547254915440515021749682a5a4654265216586a46194956485647654
private theorem box36647_11_gram33_checked : box36647_11_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram33_run (by decide +kernel)

def box36647_11_gram31 : Tree 11 := .split 20 0x7496765472547692749676547254769274967654725474967692765492547495a465426595644251 4 6 (-161947168607979) box36647_11_gram32 box36647_11_gram33
private theorem box36647_11_gram31_checked : box36647_11_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram31_run box36647_11_gram31_left_eq box36647_11_gram31_right_eq box36647_11_gram32_checked box36647_11_gram33_checked

def box36647_11_gram27 : Tree 11 := .split 3 0x502121656194 4 5 (12231384150709) box36647_11_gram28 box36647_11_gram31
private theorem box36647_11_gram27_checked : box36647_11_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram27_run box36647_11_gram27_left_eq box36647_11_gram27_right_eq box36647_11_gram28_checked box36647_11_gram31_checked

def box36647_11_gram21 : Tree 11 := .split 6 0xa452426542a69154a4519541 4 6 (-174423483979418) box36647_11_gram22 box36647_11_gram27
theorem box36647_11_gram21_checked : box36647_11_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram21_run box36647_11_gram21_left_eq box36647_11_gram21_right_eq box36647_11_gram22_checked box36647_11_gram27_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
