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
private def box36647_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram271_left.bind (run row36647Orientation.signs 7 0x6194915482a642a6a465a2659564))).map Grid.toRows)
private def box36647_14_gram272_run0 : Option (Grid 11) := box36647_14_gram272_run0Rows.map Grid.ofRows
private theorem box36647_14_gram272_run0_eq : (box36647_14_gram271_left.bind (run row36647Orientation.signs 7 0x6194915482a642a6a465a2659564)) = box36647_14_gram272_run0 := by decide +kernel

private theorem box36647_14_gram272_run : box36647_14_gram271_left.bind (run row36647Orientation.signs 7 0x6194915482a642a6a465a2659564) = box36647_14_gram272_run0 :=
  box36647_14_gram272_run0_eq

private def box36647_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram272_run0 0 0 4 5 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram272_left : Option (Grid 11) := box36647_14_gram272_leftRows.map Grid.ofRows
private theorem box36647_14_gram272_left_eq : splitChild? row36647Orientation.signs box36647_14_gram272_run0 0 0 4 5 (89710961707705) false = box36647_14_gram272_left := by decide +kernel

private def box36647_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram272_run0 0 0 4 5 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram272_right : Option (Grid 11) := box36647_14_gram272_rightRows.map Grid.ofRows
private theorem box36647_14_gram272_right_eq : splitChild? row36647Orientation.signs box36647_14_gram272_run0 0 0 4 5 (89710961707705) true = box36647_14_gram272_right := by decide +kernel

private def box36647_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram272_left.bind (run row36647Orientation.signs 3 0x425121a66154))).map Grid.toRows)
private def box36647_14_gram273_run0 : Option (Grid 11) := box36647_14_gram273_run0Rows.map Grid.ofRows
private theorem box36647_14_gram273_run0_eq : (box36647_14_gram272_left.bind (run row36647Orientation.signs 3 0x425121a66154)) = box36647_14_gram273_run0 := by decide +kernel

private theorem box36647_14_gram273_run : box36647_14_gram272_left.bind (run row36647Orientation.signs 3 0x425121a66154) = box36647_14_gram273_run0 :=
  box36647_14_gram273_run0_eq

private def box36647_14_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram273_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram273_left : Option (Grid 11) := box36647_14_gram273_leftRows.map Grid.ofRows
private theorem box36647_14_gram273_left_eq : splitChild? row36647Orientation.signs box36647_14_gram273_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram273_left := by decide +kernel

private def box36647_14_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram273_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram273_right : Option (Grid 11) := box36647_14_gram273_rightRows.map Grid.ofRows
private theorem box36647_14_gram273_right_eq : splitChild? row36647Orientation.signs box36647_14_gram273_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram273_right := by decide +kernel

private def box36647_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram273_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram274_run0 : Option (Grid 11) := box36647_14_gram274_run0Rows.map Grid.ofRows
private theorem box36647_14_gram274_run0_eq : (box36647_14_gram273_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram274_run0 := by decide +kernel

private theorem box36647_14_gram274_run : box36647_14_gram273_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram274_run0 :=
  box36647_14_gram274_run0_eq

private def box36647_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram274_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram274_left : Option (Grid 11) := box36647_14_gram274_leftRows.map Grid.ofRows
private theorem box36647_14_gram274_left_eq : splitChild? row36647Orientation.signs box36647_14_gram274_run0 0 0 5 6 (65054350993799) false = box36647_14_gram274_left := by decide +kernel

private def box36647_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram274_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram274_right : Option (Grid 11) := box36647_14_gram274_rightRows.map Grid.ofRows
private theorem box36647_14_gram274_right_eq : splitChild? row36647Orientation.signs box36647_14_gram274_run0 0 0 5 6 (65054350993799) true = box36647_14_gram274_right := by decide +kernel

private def box36647_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram274_left.bind (run row36647Orientation.signs 5 0x90515021a26521659564))).map Grid.toRows)
private def box36647_14_gram275_run0 : Option (Grid 11) := box36647_14_gram275_run0Rows.map Grid.ofRows
private theorem box36647_14_gram275_run0_eq : (box36647_14_gram274_left.bind (run row36647Orientation.signs 5 0x90515021a26521659564)) = box36647_14_gram275_run0 := by decide +kernel

private theorem box36647_14_gram275_run : box36647_14_gram274_left.bind (run row36647Orientation.signs 5 0x90515021a26521659564) = box36647_14_gram275_run0 :=
  box36647_14_gram275_run0_eq

private def box36647_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram275_run0 0 0 4 5 (83546809029228) false).map Grid.toRows)
private def box36647_14_gram275_left : Option (Grid 11) := box36647_14_gram275_leftRows.map Grid.ofRows
private theorem box36647_14_gram275_left_eq : splitChild? row36647Orientation.signs box36647_14_gram275_run0 0 0 4 5 (83546809029228) false = box36647_14_gram275_left := by decide +kernel

private def box36647_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram275_run0 0 0 4 5 (83546809029228) true).map Grid.toRows)
private def box36647_14_gram275_right : Option (Grid 11) := box36647_14_gram275_rightRows.map Grid.ofRows
private theorem box36647_14_gram275_right_eq : splitChild? row36647Orientation.signs box36647_14_gram275_run0 0 0 4 5 (83546809029228) true = box36647_14_gram275_right := by decide +kernel

private def box36647_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram275_left.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_14_gram276_run0 : Option (Grid 11) := box36647_14_gram276_run0Rows.map Grid.ofRows
private theorem box36647_14_gram276_run0_eq : (box36647_14_gram275_left.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a06260525042405150217495a4654265a1652165956461544251)) = box36647_14_gram276_run0 := by decide +kernel

private def box36647_14_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram276_run0.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a0626052504240515021))).map Grid.toRows)
private def box36647_14_gram276_run8 : Option (Grid 11) := box36647_14_gram276_run8Rows.map Grid.ofRows
private theorem box36647_14_gram276_run8_eq : (box36647_14_gram276_run0.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a0626052504240515021)) = box36647_14_gram276_run8 := by decide +kernel

private def box36647_14_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram276_run8.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254))).map Grid.toRows)
private def box36647_14_gram276_run16 : Option (Grid 11) := box36647_14_gram276_run16Rows.map Grid.ofRows
private theorem box36647_14_gram276_run16_eq : (box36647_14_gram276_run8.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a99864749290a186a4a9649254)) = box36647_14_gram276_run16 := by decide +kernel

private def box36647_14_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram276_run16.bind (run row36647Orientation.signs 7 0x6594957474517120708387427021))).map Grid.toRows)
private def box36647_14_gram276_run24 : Option (Grid 11) := box36647_14_gram276_run24Rows.map Grid.ofRows
private theorem box36647_14_gram276_run24_eq : (box36647_14_gram276_run16.bind (run row36647Orientation.signs 7 0x6594957474517120708387427021)) = box36647_14_gram276_run24 := by decide +kernel

private theorem box36647_14_gram276_run : box36647_14_gram275_left.bind (run row36647Orientation.signs 31 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a06260525042405150217495a4654265a1652165956461544251) = box36647_14_gram276_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a06260525042405150217495a4654265a1652165956461544251 box36647_14_gram276_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a0626052504240515021 box36647_14_gram276_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x659495747451712070838742702182a980a99864749290a186a4a9649254 box36647_14_gram276_run16_eq (box36647_14_gram276_run24_eq)))

def box36647_14_gram276 : Tree 11 := .close 31 0x659495747451712070838742702182a980a99864749290a186a4a9649254725491547154a06260525042405150217495a4654265a1652165956461544251
private theorem box36647_14_gram276_checked : box36647_14_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram275_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram276_run (by decide +kernel)

private def box36647_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram275_right.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052504240515021a4654265216561544251))).map Grid.toRows)
private def box36647_14_gram277_run0 : Option (Grid 11) := box36647_14_gram277_run0Rows.map Grid.ofRows
private theorem box36647_14_gram277_run0_eq : (box36647_14_gram275_right.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052504240515021a4654265216561544251)) = box36647_14_gram277_run0 := by decide +kernel

private def box36647_14_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram277_run0.bind (run row36647Orientation.signs 7 0x90a186a4a96492549154a0626052))).map Grid.toRows)
private def box36647_14_gram277_run8 : Option (Grid 11) := box36647_14_gram277_run8Rows.map Grid.ofRows
private theorem box36647_14_gram277_run8_eq : (box36647_14_gram277_run0.bind (run row36647Orientation.signs 7 0x90a186a4a96492549154a0626052)) = box36647_14_gram277_run8 := by decide +kernel

private theorem box36647_14_gram277_run : box36647_14_gram275_right.bind (run row36647Orientation.signs 15 0x90a186a4a96492549154a0626052504240515021a4654265216561544251) = box36647_14_gram277_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x90a186a4a96492549154a0626052504240515021a4654265216561544251 box36647_14_gram277_run0_eq (box36647_14_gram277_run8_eq)

private def box36647_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram277_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram277_left : Option (Grid 11) := box36647_14_gram277_leftRows.map Grid.ofRows
private theorem box36647_14_gram277_left_eq : splitChild? row36647Orientation.signs box36647_14_gram277_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram277_left := by decide +kernel

private def box36647_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram277_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram277_right : Option (Grid 11) := box36647_14_gram277_rightRows.map Grid.ofRows
private theorem box36647_14_gram277_right_eq : splitChild? row36647Orientation.signs box36647_14_gram277_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram277_right := by decide +kernel

private def box36647_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram277_left.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495a465a96498649564))).map Grid.toRows)
private def box36647_14_gram278_run0 : Option (Grid 11) := box36647_14_gram278_run0Rows.map Grid.ofRows
private theorem box36647_14_gram278_run0_eq : (box36647_14_gram277_left.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495a465a96498649564)) = box36647_14_gram278_run0 := by decide +kernel

private def box36647_14_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram278_run0.bind (run row36647Orientation.signs 5 0x40a8a098807387427042))).map Grid.toRows)
private def box36647_14_gram278_run8 : Option (Grid 11) := box36647_14_gram278_run8Rows.map Grid.ofRows
private theorem box36647_14_gram278_run8_eq : (box36647_14_gram278_run0.bind (run row36647Orientation.signs 5 0x40a8a098807387427042)) = box36647_14_gram278_run8 := by decide +kernel

private theorem box36647_14_gram278_run : box36647_14_gram277_left.bind (run row36647Orientation.signs 13 0x40a8a098807387427042405182a980a97495a465a96498649564) = box36647_14_gram278_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x40a8a098807387427042405182a980a97495a465a96498649564 box36647_14_gram278_run0_eq (box36647_14_gram278_run8_eq)

def box36647_14_gram278 : Tree 11 := .close 13 0x40a8a098807387427042405182a980a97495a465a96498649564
private theorem box36647_14_gram278_checked : box36647_14_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram277_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram278_run (by decide +kernel)

private def box36647_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram277_right.bind (run row36647Orientation.signs 8 0x40755074708387424051502182a980a974952165a964986495646154))).map Grid.toRows)
private def box36647_14_gram279_run0 : Option (Grid 11) := box36647_14_gram279_run0Rows.map Grid.ofRows
private theorem box36647_14_gram279_run0_eq : (box36647_14_gram277_right.bind (run row36647Orientation.signs 8 0x40755074708387424051502182a980a974952165a964986495646154)) = box36647_14_gram279_run0 := by decide +kernel

private def box36647_14_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram279_run0.bind (run row36647Orientation.signs 6 0x407550747083874240515021))).map Grid.toRows)
private def box36647_14_gram279_run8 : Option (Grid 11) := box36647_14_gram279_run8Rows.map Grid.ofRows
private theorem box36647_14_gram279_run8_eq : (box36647_14_gram279_run0.bind (run row36647Orientation.signs 6 0x407550747083874240515021)) = box36647_14_gram279_run8 := by decide +kernel

private theorem box36647_14_gram279_run : box36647_14_gram277_right.bind (run row36647Orientation.signs 14 0x40755074708387424051502182a980a974952165a964986495646154) = box36647_14_gram279_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x40755074708387424051502182a980a974952165a964986495646154 box36647_14_gram279_run0_eq (box36647_14_gram279_run8_eq)

def box36647_14_gram279 : Tree 11 := .close 14 0x40755074708387424051502182a980a974952165a964986495646154
private theorem box36647_14_gram279_checked : box36647_14_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram277_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram279_run (by decide +kernel)

def box36647_14_gram277 : Tree 11 := .split 15 0x90a186a4a96492549154a0626052504240515021a4654265216561544251 4 6 (-194501557241806) box36647_14_gram278 box36647_14_gram279
private theorem box36647_14_gram277_checked : box36647_14_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram275_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram277_run box36647_14_gram277_left_eq box36647_14_gram277_right_eq box36647_14_gram278_checked box36647_14_gram279_checked

def box36647_14_gram275 : Tree 11 := .split 5 0x90515021a26521659564 4 5 (83546809029228) box36647_14_gram276 box36647_14_gram277
private theorem box36647_14_gram275_checked : box36647_14_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram274_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram275_run box36647_14_gram275_left_eq box36647_14_gram275_right_eq box36647_14_gram276_checked box36647_14_gram277_checked

private def box36647_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram274_right.bind (run row36647Orientation.signs 8 0x9051504276515021a265426571652165956461546152))).map Grid.toRows)
private def box36647_14_gram280_run0 : Option (Grid 11) := box36647_14_gram280_run0Rows.map Grid.ofRows
private theorem box36647_14_gram280_run0_eq : (box36647_14_gram274_right.bind (run row36647Orientation.signs 8 0x9051504276515021a265426571652165956461546152)) = box36647_14_gram280_run0 := by decide +kernel

private def box36647_14_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram280_run0.bind (run row36647Orientation.signs 3 0x905150427651))).map Grid.toRows)
private def box36647_14_gram280_run8 : Option (Grid 11) := box36647_14_gram280_run8Rows.map Grid.ofRows
private theorem box36647_14_gram280_run8_eq : (box36647_14_gram280_run0.bind (run row36647Orientation.signs 3 0x905150427651)) = box36647_14_gram280_run8 := by decide +kernel

private theorem box36647_14_gram280_run : box36647_14_gram274_right.bind (run row36647Orientation.signs 11 0x9051504276515021a265426571652165956461546152) = box36647_14_gram280_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9051504276515021a265426571652165956461546152 box36647_14_gram280_run0_eq (box36647_14_gram280_run8_eq)

private def box36647_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram280_run8 0 0 4 5 (83546809029228) false).map Grid.toRows)
private def box36647_14_gram280_left : Option (Grid 11) := box36647_14_gram280_leftRows.map Grid.ofRows
private theorem box36647_14_gram280_left_eq : splitChild? row36647Orientation.signs box36647_14_gram280_run8 0 0 4 5 (83546809029228) false = box36647_14_gram280_left := by decide +kernel

private def box36647_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram280_run8 0 0 4 5 (83546809029228) true).map Grid.toRows)
private def box36647_14_gram280_right : Option (Grid 11) := box36647_14_gram280_rightRows.map Grid.ofRows
private theorem box36647_14_gram280_right_eq : splitChild? row36647Orientation.signs box36647_14_gram280_run8 0 0 4 5 (83546809029228) true = box36647_14_gram280_right := by decide +kernel

private def box36647_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram280_left.bind (run row36647Orientation.signs 8 0x90a186a4a96472549154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_14_gram281_run0 : Option (Grid 11) := box36647_14_gram281_run0Rows.map Grid.ofRows
private theorem box36647_14_gram281_run0_eq : (box36647_14_gram280_left.bind (run row36647Orientation.signs 8 0x90a186a4a96472549154a06260525042405150217495a46542652165956461544251)) = box36647_14_gram281_run0 := by decide +kernel

private def box36647_14_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram281_run0.bind (run row36647Orientation.signs 8 0x90a186a4a96472549154a062605250424051))).map Grid.toRows)
private def box36647_14_gram281_run8 : Option (Grid 11) := box36647_14_gram281_run8Rows.map Grid.ofRows
private theorem box36647_14_gram281_run8_eq : (box36647_14_gram281_run0.bind (run row36647Orientation.signs 8 0x90a186a4a96472549154a062605250424051)) = box36647_14_gram281_run8 := by decide +kernel

private def box36647_14_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram281_run8.bind (run row36647Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box36647_14_gram281_run16 : Option (Grid 11) := box36647_14_gram281_run16Rows.map Grid.ofRows
private theorem box36647_14_gram281_run16_eq : (box36647_14_gram281_run8.bind (run row36647Orientation.signs 1 0x90a1)) = box36647_14_gram281_run16 := by decide +kernel

private theorem box36647_14_gram281_run : box36647_14_gram280_left.bind (run row36647Orientation.signs 17 0x90a186a4a96472549154a06260525042405150217495a46542652165956461544251) = box36647_14_gram281_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x90a186a4a96472549154a06260525042405150217495a46542652165956461544251 box36647_14_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x90a186a4a96472549154a062605250424051 box36647_14_gram281_run8_eq (box36647_14_gram281_run16_eq))

private def box36647_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram281_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram281_left : Option (Grid 11) := box36647_14_gram281_leftRows.map Grid.ofRows
private theorem box36647_14_gram281_left_eq : splitChild? row36647Orientation.signs box36647_14_gram281_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram281_left := by decide +kernel

private def box36647_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram281_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram281_right : Option (Grid 11) := box36647_14_gram281_rightRows.map Grid.ofRows
private theorem box36647_14_gram281_right_eq : splitChild? row36647Orientation.signs box36647_14_gram281_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram281_right := by decide +kernel

private def box36647_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram281_left.bind (run row36647Orientation.signs 8 0x814080a940a8a098807387427042405181a980a982a642a67495a4658694a96498649564))).map Grid.toRows)
private def box36647_14_gram282_run0 : Option (Grid 11) := box36647_14_gram282_run0Rows.map Grid.ofRows
private theorem box36647_14_gram282_run0_eq : (box36647_14_gram281_left.bind (run row36647Orientation.signs 8 0x814080a940a8a098807387427042405181a980a982a642a67495a4658694a96498649564)) = box36647_14_gram282_run0 := by decide +kernel

private def box36647_14_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram282_run0.bind (run row36647Orientation.signs 8 0x814080a940a8a098807387427042405181a980a9))).map Grid.toRows)
private def box36647_14_gram282_run8 : Option (Grid 11) := box36647_14_gram282_run8Rows.map Grid.ofRows
private theorem box36647_14_gram282_run8_eq : (box36647_14_gram282_run0.bind (run row36647Orientation.signs 8 0x814080a940a8a098807387427042405181a980a9)) = box36647_14_gram282_run8 := by decide +kernel

private def box36647_14_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram282_run8.bind (run row36647Orientation.signs 2 0x814080a9))).map Grid.toRows)
private def box36647_14_gram282_run16 : Option (Grid 11) := box36647_14_gram282_run16Rows.map Grid.ofRows
private theorem box36647_14_gram282_run16_eq : (box36647_14_gram282_run8.bind (run row36647Orientation.signs 2 0x814080a9)) = box36647_14_gram282_run16 := by decide +kernel

private theorem box36647_14_gram282_run : box36647_14_gram281_left.bind (run row36647Orientation.signs 18 0x814080a940a8a098807387427042405181a980a982a642a67495a4658694a96498649564) = box36647_14_gram282_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x814080a940a8a098807387427042405181a980a982a642a67495a4658694a96498649564 box36647_14_gram282_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x814080a940a8a098807387427042405181a980a9 box36647_14_gram282_run8_eq (box36647_14_gram282_run16_eq))

def box36647_14_gram282 : Tree 11 := .close 18 0x814080a940a8a098807387427042405181a980a982a642a67495a4658694a96498649564
private theorem box36647_14_gram282_checked : box36647_14_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram281_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram282_run (by decide +kernel)

private def box36647_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram281_right.bind (run row36647Orientation.signs 8 0xa075a765a0845074765470838073a742874270424051502182a980a942a67495a46592652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram283_run0 : Option (Grid 11) := box36647_14_gram283_run0Rows.map Grid.ofRows
private theorem box36647_14_gram283_run0_eq : (box36647_14_gram281_right.bind (run row36647Orientation.signs 8 0xa075a765a0845074765470838073a742874270424051502182a980a942a67495a46592652165a964986495646154)) = box36647_14_gram283_run0 := by decide +kernel

private def box36647_14_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram283_run0.bind (run row36647Orientation.signs 8 0xa075a765a0845074765470838073a742874270424051502182a980a942a6))).map Grid.toRows)
private def box36647_14_gram283_run8 : Option (Grid 11) := box36647_14_gram283_run8Rows.map Grid.ofRows
private theorem box36647_14_gram283_run8_eq : (box36647_14_gram283_run0.bind (run row36647Orientation.signs 8 0xa075a765a0845074765470838073a742874270424051502182a980a942a6)) = box36647_14_gram283_run8 := by decide +kernel

private def box36647_14_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram283_run8.bind (run row36647Orientation.signs 7 0xa075a765a0845074765470838073))).map Grid.toRows)
private def box36647_14_gram283_run16 : Option (Grid 11) := box36647_14_gram283_run16Rows.map Grid.ofRows
private theorem box36647_14_gram283_run16_eq : (box36647_14_gram283_run8.bind (run row36647Orientation.signs 7 0xa075a765a0845074765470838073)) = box36647_14_gram283_run16 := by decide +kernel

private theorem box36647_14_gram283_run : box36647_14_gram281_right.bind (run row36647Orientation.signs 23 0xa075a765a0845074765470838073a742874270424051502182a980a942a67495a46592652165a964986495646154) = box36647_14_gram283_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa075a765a0845074765470838073a742874270424051502182a980a942a67495a46592652165a964986495646154 box36647_14_gram283_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa075a765a0845074765470838073a742874270424051502182a980a942a6 box36647_14_gram283_run8_eq (box36647_14_gram283_run16_eq))

def box36647_14_gram283 : Tree 11 := .close 23 0xa075a765a0845074765470838073a742874270424051502182a980a942a67495a46592652165a964986495646154
private theorem box36647_14_gram283_checked : box36647_14_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram281_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram283_run (by decide +kernel)

def box36647_14_gram281 : Tree 11 := .split 17 0x90a186a4a96472549154a06260525042405150217495a46542652165956461544251 4 6 (-194501557241806) box36647_14_gram282 box36647_14_gram283
private theorem box36647_14_gram281_checked : box36647_14_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram280_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram281_run box36647_14_gram281_left_eq box36647_14_gram281_right_eq box36647_14_gram282_checked box36647_14_gram283_checked

private def box36647_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram280_right.bind (run row36647Orientation.signs 8 0x72a590a1a791a96186a4a96491547154a062a05260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_14_gram284_run0 : Option (Grid 11) := box36647_14_gram284_run0Rows.map Grid.ofRows
private theorem box36647_14_gram284_run0_eq : (box36647_14_gram280_right.bind (run row36647Orientation.signs 8 0x72a590a1a791a96186a4a96491547154a062a05260525042405150217495a46542652165956461544251)) = box36647_14_gram284_run0 := by decide +kernel

private def box36647_14_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram284_run0.bind (run row36647Orientation.signs 8 0x72a590a1a791a96186a4a96491547154a062a052605250424051))).map Grid.toRows)
private def box36647_14_gram284_run8 : Option (Grid 11) := box36647_14_gram284_run8Rows.map Grid.ofRows
private theorem box36647_14_gram284_run8_eq : (box36647_14_gram284_run0.bind (run row36647Orientation.signs 8 0x72a590a1a791a96186a4a96491547154a062a052605250424051)) = box36647_14_gram284_run8 := by decide +kernel

private def box36647_14_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram284_run8.bind (run row36647Orientation.signs 5 0x72a590a1a791a96186a4))).map Grid.toRows)
private def box36647_14_gram284_run16 : Option (Grid 11) := box36647_14_gram284_run16Rows.map Grid.ofRows
private theorem box36647_14_gram284_run16_eq : (box36647_14_gram284_run8.bind (run row36647Orientation.signs 5 0x72a590a1a791a96186a4)) = box36647_14_gram284_run16 := by decide +kernel

private theorem box36647_14_gram284_run : box36647_14_gram280_right.bind (run row36647Orientation.signs 21 0x72a590a1a791a96186a4a96491547154a062a05260525042405150217495a46542652165956461544251) = box36647_14_gram284_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72a590a1a791a96186a4a96491547154a062a05260525042405150217495a46542652165956461544251 box36647_14_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72a590a1a791a96186a4a96491547154a062a052605250424051 box36647_14_gram284_run8_eq (box36647_14_gram284_run16_eq))

private def box36647_14_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram284_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram284_left : Option (Grid 11) := box36647_14_gram284_leftRows.map Grid.ofRows
private theorem box36647_14_gram284_left_eq : splitChild? row36647Orientation.signs box36647_14_gram284_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram284_left := by decide +kernel

private def box36647_14_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram284_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram284_right : Option (Grid 11) := box36647_14_gram284_rightRows.map Grid.ofRows
private theorem box36647_14_gram284_right_eq : splitChild? row36647Orientation.signs box36647_14_gram284_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram284_right := by decide +kernel

private def box36647_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram284_left.bind (run row36647Orientation.signs 8 0x40a8a0988073a0528742704250424051502180a982a642a67495a465216586a48694a964986495646154))).map Grid.toRows)
private def box36647_14_gram285_run0 : Option (Grid 11) := box36647_14_gram285_run0Rows.map Grid.ofRows
private theorem box36647_14_gram285_run0_eq : (box36647_14_gram284_left.bind (run row36647Orientation.signs 8 0x40a8a0988073a0528742704250424051502180a982a642a67495a465216586a48694a964986495646154)) = box36647_14_gram285_run0 := by decide +kernel

private def box36647_14_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram285_run0.bind (run row36647Orientation.signs 8 0x40a8a0988073a0528742704250424051502180a982a642a67495))).map Grid.toRows)
private def box36647_14_gram285_run8 : Option (Grid 11) := box36647_14_gram285_run8Rows.map Grid.ofRows
private theorem box36647_14_gram285_run8_eq : (box36647_14_gram285_run0.bind (run row36647Orientation.signs 8 0x40a8a0988073a0528742704250424051502180a982a642a67495)) = box36647_14_gram285_run8 := by decide +kernel

private def box36647_14_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram285_run8.bind (run row36647Orientation.signs 5 0x40a8a0988073a0528742))).map Grid.toRows)
private def box36647_14_gram285_run16 : Option (Grid 11) := box36647_14_gram285_run16Rows.map Grid.ofRows
private theorem box36647_14_gram285_run16_eq : (box36647_14_gram285_run8.bind (run row36647Orientation.signs 5 0x40a8a0988073a0528742)) = box36647_14_gram285_run16 := by decide +kernel

private theorem box36647_14_gram285_run : box36647_14_gram284_left.bind (run row36647Orientation.signs 21 0x40a8a0988073a0528742704250424051502180a982a642a67495a465216586a48694a964986495646154) = box36647_14_gram285_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a8a0988073a0528742704250424051502180a982a642a67495a465216586a48694a964986495646154 box36647_14_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a0988073a0528742704250424051502180a982a642a67495 box36647_14_gram285_run8_eq (box36647_14_gram285_run16_eq))

def box36647_14_gram285 : Tree 11 := .close 21 0x40a8a0988073a0528742704250424051502180a982a642a67495a465216586a48694a964986495646154
private theorem box36647_14_gram285_checked : box36647_14_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram284_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram285_run (by decide +kernel)

private def box36647_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram284_right.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042504276914051502182a980a942a674957195a46592652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram286_run0 : Option (Grid 11) := box36647_14_gram286_run0Rows.map Grid.ofRows
private theorem box36647_14_gram286_run0_eq : (box36647_14_gram284_right.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042504276914051502182a980a942a674957195a46592652165a964986495646154)) = box36647_14_gram286_run0 := by decide +kernel

private def box36647_14_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram286_run0.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042504276914051502182a980a942a67495))).map Grid.toRows)
private def box36647_14_gram286_run8 : Option (Grid 11) := box36647_14_gram286_run8Rows.map Grid.ofRows
private theorem box36647_14_gram286_run8_eq : (box36647_14_gram286_run0.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042504276914051502182a980a942a67495)) = box36647_14_gram286_run8 := by decide +kernel

private def box36647_14_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram286_run8.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042))).map Grid.toRows)
private def box36647_14_gram286_run16 : Option (Grid 11) := box36647_14_gram286_run16Rows.map Grid.ofRows
private theorem box36647_14_gram286_run16_eq : (box36647_14_gram286_run8.bind (run row36647Orientation.signs 8 0xa075a765a084507470838073a05287427042)) = box36647_14_gram286_run16 := by decide +kernel

private def box36647_14_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram286_run16.bind (run row36647Orientation.signs 1 0xa075))).map Grid.toRows)
private def box36647_14_gram286_run24 : Option (Grid 11) := box36647_14_gram286_run24Rows.map Grid.ofRows
private theorem box36647_14_gram286_run24_eq : (box36647_14_gram286_run16.bind (run row36647Orientation.signs 1 0xa075)) = box36647_14_gram286_run24 := by decide +kernel

private theorem box36647_14_gram286_run : box36647_14_gram284_right.bind (run row36647Orientation.signs 25 0xa075a765a084507470838073a05287427042504276914051502182a980a942a674957195a46592652165a964986495646154) = box36647_14_gram286_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa075a765a084507470838073a05287427042504276914051502182a980a942a674957195a46592652165a964986495646154 box36647_14_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa075a765a084507470838073a05287427042504276914051502182a980a942a67495 box36647_14_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa075a765a084507470838073a05287427042 box36647_14_gram286_run16_eq (box36647_14_gram286_run24_eq)))

def box36647_14_gram286 : Tree 11 := .close 25 0xa075a765a084507470838073a05287427042504276914051502182a980a942a674957195a46592652165a964986495646154
private theorem box36647_14_gram286_checked : box36647_14_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram284_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram286_run (by decide +kernel)

def box36647_14_gram284 : Tree 11 := .split 21 0x72a590a1a791a96186a4a96491547154a062a05260525042405150217495a46542652165956461544251 4 6 (-194501557241806) box36647_14_gram285 box36647_14_gram286
private theorem box36647_14_gram284_checked : box36647_14_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram280_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram284_run box36647_14_gram284_left_eq box36647_14_gram284_right_eq box36647_14_gram285_checked box36647_14_gram286_checked

def box36647_14_gram280 : Tree 11 := .split 11 0x9051504276515021a265426571652165956461546152 4 5 (83546809029228) box36647_14_gram281 box36647_14_gram284
private theorem box36647_14_gram280_checked : box36647_14_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram274_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram280_run box36647_14_gram280_left_eq box36647_14_gram280_right_eq box36647_14_gram281_checked box36647_14_gram284_checked

def box36647_14_gram274 : Tree 11 := .split 1 0x8694 5 6 (65054350993799) box36647_14_gram275 box36647_14_gram280
private theorem box36647_14_gram274_checked : box36647_14_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram274_run box36647_14_gram274_left_eq box36647_14_gram274_right_eq box36647_14_gram275_checked box36647_14_gram280_checked

private theorem box36647_14_gram287_run : box36647_14_gram273_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram273_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram273_right

private def box36647_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram273_right 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram287_left : Option (Grid 11) := box36647_14_gram287_leftRows.map Grid.ofRows
private theorem box36647_14_gram287_left_eq : splitChild? row36647Orientation.signs box36647_14_gram273_right 0 0 5 6 (65054350993799) false = box36647_14_gram287_left := by decide +kernel

private def box36647_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram273_right 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram287_right : Option (Grid 11) := box36647_14_gram287_rightRows.map Grid.ofRows
private theorem box36647_14_gram287_right_eq : splitChild? row36647Orientation.signs box36647_14_gram273_right 0 0 5 6 (65054350993799) true = box36647_14_gram287_right := by decide +kernel

private def box36647_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram287_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram288_run0 : Option (Grid 11) := box36647_14_gram288_run0Rows.map Grid.ofRows
private theorem box36647_14_gram288_run0_eq : (box36647_14_gram287_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154)) = box36647_14_gram288_run0 := by decide +kernel

private def box36647_14_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram288_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_14_gram288_run8 : Option (Grid 11) := box36647_14_gram288_run8Rows.map Grid.ofRows
private theorem box36647_14_gram288_run8_eq : (box36647_14_gram288_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a0626052504240515021)) = box36647_14_gram288_run8 := by decide +kernel

private def box36647_14_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram288_run8.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964))).map Grid.toRows)
private def box36647_14_gram288_run16 : Option (Grid 11) := box36647_14_gram288_run16Rows.map Grid.ofRows
private theorem box36647_14_gram288_run16_eq : (box36647_14_gram288_run8.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964)) = box36647_14_gram288_run16 := by decide +kernel

private def box36647_14_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram288_run16.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a9))).map Grid.toRows)
private def box36647_14_gram288_run24 : Option (Grid 11) := box36647_14_gram288_run24Rows.map Grid.ofRows
private theorem box36647_14_gram288_run24_eq : (box36647_14_gram288_run16.bind (run row36647Orientation.signs 8 0x9465957474517120725470547083874282a9)) = box36647_14_gram288_run24 := by decide +kernel

private def box36647_14_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram288_run24.bind (run row36647Orientation.signs 1 0x9465))).map Grid.toRows)
private def box36647_14_gram288_run32 : Option (Grid 11) := box36647_14_gram288_run32Rows.map Grid.ofRows
private theorem box36647_14_gram288_run32_eq : (box36647_14_gram288_run24.bind (run row36647Orientation.signs 1 0x9465)) = box36647_14_gram288_run32 := by decide +kernel

private theorem box36647_14_gram288_run : box36647_14_gram287_left.bind (run row36647Orientation.signs 33 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154) = box36647_14_gram288_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154 box36647_14_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a0626052504240515021 box36647_14_gram288_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964 box36647_14_gram288_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x9465957474517120725470547083874282a9 box36647_14_gram288_run24_eq (box36647_14_gram288_run32_eq))))

def box36647_14_gram288 : Tree 11 := .close 33 0x9465957474517120725470547083874282a980a99864749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154
private theorem box36647_14_gram288_checked : box36647_14_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram287_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram288_run (by decide +kernel)

private def box36647_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram287_right.bind (run row36647Orientation.signs 8 0x98647254749290a186a4a96492549154a062605290515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram289_run0 : Option (Grid 11) := box36647_14_gram289_run0Rows.map Grid.ofRows
private theorem box36647_14_gram289_run0_eq : (box36647_14_gram287_right.bind (run row36647Orientation.signs 8 0x98647254749290a186a4a96492549154a062605290515021a465a2654265216595646154)) = box36647_14_gram289_run0 := by decide +kernel

private def box36647_14_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram289_run0.bind (run row36647Orientation.signs 8 0x98647254749290a186a4a96492549154a0626052))).map Grid.toRows)
private def box36647_14_gram289_run8 : Option (Grid 11) := box36647_14_gram289_run8Rows.map Grid.ofRows
private theorem box36647_14_gram289_run8_eq : (box36647_14_gram289_run0.bind (run row36647Orientation.signs 8 0x98647254749290a186a4a96492549154a0626052)) = box36647_14_gram289_run8 := by decide +kernel

private def box36647_14_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram289_run8.bind (run row36647Orientation.signs 2 0x98647254))).map Grid.toRows)
private def box36647_14_gram289_run16 : Option (Grid 11) := box36647_14_gram289_run16Rows.map Grid.ofRows
private theorem box36647_14_gram289_run16_eq : (box36647_14_gram289_run8.bind (run row36647Orientation.signs 2 0x98647254)) = box36647_14_gram289_run16 := by decide +kernel

private theorem box36647_14_gram289_run : box36647_14_gram287_right.bind (run row36647Orientation.signs 18 0x98647254749290a186a4a96492549154a062605290515021a465a2654265216595646154) = box36647_14_gram289_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x98647254749290a186a4a96492549154a062605290515021a465a2654265216595646154 box36647_14_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x98647254749290a186a4a96492549154a0626052 box36647_14_gram289_run8_eq (box36647_14_gram289_run16_eq))

private def box36647_14_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram289_run16 0 0 4 5 (83546809029228) false).map Grid.toRows)
private def box36647_14_gram289_left : Option (Grid 11) := box36647_14_gram289_leftRows.map Grid.ofRows
private theorem box36647_14_gram289_left_eq : splitChild? row36647Orientation.signs box36647_14_gram289_run16 0 0 4 5 (83546809029228) false = box36647_14_gram289_left := by decide +kernel

private def box36647_14_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram289_run16 0 0 4 5 (83546809029228) true).map Grid.toRows)
private def box36647_14_gram289_right : Option (Grid 11) := box36647_14_gram289_rightRows.map Grid.ofRows
private theorem box36647_14_gram289_right_eq : splitChild? row36647Orientation.signs box36647_14_gram289_run16 0 0 4 5 (83546809029228) true = box36647_14_gram289_right := by decide +kernel

private def box36647_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram289_left.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a45260528742704250424051502182a980a97495a46542652165956492547254615490547492a052504242514051))).map Grid.toRows)
private def box36647_14_gram290_run0 : Option (Grid 11) := box36647_14_gram290_run0Rows.map Grid.ofRows
private theorem box36647_14_gram290_run0_eq : (box36647_14_gram289_left.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a45260528742704250424051502182a980a97495a46542652165956492547254615490547492a052504242514051)) = box36647_14_gram290_run0 := by decide +kernel

private def box36647_14_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram290_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a45260528742704250424051502182a980a97495a4654265216595649254))).map Grid.toRows)
private def box36647_14_gram290_run8 : Option (Grid 11) := box36647_14_gram290_run8Rows.map Grid.ofRows
private theorem box36647_14_gram290_run8_eq : (box36647_14_gram290_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a45260528742704250424051502182a980a97495a4654265216595649254)) = box36647_14_gram290_run8 := by decide +kernel

private def box36647_14_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram290_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a452605287427042504240515021))).map Grid.toRows)
private def box36647_14_gram290_run16 : Option (Grid 11) := box36647_14_gram290_run16Rows.map Grid.ofRows
private theorem box36647_14_gram290_run16_eq : (box36647_14_gram290_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0848073a452605287427042504240515021)) = box36647_14_gram290_run16 := by decide +kernel

private def box36647_14_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram290_run16.bind (run row36647Orientation.signs 3 0x20a660a5a084))).map Grid.toRows)
private def box36647_14_gram290_run24 : Option (Grid 11) := box36647_14_gram290_run24Rows.map Grid.ofRows
private theorem box36647_14_gram290_run24_eq : (box36647_14_gram290_run16.bind (run row36647Orientation.signs 3 0x20a660a5a084)) = box36647_14_gram290_run24 := by decide +kernel

private theorem box36647_14_gram290_run : box36647_14_gram289_left.bind (run row36647Orientation.signs 27 0x20a660a5a0848073a45260528742704250424051502182a980a97495a46542652165956492547254615490547492a052504242514051) = box36647_14_gram290_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x20a660a5a0848073a45260528742704250424051502182a980a97495a46542652165956492547254615490547492a052504242514051 box36647_14_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x20a660a5a0848073a45260528742704250424051502182a980a97495a4654265216595649254 box36647_14_gram290_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x20a660a5a0848073a452605287427042504240515021 box36647_14_gram290_run16_eq (box36647_14_gram290_run24_eq)))

def box36647_14_gram290 : Tree 11 := .close 27 0x20a660a5a0848073a45260528742704250424051502182a980a97495a46542652165956492547254615490547492a052504242514051
private theorem box36647_14_gram290_checked : box36647_14_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram289_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram290_run (by decide +kernel)

private def box36647_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram289_right.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a4625462a062a45260526542504242514051))).map Grid.toRows)
private def box36647_14_gram291_run0 : Option (Grid 11) := box36647_14_gram291_run0Rows.map Grid.ofRows
private theorem box36647_14_gram291_run0_eq : (box36647_14_gram289_right.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a4625462a062a45260526542504242514051)) = box36647_14_gram291_run0 := by decide +kernel

private def box36647_14_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram291_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a462))).map Grid.toRows)
private def box36647_14_gram291_run8 : Option (Grid 11) := box36647_14_gram291_run8Rows.map Grid.ofRows
private theorem box36647_14_gram291_run8_eq : (box36647_14_gram291_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a462)) = box36647_14_gram291_run8 := by decide +kernel

private def box36647_14_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram291_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a265))).map Grid.toRows)
private def box36647_14_gram291_run16 : Option (Grid 11) := box36647_14_gram291_run16Rows.map Grid.ofRows
private theorem box36647_14_gram291_run16_eq : (box36647_14_gram291_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a980a97495a265)) = box36647_14_gram291_run16 := by decide +kernel

private def box36647_14_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram291_run16.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_14_gram291_run24 : Option (Grid 11) := box36647_14_gram291_run24Rows.map Grid.ofRows
private theorem box36647_14_gram291_run24_eq : (box36647_14_gram291_run16.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_14_gram291_run24 := by decide +kernel

private theorem box36647_14_gram291_run : box36647_14_gram289_right.bind (run row36647Orientation.signs 26 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a4625462a062a45260526542504242514051) = box36647_14_gram291_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a4625462a062a45260526542504242514051 box36647_14_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a462 box36647_14_gram291_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x80738742804270424051502182a980a97495a265 box36647_14_gram291_run16_eq (box36647_14_gram291_run24_eq)))

def box36647_14_gram291 : Tree 11 := .close 26 0x80738742804270424051502182a980a97495a26542652165a9649564925461549054a4625462a062a45260526542504242514051
private theorem box36647_14_gram291_checked : box36647_14_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram289_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram291_run (by decide +kernel)

def box36647_14_gram289 : Tree 11 := .split 18 0x98647254749290a186a4a96492549154a062605290515021a465a2654265216595646154 4 5 (83546809029228) box36647_14_gram290 box36647_14_gram291
private theorem box36647_14_gram289_checked : box36647_14_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram287_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram289_run box36647_14_gram289_left_eq box36647_14_gram289_right_eq box36647_14_gram290_checked box36647_14_gram291_checked

def box36647_14_gram287 : Tree 11 := .split 0 0x0 5 6 (65054350993799) box36647_14_gram288 box36647_14_gram289
private theorem box36647_14_gram287_checked : box36647_14_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram273_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram287_run box36647_14_gram287_left_eq box36647_14_gram287_right_eq box36647_14_gram288_checked box36647_14_gram289_checked

def box36647_14_gram273 : Tree 11 := .split 3 0x425121a66154 4 6 (-188337404563329) box36647_14_gram274 box36647_14_gram287
private theorem box36647_14_gram273_checked : box36647_14_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram272_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram273_run box36647_14_gram273_left_eq box36647_14_gram273_right_eq box36647_14_gram274_checked box36647_14_gram287_checked

private def box36647_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram272_right.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154))).map Grid.toRows)
private def box36647_14_gram292_run0 : Option (Grid 11) := box36647_14_gram292_run0Rows.map Grid.ofRows
private theorem box36647_14_gram292_run0_eq : (box36647_14_gram272_right.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154)) = box36647_14_gram292_run0 := by decide +kernel

private theorem box36647_14_gram292_run : box36647_14_gram272_right.bind (run row36647Orientation.signs 7 0x42512154425121a6426561949154) = box36647_14_gram292_run0 :=
  box36647_14_gram292_run0_eq

private def box36647_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram292_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram292_left : Option (Grid 11) := box36647_14_gram292_leftRows.map Grid.ofRows
private theorem box36647_14_gram292_left_eq : splitChild? row36647Orientation.signs box36647_14_gram292_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram292_left := by decide +kernel

private def box36647_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram292_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram292_right : Option (Grid 11) := box36647_14_gram292_rightRows.map Grid.ofRows
private theorem box36647_14_gram292_right_eq : splitChild? row36647Orientation.signs box36647_14_gram292_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram292_right := by decide +kernel

private def box36647_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram292_left.bind (run row36647Orientation.signs 3 0x905150428694))).map Grid.toRows)
private def box36647_14_gram293_run0 : Option (Grid 11) := box36647_14_gram293_run0Rows.map Grid.ofRows
private theorem box36647_14_gram293_run0_eq : (box36647_14_gram292_left.bind (run row36647Orientation.signs 3 0x905150428694)) = box36647_14_gram293_run0 := by decide +kernel

private theorem box36647_14_gram293_run : box36647_14_gram292_left.bind (run row36647Orientation.signs 3 0x905150428694) = box36647_14_gram293_run0 :=
  box36647_14_gram293_run0_eq

private def box36647_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram293_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram293_left : Option (Grid 11) := box36647_14_gram293_leftRows.map Grid.ofRows
private theorem box36647_14_gram293_left_eq : splitChild? row36647Orientation.signs box36647_14_gram293_run0 0 0 5 6 (65054350993799) false = box36647_14_gram293_left := by decide +kernel

private def box36647_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram293_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram293_right : Option (Grid 11) := box36647_14_gram293_rightRows.map Grid.ofRows
private theorem box36647_14_gram293_right_eq : splitChild? row36647Orientation.signs box36647_14_gram293_run0 0 0 5 6 (65054350993799) true = box36647_14_gram293_right := by decide +kernel

private def box36647_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram293_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_14_gram294_run0 : Option (Grid 11) := box36647_14_gram294_run0Rows.map Grid.ofRows
private theorem box36647_14_gram294_run0_eq : (box36647_14_gram293_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_14_gram294_run0 := by decide +kernel

private theorem box36647_14_gram294_run : box36647_14_gram293_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_14_gram294_run0 :=
  box36647_14_gram294_run0_eq

private def box36647_14_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram294_run0 0 0 4 5 (95875114386181) false).map Grid.toRows)
private def box36647_14_gram294_left : Option (Grid 11) := box36647_14_gram294_leftRows.map Grid.ofRows
private theorem box36647_14_gram294_left_eq : splitChild? row36647Orientation.signs box36647_14_gram294_run0 0 0 4 5 (95875114386181) false = box36647_14_gram294_left := by decide +kernel

private def box36647_14_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram294_run0 0 0 4 5 (95875114386181) true).map Grid.toRows)
private def box36647_14_gram294_right : Option (Grid 11) := box36647_14_gram294_rightRows.map Grid.ofRows
private theorem box36647_14_gram294_right_eq : splitChild? row36647Orientation.signs box36647_14_gram294_run0 0 0 4 5 (95875114386181) true = box36647_14_gram294_right := by decide +kernel

private def box36647_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram294_left.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a0626052504240515021a4654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram295_run0 : Option (Grid 11) := box36647_14_gram295_run0Rows.map Grid.ofRows
private theorem box36647_14_gram295_run0_eq : (box36647_14_gram294_left.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a0626052504240515021a4654265a165216595646154)) = box36647_14_gram295_run0 := by decide +kernel

private def box36647_14_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram295_run0.bind (run row36647Orientation.signs 7 0x90a186a4a9649154a06260525042))).map Grid.toRows)
private def box36647_14_gram295_run8 : Option (Grid 11) := box36647_14_gram295_run8Rows.map Grid.ofRows
private theorem box36647_14_gram295_run8_eq : (box36647_14_gram295_run0.bind (run row36647Orientation.signs 7 0x90a186a4a9649154a06260525042)) = box36647_14_gram295_run8 := by decide +kernel

private theorem box36647_14_gram295_run : box36647_14_gram294_left.bind (run row36647Orientation.signs 15 0x90a186a4a9649154a0626052504240515021a4654265a165216595646154) = box36647_14_gram295_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x90a186a4a9649154a0626052504240515021a4654265a165216595646154 box36647_14_gram295_run0_eq (box36647_14_gram295_run8_eq)

private def box36647_14_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram295_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram295_left : Option (Grid 11) := box36647_14_gram295_leftRows.map Grid.ofRows
private theorem box36647_14_gram295_left_eq : splitChild? row36647Orientation.signs box36647_14_gram295_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram295_left := by decide +kernel

private def box36647_14_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram295_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram295_right : Option (Grid 11) := box36647_14_gram295_rightRows.map Grid.ofRows
private theorem box36647_14_gram295_right_eq : splitChild? row36647Orientation.signs box36647_14_gram295_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram295_right := by decide +kernel

private def box36647_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram295_left.bind (run row36647Orientation.signs 8 0x40a8807387427042405182a980a97495926598649564))).map Grid.toRows)
private def box36647_14_gram296_run0 : Option (Grid 11) := box36647_14_gram296_run0Rows.map Grid.ofRows
private theorem box36647_14_gram296_run0_eq : (box36647_14_gram295_left.bind (run row36647Orientation.signs 8 0x40a8807387427042405182a980a97495926598649564)) = box36647_14_gram296_run0 := by decide +kernel

private def box36647_14_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram296_run0.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_14_gram296_run8 : Option (Grid 11) := box36647_14_gram296_run8Rows.map Grid.ofRows
private theorem box36647_14_gram296_run8_eq : (box36647_14_gram296_run0.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_14_gram296_run8 := by decide +kernel

private theorem box36647_14_gram296_run : box36647_14_gram295_left.bind (run row36647Orientation.signs 11 0x40a8807387427042405182a980a97495926598649564) = box36647_14_gram296_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8807387427042405182a980a97495926598649564 box36647_14_gram296_run0_eq (box36647_14_gram296_run8_eq)

def box36647_14_gram296 : Tree 11 := .close 11 0x40a8807387427042405182a980a97495926598649564
private theorem box36647_14_gram296_checked : box36647_14_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram295_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram296_run (by decide +kernel)

private def box36647_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram295_right.bind (run row36647Orientation.signs 8 0x40755074708387424051502182a980a9749592652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram297_run0 : Option (Grid 11) := box36647_14_gram297_run0Rows.map Grid.ofRows
private theorem box36647_14_gram297_run0_eq : (box36647_14_gram295_right.bind (run row36647Orientation.signs 8 0x40755074708387424051502182a980a9749592652165a964986495646154)) = box36647_14_gram297_run0 := by decide +kernel

private def box36647_14_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram297_run0.bind (run row36647Orientation.signs 7 0x40755074708387424051502182a9))).map Grid.toRows)
private def box36647_14_gram297_run8 : Option (Grid 11) := box36647_14_gram297_run8Rows.map Grid.ofRows
private theorem box36647_14_gram297_run8_eq : (box36647_14_gram297_run0.bind (run row36647Orientation.signs 7 0x40755074708387424051502182a9)) = box36647_14_gram297_run8 := by decide +kernel

private theorem box36647_14_gram297_run : box36647_14_gram295_right.bind (run row36647Orientation.signs 15 0x40755074708387424051502182a980a9749592652165a964986495646154) = box36647_14_gram297_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40755074708387424051502182a980a9749592652165a964986495646154 box36647_14_gram297_run0_eq (box36647_14_gram297_run8_eq)

def box36647_14_gram297 : Tree 11 := .close 15 0x40755074708387424051502182a980a9749592652165a964986495646154
private theorem box36647_14_gram297_checked : box36647_14_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram297_run (by decide +kernel)

def box36647_14_gram295 : Tree 11 := .split 15 0x90a186a4a9649154a0626052504240515021a4654265a165216595646154 4 6 (-194501557241806) box36647_14_gram296 box36647_14_gram297
private theorem box36647_14_gram295_checked : box36647_14_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram295_run box36647_14_gram295_left_eq box36647_14_gram295_right_eq box36647_14_gram296_checked box36647_14_gram297_checked

private def box36647_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram294_right.bind (run row36647Orientation.signs 8 0x90a1a96186a49154a0626052504240515021a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_14_gram298_run0 : Option (Grid 11) := box36647_14_gram298_run0Rows.map Grid.ofRows
private theorem box36647_14_gram298_run0_eq : (box36647_14_gram294_right.bind (run row36647Orientation.signs 8 0x90a1a96186a49154a0626052504240515021a4654265a1652165956461544251)) = box36647_14_gram298_run0 := by decide +kernel

private def box36647_14_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram298_run0.bind (run row36647Orientation.signs 8 0x90a1a96186a49154a062605250424051))).map Grid.toRows)
private def box36647_14_gram298_run8 : Option (Grid 11) := box36647_14_gram298_run8Rows.map Grid.ofRows
private theorem box36647_14_gram298_run8_eq : (box36647_14_gram298_run0.bind (run row36647Orientation.signs 8 0x90a1a96186a49154a062605250424051)) = box36647_14_gram298_run8 := by decide +kernel

private theorem box36647_14_gram298_run : box36647_14_gram294_right.bind (run row36647Orientation.signs 16 0x90a1a96186a49154a0626052504240515021a4654265a1652165956461544251) = box36647_14_gram298_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x90a1a96186a49154a0626052504240515021a4654265a1652165956461544251 box36647_14_gram298_run0_eq (box36647_14_gram298_run8_eq)

private def box36647_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram298_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram298_left : Option (Grid 11) := box36647_14_gram298_leftRows.map Grid.ofRows
private theorem box36647_14_gram298_left_eq : splitChild? row36647Orientation.signs box36647_14_gram298_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram298_left := by decide +kernel

private def box36647_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram298_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram298_right : Option (Grid 11) := box36647_14_gram298_rightRows.map Grid.ofRows
private theorem box36647_14_gram298_right_eq : splitChild? row36647Orientation.signs box36647_14_gram298_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram298_right := by decide +kernel

private def box36647_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram298_left.bind (run row36647Orientation.signs 8 0x40a8807387427042405182a980a992a6749598649564))).map Grid.toRows)
private def box36647_14_gram299_run0 : Option (Grid 11) := box36647_14_gram299_run0Rows.map Grid.ofRows
private theorem box36647_14_gram299_run0_eq : (box36647_14_gram298_left.bind (run row36647Orientation.signs 8 0x40a8807387427042405182a980a992a6749598649564)) = box36647_14_gram299_run0 := by decide +kernel

private def box36647_14_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram299_run0.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_14_gram299_run8 : Option (Grid 11) := box36647_14_gram299_run8Rows.map Grid.ofRows
private theorem box36647_14_gram299_run8_eq : (box36647_14_gram299_run0.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_14_gram299_run8 := by decide +kernel

private theorem box36647_14_gram299_run : box36647_14_gram298_left.bind (run row36647Orientation.signs 11 0x40a8807387427042405182a980a992a6749598649564) = box36647_14_gram299_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8807387427042405182a980a992a6749598649564 box36647_14_gram299_run0_eq (box36647_14_gram299_run8_eq)

def box36647_14_gram299 : Tree 11 := .close 11 0x40a8807387427042405182a980a992a6749598649564
private theorem box36647_14_gram299_checked : box36647_14_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram298_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram299_run (by decide +kernel)

private def box36647_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram298_right.bind (run row36647Orientation.signs 8 0x208480738742804270424051502182a980a97495926542652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram300_run0 : Option (Grid 11) := box36647_14_gram300_run0Rows.map Grid.ofRows
private theorem box36647_14_gram300_run0_eq : (box36647_14_gram298_right.bind (run row36647Orientation.signs 8 0x208480738742804270424051502182a980a97495926542652165a964986495646154)) = box36647_14_gram300_run0 := by decide +kernel

private def box36647_14_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram300_run0.bind (run row36647Orientation.signs 8 0x208480738742804270424051502182a980a9))).map Grid.toRows)
private def box36647_14_gram300_run8 : Option (Grid 11) := box36647_14_gram300_run8Rows.map Grid.ofRows
private theorem box36647_14_gram300_run8_eq : (box36647_14_gram300_run0.bind (run row36647Orientation.signs 8 0x208480738742804270424051502182a980a9)) = box36647_14_gram300_run8 := by decide +kernel

private def box36647_14_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram300_run8.bind (run row36647Orientation.signs 1 0x2084))).map Grid.toRows)
private def box36647_14_gram300_run16 : Option (Grid 11) := box36647_14_gram300_run16Rows.map Grid.ofRows
private theorem box36647_14_gram300_run16_eq : (box36647_14_gram300_run8.bind (run row36647Orientation.signs 1 0x2084)) = box36647_14_gram300_run16 := by decide +kernel

private theorem box36647_14_gram300_run : box36647_14_gram298_right.bind (run row36647Orientation.signs 17 0x208480738742804270424051502182a980a97495926542652165a964986495646154) = box36647_14_gram300_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x208480738742804270424051502182a980a97495926542652165a964986495646154 box36647_14_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x208480738742804270424051502182a980a9 box36647_14_gram300_run8_eq (box36647_14_gram300_run16_eq))

def box36647_14_gram300 : Tree 11 := .close 17 0x208480738742804270424051502182a980a97495926542652165a964986495646154
private theorem box36647_14_gram300_checked : box36647_14_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram300_run (by decide +kernel)

def box36647_14_gram298 : Tree 11 := .split 16 0x90a1a96186a49154a0626052504240515021a4654265a1652165956461544251 4 6 (-194501557241806) box36647_14_gram299 box36647_14_gram300
private theorem box36647_14_gram298_checked : box36647_14_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram298_run box36647_14_gram298_left_eq box36647_14_gram298_right_eq box36647_14_gram299_checked box36647_14_gram300_checked

def box36647_14_gram294 : Tree 11 := .split 2 0xa2656152 4 5 (95875114386181) box36647_14_gram295 box36647_14_gram298
private theorem box36647_14_gram294_checked : box36647_14_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram294_run box36647_14_gram294_left_eq box36647_14_gram294_right_eq box36647_14_gram295_checked box36647_14_gram298_checked

private def box36647_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram293_right.bind (run row36647Orientation.signs 8 0x716576917165769176547154749292a69864a961a96491547495a2657165956461546152))).map Grid.toRows)
private def box36647_14_gram301_run0 : Option (Grid 11) := box36647_14_gram301_run0Rows.map Grid.ofRows
private theorem box36647_14_gram301_run0_eq : (box36647_14_gram293_right.bind (run row36647Orientation.signs 8 0x716576917165769176547154749292a69864a961a96491547495a2657165956461546152)) = box36647_14_gram301_run0 := by decide +kernel

private def box36647_14_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram301_run0.bind (run row36647Orientation.signs 8 0x716576917165769176547154749292a69864a961))).map Grid.toRows)
private def box36647_14_gram301_run8 : Option (Grid 11) := box36647_14_gram301_run8Rows.map Grid.ofRows
private theorem box36647_14_gram301_run8_eq : (box36647_14_gram301_run0.bind (run row36647Orientation.signs 8 0x716576917165769176547154749292a69864a961)) = box36647_14_gram301_run8 := by decide +kernel

private def box36647_14_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram301_run8.bind (run row36647Orientation.signs 2 0x71657691))).map Grid.toRows)
private def box36647_14_gram301_run16 : Option (Grid 11) := box36647_14_gram301_run16Rows.map Grid.ofRows
private theorem box36647_14_gram301_run16_eq : (box36647_14_gram301_run8.bind (run row36647Orientation.signs 2 0x71657691)) = box36647_14_gram301_run16 := by decide +kernel

private theorem box36647_14_gram301_run : box36647_14_gram293_right.bind (run row36647Orientation.signs 18 0x716576917165769176547154749292a69864a961a96491547495a2657165956461546152) = box36647_14_gram301_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x716576917165769176547154749292a69864a961a96491547495a2657165956461546152 box36647_14_gram301_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x716576917165769176547154749292a69864a961 box36647_14_gram301_run8_eq (box36647_14_gram301_run16_eq))

private def box36647_14_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram301_run16 0 0 4 5 (95875114386181) false).map Grid.toRows)
private def box36647_14_gram301_left : Option (Grid 11) := box36647_14_gram301_leftRows.map Grid.ofRows
private theorem box36647_14_gram301_left_eq : splitChild? row36647Orientation.signs box36647_14_gram301_run16 0 0 4 5 (95875114386181) false = box36647_14_gram301_left := by decide +kernel

private def box36647_14_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram301_run16 0 0 4 5 (95875114386181) true).map Grid.toRows)
private def box36647_14_gram301_right : Option (Grid 11) := box36647_14_gram301_rightRows.map Grid.ofRows
private theorem box36647_14_gram301_right_eq : splitChild? row36647Orientation.signs box36647_14_gram301_run16 0 0 4 5 (95875114386181) true = box36647_14_gram301_right := by decide +kernel

private def box36647_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram301_left.bind (run row36647Orientation.signs 8 0x804181a972a5a76591545042a7917691a9614051502142657165216595649154615476914251))).map Grid.toRows)
private def box36647_14_gram302_run0 : Option (Grid 11) := box36647_14_gram302_run0Rows.map Grid.ofRows
private theorem box36647_14_gram302_run0_eq : (box36647_14_gram301_left.bind (run row36647Orientation.signs 8 0x804181a972a5a76591545042a7917691a9614051502142657165216595649154615476914251)) = box36647_14_gram302_run0 := by decide +kernel

private def box36647_14_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram302_run0.bind (run row36647Orientation.signs 8 0x804181a972a5a76591545042a7917691a96140515021))).map Grid.toRows)
private def box36647_14_gram302_run8 : Option (Grid 11) := box36647_14_gram302_run8Rows.map Grid.ofRows
private theorem box36647_14_gram302_run8_eq : (box36647_14_gram302_run0.bind (run row36647Orientation.signs 8 0x804181a972a5a76591545042a7917691a96140515021)) = box36647_14_gram302_run8 := by decide +kernel

private def box36647_14_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram302_run8.bind (run row36647Orientation.signs 3 0x804181a972a5))).map Grid.toRows)
private def box36647_14_gram302_run16 : Option (Grid 11) := box36647_14_gram302_run16Rows.map Grid.ofRows
private theorem box36647_14_gram302_run16_eq : (box36647_14_gram302_run8.bind (run row36647Orientation.signs 3 0x804181a972a5)) = box36647_14_gram302_run16 := by decide +kernel

private theorem box36647_14_gram302_run : box36647_14_gram301_left.bind (run row36647Orientation.signs 19 0x804181a972a5a76591545042a7917691a9614051502142657165216595649154615476914251) = box36647_14_gram302_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x804181a972a5a76591545042a7917691a9614051502142657165216595649154615476914251 box36647_14_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x804181a972a5a76591545042a7917691a96140515021 box36647_14_gram302_run8_eq (box36647_14_gram302_run16_eq))

private def box36647_14_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram302_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram302_left : Option (Grid 11) := box36647_14_gram302_leftRows.map Grid.ofRows
private theorem box36647_14_gram302_left_eq : splitChild? row36647Orientation.signs box36647_14_gram302_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram302_left := by decide +kernel

private def box36647_14_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram302_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram302_right : Option (Grid 11) := box36647_14_gram302_rightRows.map Grid.ofRows
private theorem box36647_14_gram302_right_eq : splitChild? row36647Orientation.signs box36647_14_gram302_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram302_right := by decide +kernel

private def box36647_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram302_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042405182a97495a4659564))).map Grid.toRows)
private def box36647_14_gram303_run0 : Option (Grid 11) := box36647_14_gram303_run0Rows.map Grid.ofRows
private theorem box36647_14_gram303_run0_eq : (box36647_14_gram302_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042405182a97495a4659564)) = box36647_14_gram303_run0 := by decide +kernel

private def box36647_14_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram303_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_14_gram303_run8 : Option (Grid 11) := box36647_14_gram303_run8Rows.map Grid.ofRows
private theorem box36647_14_gram303_run8_eq : (box36647_14_gram303_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_14_gram303_run8 := by decide +kernel

private theorem box36647_14_gram303_run : box36647_14_gram302_left.bind (run row36647Orientation.signs 11 0x40a8a0848073a05287427042405182a97495a4659564) = box36647_14_gram303_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8a0848073a05287427042405182a97495a4659564 box36647_14_gram303_run0_eq (box36647_14_gram303_run8_eq)

def box36647_14_gram303 : Tree 11 := .close 11 0x40a8a0848073a05287427042405182a97495a4659564
private theorem box36647_14_gram303_checked : box36647_14_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram302_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram303_run (by decide +kernel)

private def box36647_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram302_right.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250424051502182a942a67495a4652165986495646154))).map Grid.toRows)
private def box36647_14_gram304_run0 : Option (Grid 11) := box36647_14_gram304_run0Rows.map Grid.ofRows
private theorem box36647_14_gram304_run0_eq : (box36647_14_gram302_right.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250424051502182a942a67495a4652165986495646154)) = box36647_14_gram304_run0 := by decide +kernel

private def box36647_14_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram304_run0.bind (run row36647Orientation.signs 8 0xa0848073a05287427042504240515021))).map Grid.toRows)
private def box36647_14_gram304_run8 : Option (Grid 11) := box36647_14_gram304_run8Rows.map Grid.ofRows
private theorem box36647_14_gram304_run8_eq : (box36647_14_gram304_run0.bind (run row36647Orientation.signs 8 0xa0848073a05287427042504240515021)) = box36647_14_gram304_run8 := by decide +kernel

private theorem box36647_14_gram304_run : box36647_14_gram302_right.bind (run row36647Orientation.signs 16 0xa0848073a0528742704250424051502182a942a67495a4652165986495646154) = box36647_14_gram304_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa0848073a0528742704250424051502182a942a67495a4652165986495646154 box36647_14_gram304_run0_eq (box36647_14_gram304_run8_eq)

def box36647_14_gram304 : Tree 11 := .close 16 0xa0848073a0528742704250424051502182a942a67495a4652165986495646154
private theorem box36647_14_gram304_checked : box36647_14_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram304_run (by decide +kernel)

def box36647_14_gram302 : Tree 11 := .split 19 0x804181a972a5a76591545042a7917691a9614051502142657165216595649154615476914251 4 6 (-194501557241806) box36647_14_gram303 box36647_14_gram304
private theorem box36647_14_gram302_checked : box36647_14_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram301_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram302_run box36647_14_gram302_left_eq box36647_14_gram302_right_eq box36647_14_gram303_checked box36647_14_gram304_checked

private def box36647_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram301_right.bind (run row36647Orientation.signs 8 0x804181a972a5a765a0525042a7917691a9614051502142652165915461544251))).map Grid.toRows)
private def box36647_14_gram305_run0 : Option (Grid 11) := box36647_14_gram305_run0Rows.map Grid.ofRows
private theorem box36647_14_gram305_run0_eq : (box36647_14_gram301_right.bind (run row36647Orientation.signs 8 0x804181a972a5a765a0525042a7917691a9614051502142652165915461544251)) = box36647_14_gram305_run0 := by decide +kernel

private def box36647_14_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram305_run0.bind (run row36647Orientation.signs 8 0x804181a972a5a765a0525042a7917691))).map Grid.toRows)
private def box36647_14_gram305_run8 : Option (Grid 11) := box36647_14_gram305_run8Rows.map Grid.ofRows
private theorem box36647_14_gram305_run8_eq : (box36647_14_gram305_run0.bind (run row36647Orientation.signs 8 0x804181a972a5a765a0525042a7917691)) = box36647_14_gram305_run8 := by decide +kernel

private theorem box36647_14_gram305_run : box36647_14_gram301_right.bind (run row36647Orientation.signs 16 0x804181a972a5a765a0525042a7917691a9614051502142652165915461544251) = box36647_14_gram305_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x804181a972a5a765a0525042a7917691a9614051502142652165915461544251 box36647_14_gram305_run0_eq (box36647_14_gram305_run8_eq)

private def box36647_14_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram305_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram305_left : Option (Grid 11) := box36647_14_gram305_leftRows.map Grid.ofRows
private theorem box36647_14_gram305_left_eq : splitChild? row36647Orientation.signs box36647_14_gram305_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram305_left := by decide +kernel

private def box36647_14_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram305_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram305_right : Option (Grid 11) := box36647_14_gram305_rightRows.map Grid.ofRows
private theorem box36647_14_gram305_right_eq : splitChild? row36647Orientation.signs box36647_14_gram305_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram305_right := by decide +kernel

private def box36647_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram305_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a67495a46595648654))).map Grid.toRows)
private def box36647_14_gram306_run0 : Option (Grid 11) := box36647_14_gram306_run0Rows.map Grid.ofRows
private theorem box36647_14_gram306_run0_eq : (box36647_14_gram305_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a67495a46595648654)) = box36647_14_gram306_run0 := by decide +kernel

private def box36647_14_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram306_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_14_gram306_run8 : Option (Grid 11) := box36647_14_gram306_run8Rows.map Grid.ofRows
private theorem box36647_14_gram306_run8_eq : (box36647_14_gram306_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_14_gram306_run8 := by decide +kernel

private theorem box36647_14_gram306_run : box36647_14_gram305_left.bind (run row36647Orientation.signs 11 0x40a8a084807387427042405182a67495a46595648654) = box36647_14_gram306_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8a084807387427042405182a67495a46595648654 box36647_14_gram306_run0_eq (box36647_14_gram306_run8_eq)

def box36647_14_gram306 : Tree 11 := .close 11 0x40a8a084807387427042405182a67495a46595648654
private theorem box36647_14_gram306_checked : box36647_14_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram305_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram306_run (by decide +kernel)

private def box36647_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram305_right.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250424051502182a942a67495a465216595646154))).map Grid.toRows)
private def box36647_14_gram307_run0 : Option (Grid 11) := box36647_14_gram307_run0Rows.map Grid.ofRows
private theorem box36647_14_gram307_run0_eq : (box36647_14_gram305_right.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250424051502182a942a67495a465216595646154)) = box36647_14_gram307_run0 := by decide +kernel

private def box36647_14_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram307_run0.bind (run row36647Orientation.signs 7 0xa0848073a0528742704250424051))).map Grid.toRows)
private def box36647_14_gram307_run8 : Option (Grid 11) := box36647_14_gram307_run8Rows.map Grid.ofRows
private theorem box36647_14_gram307_run8_eq : (box36647_14_gram307_run0.bind (run row36647Orientation.signs 7 0xa0848073a0528742704250424051)) = box36647_14_gram307_run8 := by decide +kernel

private theorem box36647_14_gram307_run : box36647_14_gram305_right.bind (run row36647Orientation.signs 15 0xa0848073a0528742704250424051502182a942a67495a465216595646154) = box36647_14_gram307_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa0848073a0528742704250424051502182a942a67495a465216595646154 box36647_14_gram307_run0_eq (box36647_14_gram307_run8_eq)

def box36647_14_gram307 : Tree 11 := .close 15 0xa0848073a0528742704250424051502182a942a67495a465216595646154
private theorem box36647_14_gram307_checked : box36647_14_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram305_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram307_run (by decide +kernel)

def box36647_14_gram305 : Tree 11 := .split 16 0x804181a972a5a765a0525042a7917691a9614051502142652165915461544251 4 6 (-194501557241806) box36647_14_gram306 box36647_14_gram307
private theorem box36647_14_gram305_checked : box36647_14_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram301_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram305_run box36647_14_gram305_left_eq box36647_14_gram305_right_eq box36647_14_gram306_checked box36647_14_gram307_checked

def box36647_14_gram301 : Tree 11 := .split 18 0x716576917165769176547154749292a69864a961a96491547495a2657165956461546152 4 5 (95875114386181) box36647_14_gram302 box36647_14_gram305
private theorem box36647_14_gram301_checked : box36647_14_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram301_run box36647_14_gram301_left_eq box36647_14_gram301_right_eq box36647_14_gram302_checked box36647_14_gram305_checked

def box36647_14_gram293 : Tree 11 := .split 3 0x905150428694 5 6 (65054350993799) box36647_14_gram294 box36647_14_gram301
private theorem box36647_14_gram293_checked : box36647_14_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram292_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram293_run box36647_14_gram293_left_eq box36647_14_gram293_right_eq box36647_14_gram294_checked box36647_14_gram301_checked

private def box36647_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram292_right.bind (run row36647Orientation.signs 3 0x905150219564))).map Grid.toRows)
private def box36647_14_gram308_run0 : Option (Grid 11) := box36647_14_gram308_run0Rows.map Grid.ofRows
private theorem box36647_14_gram308_run0_eq : (box36647_14_gram292_right.bind (run row36647Orientation.signs 3 0x905150219564)) = box36647_14_gram308_run0 := by decide +kernel

private theorem box36647_14_gram308_run : box36647_14_gram292_right.bind (run row36647Orientation.signs 3 0x905150219564) = box36647_14_gram308_run0 :=
  box36647_14_gram308_run0_eq

private def box36647_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram308_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram308_left : Option (Grid 11) := box36647_14_gram308_leftRows.map Grid.ofRows
private theorem box36647_14_gram308_left_eq : splitChild? row36647Orientation.signs box36647_14_gram308_run0 0 0 5 6 (65054350993799) false = box36647_14_gram308_left := by decide +kernel

private def box36647_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram308_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram308_right : Option (Grid 11) := box36647_14_gram308_rightRows.map Grid.ofRows
private theorem box36647_14_gram308_right_eq : splitChild? row36647Orientation.signs box36647_14_gram308_run0 0 0 5 6 (65054350993799) true = box36647_14_gram308_right := by decide +kernel

private def box36647_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram308_left.bind (run row36647Orientation.signs 8 0x82a99864749290a186a4a96492549154a052504240515021a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram309_run0 : Option (Grid 11) := box36647_14_gram309_run0Rows.map Grid.ofRows
private theorem box36647_14_gram309_run0_eq : (box36647_14_gram308_left.bind (run row36647Orientation.signs 8 0x82a99864749290a186a4a96492549154a052504240515021a465a2654265a165216595646154)) = box36647_14_gram309_run0 := by decide +kernel

private def box36647_14_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram309_run0.bind (run row36647Orientation.signs 8 0x82a99864749290a186a4a96492549154a05250424051))).map Grid.toRows)
private def box36647_14_gram309_run8 : Option (Grid 11) := box36647_14_gram309_run8Rows.map Grid.ofRows
private theorem box36647_14_gram309_run8_eq : (box36647_14_gram309_run0.bind (run row36647Orientation.signs 8 0x82a99864749290a186a4a96492549154a05250424051)) = box36647_14_gram309_run8 := by decide +kernel

private def box36647_14_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram309_run8.bind (run row36647Orientation.signs 3 0x82a998647492))).map Grid.toRows)
private def box36647_14_gram309_run16 : Option (Grid 11) := box36647_14_gram309_run16Rows.map Grid.ofRows
private theorem box36647_14_gram309_run16_eq : (box36647_14_gram309_run8.bind (run row36647Orientation.signs 3 0x82a998647492)) = box36647_14_gram309_run16 := by decide +kernel

private theorem box36647_14_gram309_run : box36647_14_gram308_left.bind (run row36647Orientation.signs 19 0x82a99864749290a186a4a96492549154a052504240515021a465a2654265a165216595646154) = box36647_14_gram309_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x82a99864749290a186a4a96492549154a052504240515021a465a2654265a165216595646154 box36647_14_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x82a99864749290a186a4a96492549154a05250424051 box36647_14_gram309_run8_eq (box36647_14_gram309_run16_eq))

private def box36647_14_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram309_run16 0 0 4 5 (95875114386181) false).map Grid.toRows)
private def box36647_14_gram309_left : Option (Grid 11) := box36647_14_gram309_leftRows.map Grid.ofRows
private theorem box36647_14_gram309_left_eq : splitChild? row36647Orientation.signs box36647_14_gram309_run16 0 0 4 5 (95875114386181) false = box36647_14_gram309_left := by decide +kernel

private def box36647_14_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram309_run16 0 0 4 5 (95875114386181) true).map Grid.toRows)
private def box36647_14_gram309_right : Option (Grid 11) := box36647_14_gram309_rightRows.map Grid.ofRows
private theorem box36647_14_gram309_right_eq : splitChild? row36647Orientation.signs box36647_14_gram309_run16 0 0 4 5 (95875114386181) true = box36647_14_gram309_right := by decide +kernel

private def box36647_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram309_left.bind (run row36647Orientation.signs 8 0x40757083874280424051502182a980a9749542652165a964956492546154a462a0626052504242514051))).map Grid.toRows)
private def box36647_14_gram310_run0 : Option (Grid 11) := box36647_14_gram310_run0Rows.map Grid.ofRows
private theorem box36647_14_gram310_run0_eq : (box36647_14_gram309_left.bind (run row36647Orientation.signs 8 0x40757083874280424051502182a980a9749542652165a964956492546154a462a0626052504242514051)) = box36647_14_gram310_run0 := by decide +kernel

private def box36647_14_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram310_run0.bind (run row36647Orientation.signs 8 0x40757083874280424051502182a980a9749542652165a9649564))).map Grid.toRows)
private def box36647_14_gram310_run8 : Option (Grid 11) := box36647_14_gram310_run8Rows.map Grid.ofRows
private theorem box36647_14_gram310_run8_eq : (box36647_14_gram310_run0.bind (run row36647Orientation.signs 8 0x40757083874280424051502182a980a9749542652165a9649564)) = box36647_14_gram310_run8 := by decide +kernel

private def box36647_14_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram310_run8.bind (run row36647Orientation.signs 5 0x40757083874280424051))).map Grid.toRows)
private def box36647_14_gram310_run16 : Option (Grid 11) := box36647_14_gram310_run16Rows.map Grid.ofRows
private theorem box36647_14_gram310_run16_eq : (box36647_14_gram310_run8.bind (run row36647Orientation.signs 5 0x40757083874280424051)) = box36647_14_gram310_run16 := by decide +kernel

private theorem box36647_14_gram310_run : box36647_14_gram309_left.bind (run row36647Orientation.signs 21 0x40757083874280424051502182a980a9749542652165a964956492546154a462a0626052504242514051) = box36647_14_gram310_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40757083874280424051502182a980a9749542652165a964956492546154a462a0626052504242514051 box36647_14_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40757083874280424051502182a980a9749542652165a9649564 box36647_14_gram310_run8_eq (box36647_14_gram310_run16_eq))

def box36647_14_gram310 : Tree 11 := .close 21 0x40757083874280424051502182a980a9749542652165a964956492546154a462a0626052504242514051
private theorem box36647_14_gram310_checked : box36647_14_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram309_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram310_run (by decide +kernel)

private def box36647_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram309_right.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a9649564925461548073a46287427042504242514051))).map Grid.toRows)
private def box36647_14_gram311_run0 : Option (Grid 11) := box36647_14_gram311_run0Rows.map Grid.ofRows
private theorem box36647_14_gram311_run0_eq : (box36647_14_gram309_right.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a9649564925461548073a46287427042504242514051)) = box36647_14_gram311_run0 := by decide +kernel

private def box36647_14_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram311_run0.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a96495649254))).map Grid.toRows)
private def box36647_14_gram311_run8 : Option (Grid 11) := box36647_14_gram311_run8Rows.map Grid.ofRows
private theorem box36647_14_gram311_run8_eq : (box36647_14_gram311_run0.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a96495649254)) = box36647_14_gram311_run8 := by decide +kernel

private def box36647_14_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram311_run8.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495))).map Grid.toRows)
private def box36647_14_gram311_run16 : Option (Grid 11) := box36647_14_gram311_run16Rows.map Grid.ofRows
private theorem box36647_14_gram311_run16_eq : (box36647_14_gram311_run8.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874280427042504260a14051502182a980a97495)) = box36647_14_gram311_run16 := by decide +kernel

private def box36647_14_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram311_run16.bind (run row36647Orientation.signs 7 0xa0848073a462a062605287428042))).map Grid.toRows)
private def box36647_14_gram311_run24 : Option (Grid 11) := box36647_14_gram311_run24Rows.map Grid.ofRows
private theorem box36647_14_gram311_run24_eq : (box36647_14_gram311_run16.bind (run row36647Orientation.signs 7 0xa0848073a462a062605287428042)) = box36647_14_gram311_run24 := by decide +kernel

private theorem box36647_14_gram311_run : box36647_14_gram309_right.bind (run row36647Orientation.signs 31 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a9649564925461548073a46287427042504242514051) = box36647_14_gram311_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a9649564925461548073a46287427042504242514051 box36647_14_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a96495649254 box36647_14_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa0848073a462a0626052874280427042504260a14051502182a980a97495 box36647_14_gram311_run16_eq (box36647_14_gram311_run24_eq)))

def box36647_14_gram311 : Tree 11 := .close 31 0xa0848073a462a0626052874280427042504260a14051502182a980a97495a4654265a1652165a084a9649564925461548073a46287427042504242514051
private theorem box36647_14_gram311_checked : box36647_14_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram309_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram311_run (by decide +kernel)

def box36647_14_gram309 : Tree 11 := .split 19 0x82a99864749290a186a4a96492549154a052504240515021a465a2654265a165216595646154 4 5 (95875114386181) box36647_14_gram310 box36647_14_gram311
private theorem box36647_14_gram309_checked : box36647_14_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram308_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram309_run box36647_14_gram309_left_eq box36647_14_gram309_right_eq box36647_14_gram310_checked box36647_14_gram311_checked

private def box36647_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram308_right.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_14_gram312_run0 : Option (Grid 11) := box36647_14_gram312_run0Rows.map Grid.ofRows
private theorem box36647_14_gram312_run0_eq : (box36647_14_gram308_right.bind (run row36647Orientation.signs 1 0x4265)) = box36647_14_gram312_run0 := by decide +kernel

private theorem box36647_14_gram312_run : box36647_14_gram308_right.bind (run row36647Orientation.signs 1 0x4265) = box36647_14_gram312_run0 :=
  box36647_14_gram312_run0_eq

private def box36647_14_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram312_run0 0 0 4 5 (95875114386181) false).map Grid.toRows)
private def box36647_14_gram312_left : Option (Grid 11) := box36647_14_gram312_leftRows.map Grid.ofRows
private theorem box36647_14_gram312_left_eq : splitChild? row36647Orientation.signs box36647_14_gram312_run0 0 0 4 5 (95875114386181) false = box36647_14_gram312_left := by decide +kernel

private def box36647_14_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram312_run0 0 0 4 5 (95875114386181) true).map Grid.toRows)
private def box36647_14_gram312_right : Option (Grid 11) := box36647_14_gram312_rightRows.map Grid.ofRows
private theorem box36647_14_gram312_right_eq : splitChild? row36647Orientation.signs box36647_14_gram312_run0 0 0 4 5 (95875114386181) true = box36647_14_gram312_right := by decide +kernel

private def box36647_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram312_left.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_14_gram313_run0 : Option (Grid 11) := box36647_14_gram313_run0Rows.map Grid.ofRows
private theorem box36647_14_gram313_run0_eq : (box36647_14_gram312_left.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_14_gram313_run0 := by decide +kernel

private theorem box36647_14_gram313_run : box36647_14_gram312_left.bind (run row36647Orientation.signs 2 0x54624251) = box36647_14_gram313_run0 :=
  box36647_14_gram313_run0_eq

def box36647_14_gram313 : Tree 11 := .close 2 0x54624251
private theorem box36647_14_gram313_checked : box36647_14_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram312_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram313_run (by decide +kernel)

private def box36647_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram312_right.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_14_gram314_run0 : Option (Grid 11) := box36647_14_gram314_run0Rows.map Grid.ofRows
private theorem box36647_14_gram314_run0_eq : (box36647_14_gram312_right.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_14_gram314_run0 := by decide +kernel

private theorem box36647_14_gram314_run : box36647_14_gram312_right.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_14_gram314_run0 :=
  box36647_14_gram314_run0_eq

def box36647_14_gram314 : Tree 11 := .close 3 0x546265424251
private theorem box36647_14_gram314_checked : box36647_14_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram312_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram314_run (by decide +kernel)

def box36647_14_gram312 : Tree 11 := .split 1 0x4265 4 5 (95875114386181) box36647_14_gram313 box36647_14_gram314
private theorem box36647_14_gram312_checked : box36647_14_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram308_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram312_run box36647_14_gram312_left_eq box36647_14_gram312_right_eq box36647_14_gram313_checked box36647_14_gram314_checked

def box36647_14_gram308 : Tree 11 := .split 3 0x905150219564 5 6 (65054350993799) box36647_14_gram309 box36647_14_gram312
private theorem box36647_14_gram308_checked : box36647_14_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram292_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram308_run box36647_14_gram308_left_eq box36647_14_gram308_right_eq box36647_14_gram309_checked box36647_14_gram312_checked

def box36647_14_gram292 : Tree 11 := .split 7 0x42512154425121a6426561949154 4 6 (-188337404563329) box36647_14_gram293 box36647_14_gram308
private theorem box36647_14_gram292_checked : box36647_14_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram272_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram292_run box36647_14_gram292_left_eq box36647_14_gram292_right_eq box36647_14_gram293_checked box36647_14_gram308_checked

def box36647_14_gram272 : Tree 11 := .split 7 0x6194915482a642a6a465a2659564 4 5 (89710961707705) box36647_14_gram273 box36647_14_gram292
theorem box36647_14_gram272_checked : box36647_14_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram271_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram272_run box36647_14_gram272_left_eq box36647_14_gram272_right_eq box36647_14_gram273_checked box36647_14_gram292_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
