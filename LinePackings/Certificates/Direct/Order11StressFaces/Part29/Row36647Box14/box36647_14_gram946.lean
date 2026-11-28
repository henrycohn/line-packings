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
private def box36647_14_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram945_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_14_gram946_run0 : Option (Grid 11) := box36647_14_gram946_run0Rows.map Grid.ofRows
private theorem box36647_14_gram946_run0_eq : (box36647_14_gram945_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_14_gram946_run0 := by decide +kernel

private theorem box36647_14_gram946_run : box36647_14_gram945_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_14_gram946_run0 :=
  box36647_14_gram946_run0_eq

private def box36647_14_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram946_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram946_left : Option (Grid 11) := box36647_14_gram946_leftRows.map Grid.ofRows
private theorem box36647_14_gram946_left_eq : splitChild? row36647Orientation.signs box36647_14_gram946_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram946_left := by decide +kernel

private def box36647_14_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram946_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram946_right : Option (Grid 11) := box36647_14_gram946_rightRows.map Grid.ofRows
private theorem box36647_14_gram946_right_eq : splitChild? row36647Orientation.signs box36647_14_gram946_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram946_right := by decide +kernel

private def box36647_14_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram946_left.bind (run row36647Orientation.signs 8 0x905150212165425142a621a6a96495646154))).map Grid.toRows)
private def box36647_14_gram947_run0 : Option (Grid 11) := box36647_14_gram947_run0Rows.map Grid.ofRows
private theorem box36647_14_gram947_run0_eq : (box36647_14_gram946_left.bind (run row36647Orientation.signs 8 0x905150212165425142a621a6a96495646154)) = box36647_14_gram947_run0 := by decide +kernel

private def box36647_14_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram947_run0.bind (run row36647Orientation.signs 1 0x9051))).map Grid.toRows)
private def box36647_14_gram947_run8 : Option (Grid 11) := box36647_14_gram947_run8Rows.map Grid.ofRows
private theorem box36647_14_gram947_run8_eq : (box36647_14_gram947_run0.bind (run row36647Orientation.signs 1 0x9051)) = box36647_14_gram947_run8 := by decide +kernel

private theorem box36647_14_gram947_run : box36647_14_gram946_left.bind (run row36647Orientation.signs 9 0x905150212165425142a621a6a96495646154) = box36647_14_gram947_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x905150212165425142a621a6a96495646154 box36647_14_gram947_run0_eq (box36647_14_gram947_run8_eq)

private def box36647_14_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram947_run8 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram947_left : Option (Grid 11) := box36647_14_gram947_leftRows.map Grid.ofRows
private theorem box36647_14_gram947_left_eq : splitChild? row36647Orientation.signs box36647_14_gram947_run8 0 0 5 6 (65054350993799) false = box36647_14_gram947_left := by decide +kernel

private def box36647_14_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram947_run8 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram947_right : Option (Grid 11) := box36647_14_gram947_rightRows.map Grid.ofRows
private theorem box36647_14_gram947_right_eq : splitChild? row36647Orientation.signs box36647_14_gram947_run8 0 0 5 6 (65054350993799) true = box36647_14_gram947_right := by decide +kernel

private def box36647_14_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram947_left.bind (run row36647Orientation.signs 8 0x76917154749292a676549154a9617495a265956461546152))).map Grid.toRows)
private def box36647_14_gram948_run0 : Option (Grid 11) := box36647_14_gram948_run0Rows.map Grid.ofRows
private theorem box36647_14_gram948_run0_eq : (box36647_14_gram947_left.bind (run row36647Orientation.signs 8 0x76917154749292a676549154a9617495a265956461546152)) = box36647_14_gram948_run0 := by decide +kernel

private def box36647_14_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram948_run0.bind (run row36647Orientation.signs 4 0x76917154749292a6))).map Grid.toRows)
private def box36647_14_gram948_run8 : Option (Grid 11) := box36647_14_gram948_run8Rows.map Grid.ofRows
private theorem box36647_14_gram948_run8_eq : (box36647_14_gram948_run0.bind (run row36647Orientation.signs 4 0x76917154749292a6)) = box36647_14_gram948_run8 := by decide +kernel

private theorem box36647_14_gram948_run : box36647_14_gram947_left.bind (run row36647Orientation.signs 12 0x76917154749292a676549154a9617495a265956461546152) = box36647_14_gram948_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x76917154749292a676549154a9617495a265956461546152 box36647_14_gram948_run0_eq (box36647_14_gram948_run8_eq)

private def box36647_14_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram948_run8 0 0 4 5 (108203419743134) false).map Grid.toRows)
private def box36647_14_gram948_left : Option (Grid 11) := box36647_14_gram948_leftRows.map Grid.ofRows
private theorem box36647_14_gram948_left_eq : splitChild? row36647Orientation.signs box36647_14_gram948_run8 0 0 4 5 (108203419743134) false = box36647_14_gram948_left := by decide +kernel

private def box36647_14_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram948_run8 0 0 4 5 (108203419743134) true).map Grid.toRows)
private def box36647_14_gram948_right : Option (Grid 11) := box36647_14_gram948_rightRows.map Grid.ofRows
private theorem box36647_14_gram948_right_eq : splitChild? row36647Orientation.signs box36647_14_gram948_run8 0 0 4 5 (108203419743134) true = box36647_14_gram948_right := by decide +kernel

private def box36647_14_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram948_left.bind (run row36647Orientation.signs 8 0x90a186a49154a0525042a96140515021a4654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram949_run0 : Option (Grid 11) := box36647_14_gram949_run0Rows.map Grid.ofRows
private theorem box36647_14_gram949_run0_eq : (box36647_14_gram948_left.bind (run row36647Orientation.signs 8 0x90a186a49154a0525042a96140515021a4654265a165216595646154)) = box36647_14_gram949_run0 := by decide +kernel

private def box36647_14_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram949_run0.bind (run row36647Orientation.signs 6 0x90a186a49154a0525042a961))).map Grid.toRows)
private def box36647_14_gram949_run8 : Option (Grid 11) := box36647_14_gram949_run8Rows.map Grid.ofRows
private theorem box36647_14_gram949_run8_eq : (box36647_14_gram949_run0.bind (run row36647Orientation.signs 6 0x90a186a49154a0525042a961)) = box36647_14_gram949_run8 := by decide +kernel

private theorem box36647_14_gram949_run : box36647_14_gram948_left.bind (run row36647Orientation.signs 14 0x90a186a49154a0525042a96140515021a4654265a165216595646154) = box36647_14_gram949_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x90a186a49154a0525042a96140515021a4654265a165216595646154 box36647_14_gram949_run0_eq (box36647_14_gram949_run8_eq)

private def box36647_14_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram949_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram949_left : Option (Grid 11) := box36647_14_gram949_leftRows.map Grid.ofRows
private theorem box36647_14_gram949_left_eq : splitChild? row36647Orientation.signs box36647_14_gram949_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram949_left := by decide +kernel

private def box36647_14_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram949_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram949_right : Option (Grid 11) := box36647_14_gram949_rightRows.map Grid.ofRows
private theorem box36647_14_gram949_right_eq : splitChild? row36647Orientation.signs box36647_14_gram949_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram949_right := by decide +kernel

private def box36647_14_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram949_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a9749598649564))).map Grid.toRows)
private def box36647_14_gram950_run0 : Option (Grid 11) := box36647_14_gram950_run0Rows.map Grid.ofRows
private theorem box36647_14_gram950_run0_eq : (box36647_14_gram949_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a9749598649564)) = box36647_14_gram950_run0 := by decide +kernel

private def box36647_14_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram950_run0.bind (run row36647Orientation.signs 2 0x40a8a084))).map Grid.toRows)
private def box36647_14_gram950_run8 : Option (Grid 11) := box36647_14_gram950_run8Rows.map Grid.ofRows
private theorem box36647_14_gram950_run8_eq : (box36647_14_gram950_run0.bind (run row36647Orientation.signs 2 0x40a8a084)) = box36647_14_gram950_run8 := by decide +kernel

private theorem box36647_14_gram950_run : box36647_14_gram949_left.bind (run row36647Orientation.signs 10 0x40a8a084807387427042405182a9749598649564) = box36647_14_gram950_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x40a8a084807387427042405182a9749598649564 box36647_14_gram950_run0_eq (box36647_14_gram950_run8_eq)

def box36647_14_gram950 : Tree 11 := .close 10 0x40a8a084807387427042405182a9749598649564
private theorem box36647_14_gram950_checked : box36647_14_gram950.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram949_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram950_run (by decide +kernel)

private def box36647_14_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram949_right.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250424051502182a980a97495a465926542652165a964986495646154))).map Grid.toRows)
private def box36647_14_gram951_run0 : Option (Grid 11) := box36647_14_gram951_run0Rows.map Grid.ofRows
private theorem box36647_14_gram951_run0_eq : (box36647_14_gram949_right.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250424051502182a980a97495a465926542652165a964986495646154)) = box36647_14_gram951_run0 := by decide +kernel

private def box36647_14_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram951_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250424051502182a980a97495))).map Grid.toRows)
private def box36647_14_gram951_run8 : Option (Grid 11) := box36647_14_gram951_run8Rows.map Grid.ofRows
private theorem box36647_14_gram951_run8_eq : (box36647_14_gram951_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250424051502182a980a97495)) = box36647_14_gram951_run8 := by decide +kernel

private def box36647_14_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram951_run8.bind (run row36647Orientation.signs 5 0xa0848073a06260528742))).map Grid.toRows)
private def box36647_14_gram951_run16 : Option (Grid 11) := box36647_14_gram951_run16Rows.map Grid.ofRows
private theorem box36647_14_gram951_run16_eq : (box36647_14_gram951_run8.bind (run row36647Orientation.signs 5 0xa0848073a06260528742)) = box36647_14_gram951_run16 := by decide +kernel

private theorem box36647_14_gram951_run : box36647_14_gram949_right.bind (run row36647Orientation.signs 21 0xa0848073a062605287428042704250424051502182a980a97495a465926542652165a964986495646154) = box36647_14_gram951_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa0848073a062605287428042704250424051502182a980a97495a465926542652165a964986495646154 box36647_14_gram951_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa0848073a062605287428042704250424051502182a980a97495 box36647_14_gram951_run8_eq (box36647_14_gram951_run16_eq))

def box36647_14_gram951 : Tree 11 := .close 21 0xa0848073a062605287428042704250424051502182a980a97495a465926542652165a964986495646154
private theorem box36647_14_gram951_checked : box36647_14_gram951.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram949_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram951_run (by decide +kernel)

def box36647_14_gram949 : Tree 11 := .split 14 0x90a186a49154a0525042a96140515021a4654265a165216595646154 4 6 (-194501557241806) box36647_14_gram950 box36647_14_gram951
private theorem box36647_14_gram949_checked : box36647_14_gram949.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram948_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram949_run box36647_14_gram949_left_eq box36647_14_gram949_right_eq box36647_14_gram950_checked box36647_14_gram951_checked

private def box36647_14_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram948_right.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265a1657165216595648654915461544251))).map Grid.toRows)
private def box36647_14_gram952_run0 : Option (Grid 11) := box36647_14_gram952_run0Rows.map Grid.ofRows
private theorem box36647_14_gram952_run0_eq : (box36647_14_gram948_right.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265a1657165216595648654915461544251)) = box36647_14_gram952_run0 := by decide +kernel

private def box36647_14_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram952_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265))).map Grid.toRows)
private def box36647_14_gram952_run8 : Option (Grid 11) := box36647_14_gram952_run8Rows.map Grid.ofRows
private theorem box36647_14_gram952_run8_eq : (box36647_14_gram952_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265)) = box36647_14_gram952_run8 := by decide +kernel

private def box36647_14_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram952_run8.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154))).map Grid.toRows)
private def box36647_14_gram952_run16 : Option (Grid 11) := box36647_14_gram952_run16Rows.map Grid.ofRows
private theorem box36647_14_gram952_run16_eq : (box36647_14_gram952_run8.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154)) = box36647_14_gram952_run16 := by decide +kernel

private def box36647_14_gram952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram952_run16.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864))).map Grid.toRows)
private def box36647_14_gram952_run24 : Option (Grid 11) := box36647_14_gram952_run24Rows.map Grid.ofRows
private theorem box36647_14_gram952_run24_eq : (box36647_14_gram952_run16.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864)) = box36647_14_gram952_run24 := by decide +kernel

private def box36647_14_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram952_run24.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a0848073))).map Grid.toRows)
private def box36647_14_gram952_run32 : Option (Grid 11) := box36647_14_gram952_run32Rows.map Grid.ofRows
private theorem box36647_14_gram952_run32_eq : (box36647_14_gram952_run24.bind (run row36647Orientation.signs 8 0x742040a8708380738742a04280427042824040a8a0848073)) = box36647_14_gram952_run32 := by decide +kernel

private def box36647_14_gram952_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram952_run32.bind (run row36647Orientation.signs 4 0x742040a870838073))).map Grid.toRows)
private def box36647_14_gram952_run40 : Option (Grid 11) := box36647_14_gram952_run40Rows.map Grid.ofRows
private theorem box36647_14_gram952_run40_eq : (box36647_14_gram952_run32.bind (run row36647Orientation.signs 4 0x742040a870838073)) = box36647_14_gram952_run40 := by decide +kernel

private theorem box36647_14_gram952_run : box36647_14_gram948_right.bind (run row36647Orientation.signs 44 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265a1657165216595648654915461544251) = box36647_14_gram952_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265a1657165216595648654915461544251 box36647_14_gram952_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265 box36647_14_gram952_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154 box36647_14_gram952_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864 box36647_14_gram952_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a8708380738742a04280427042824040a8a0848073 box36647_14_gram952_run32_eq (box36647_14_gram952_run40_eq)))))

def box36647_14_gram952 : Tree 11 := .close 44 0x742040a8708380738742a04280427042824040a8a084807387428042704282a980a992a674659864a04290a17691a9614051716586a49154a06260525042769140515021a4654265a1657165216595648654915461544251
private theorem box36647_14_gram952_checked : box36647_14_gram952.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram948_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram952_run (by decide +kernel)

def box36647_14_gram948 : Tree 11 := .split 12 0x76917154749292a676549154a9617495a265956461546152 4 5 (108203419743134) box36647_14_gram949 box36647_14_gram952
private theorem box36647_14_gram948_checked : box36647_14_gram948.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram947_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram948_run box36647_14_gram948_left_eq box36647_14_gram948_right_eq box36647_14_gram949_checked box36647_14_gram952_checked

private def box36647_14_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram947_right.bind (run row36647Orientation.signs 8 0x5021a2654265716521659564a06261526052))).map Grid.toRows)
private def box36647_14_gram953_run0 : Option (Grid 11) := box36647_14_gram953_run0Rows.map Grid.ofRows
private theorem box36647_14_gram953_run0_eq : (box36647_14_gram947_right.bind (run row36647Orientation.signs 8 0x5021a2654265716521659564a06261526052)) = box36647_14_gram953_run0 := by decide +kernel

private def box36647_14_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram953_run0.bind (run row36647Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36647_14_gram953_run8 : Option (Grid 11) := box36647_14_gram953_run8Rows.map Grid.ofRows
private theorem box36647_14_gram953_run8_eq : (box36647_14_gram953_run0.bind (run row36647Orientation.signs 1 0x5021)) = box36647_14_gram953_run8 := by decide +kernel

private theorem box36647_14_gram953_run : box36647_14_gram947_right.bind (run row36647Orientation.signs 9 0x5021a2654265716521659564a06261526052) = box36647_14_gram953_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5021a2654265716521659564a06261526052 box36647_14_gram953_run0_eq (box36647_14_gram953_run8_eq)

private def box36647_14_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram953_run8 0 0 4 5 (108203419743134) false).map Grid.toRows)
private def box36647_14_gram953_left : Option (Grid 11) := box36647_14_gram953_leftRows.map Grid.ofRows
private theorem box36647_14_gram953_left_eq : splitChild? row36647Orientation.signs box36647_14_gram953_run8 0 0 4 5 (108203419743134) false = box36647_14_gram953_left := by decide +kernel

private def box36647_14_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram953_run8 0 0 4 5 (108203419743134) true).map Grid.toRows)
private def box36647_14_gram953_right : Option (Grid 11) := box36647_14_gram953_rightRows.map Grid.ofRows
private theorem box36647_14_gram953_right_eq : splitChild? row36647Orientation.signs box36647_14_gram953_run8 0 0 4 5 (108203419743134) true = box36647_14_gram953_right := by decide +kernel

private def box36647_14_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram953_left.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a4654265216595648654825491546154504242514051))).map Grid.toRows)
private def box36647_14_gram954_run0 : Option (Grid 11) := box36647_14_gram954_run0Rows.map Grid.ofRows
private theorem box36647_14_gram954_run0_eq : (box36647_14_gram953_left.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a4654265216595648654825491546154504242514051)) = box36647_14_gram954_run0 := by decide +kernel

private def box36647_14_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run0.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a46542652165))).map Grid.toRows)
private def box36647_14_gram954_run8 : Option (Grid 11) := box36647_14_gram954_run8Rows.map Grid.ofRows
private theorem box36647_14_gram954_run8_eq : (box36647_14_gram954_run0.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a46542652165)) = box36647_14_gram954_run8 := by decide +kernel

private def box36647_14_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run8.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a961))).map Grid.toRows)
private def box36647_14_gram954_run16 : Option (Grid 11) := box36647_14_gram954_run16Rows.map Grid.ofRows
private theorem box36647_14_gram954_run16_eq : (box36647_14_gram954_run8.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a961)) = box36647_14_gram954_run16 := by decide +kernel

private def box36647_14_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run16.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a49254))).map Grid.toRows)
private def box36647_14_gram954_run24 : Option (Grid 11) := box36647_14_gram954_run24Rows.map Grid.ofRows
private theorem box36647_14_gram954_run24_eq : (box36647_14_gram954_run16.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a49254)) = box36647_14_gram954_run24 := by decide +kernel

private def box36647_14_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run24.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a1))).map Grid.toRows)
private def box36647_14_gram954_run32 : Option (Grid 11) := box36647_14_gram954_run32Rows.map Grid.ofRows
private theorem box36647_14_gram954_run32_eq : (box36647_14_gram954_run24.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a1)) = box36647_14_gram954_run32 := by decide +kernel

private def box36647_14_gram954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run32.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a3613120716563727691327071657065708387427691))).map Grid.toRows)
private def box36647_14_gram954_run40 : Option (Grid 11) := box36647_14_gram954_run40Rows.map Grid.ofRows
private theorem box36647_14_gram954_run40_eq : (box36647_14_gram954_run32.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a3613120716563727691327071657065708387427691)) = box36647_14_gram954_run40 := by decide +kernel

private def box36647_14_gram954_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run40.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a36131207165))).map Grid.toRows)
private def box36647_14_gram954_run48 : Option (Grid 11) := box36647_14_gram954_run48Rows.map Grid.ofRows
private theorem box36647_14_gram954_run48_eq : (box36647_14_gram954_run40.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a36131207165)) = box36647_14_gram954_run48 := by decide +kernel

private def box36647_14_gram954_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run48.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a342324031204382))).map Grid.toRows)
private def box36647_14_gram954_run56 : Option (Grid 11) := box36647_14_gram954_run56Rows.map Grid.ofRows
private theorem box36647_14_gram954_run56_eq : (box36647_14_gram954_run48.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a3846384438263724372a342324031204382)) = box36647_14_gram954_run56 := by decide +kernel

private def box36647_14_gram954_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram954_run56.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a384))).map Grid.toRows)
private def box36647_14_gram954_run64 : Option (Grid 11) := box36647_14_gram954_run64Rows.map Grid.ofRows
private theorem box36647_14_gram954_run64_eq : (box36647_14_gram954_run56.bind (run row36647Orientation.signs 8 0x653263a1312032105397317693a4a384)) = box36647_14_gram954_run64 := by decide +kernel

private theorem box36647_14_gram954_run : box36647_14_gram953_left.bind (run row36647Orientation.signs 72 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a4654265216595648654825491546154504242514051) = box36647_14_gram954_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a4654265216595648654825491546154504242514051 box36647_14_gram954_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a46542652165 box36647_14_gram954_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a961 box36647_14_gram954_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a49254 box36647_14_gram954_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a1 box36647_14_gram954_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a3613120716563727691327071657065708387427691 box36647_14_gram954_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a36131207165 box36647_14_gram954_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x653263a1312032105397317693a4a3846384438263724372a342324031204382 box36647_14_gram954_run56_eq (box36647_14_gram954_run64_eq))))))))

def box36647_14_gram954 : Tree 11 := .close 72 0x653263a1312032105397317693a4a3846384438263724372a3423240312043824372324043a874657691a361312071656372769132707165706570838742769182a980a992a6746571659864a04290a17691a961405172a5a765716586a492549154a0626052a0425042a7917691a96176514051502174957195a4654265216595648654825491546154504242514051
private theorem box36647_14_gram954_checked : box36647_14_gram954.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram953_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram954_run (by decide +kernel)

private def box36647_14_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram953_right.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a4654265216598649564865482549154615450424251))).map Grid.toRows)
private def box36647_14_gram955_run0 : Option (Grid 11) := box36647_14_gram955_run0Rows.map Grid.ofRows
private theorem box36647_14_gram955_run0_eq : (box36647_14_gram953_right.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a4654265216598649564865482549154615450424251)) = box36647_14_gram955_run0 := by decide +kernel

private def box36647_14_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run0.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a46542652165))).map Grid.toRows)
private def box36647_14_gram955_run8 : Option (Grid 11) := box36647_14_gram955_run8Rows.map Grid.ofRows
private theorem box36647_14_gram955_run8_eq : (box36647_14_gram955_run0.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a46542652165)) = box36647_14_gram955_run8 := by decide +kernel

private def box36647_14_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run8.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a961))).map Grid.toRows)
private def box36647_14_gram955_run16 : Option (Grid 11) := box36647_14_gram955_run16Rows.map Grid.ofRows
private theorem box36647_14_gram955_run16_eq : (box36647_14_gram955_run8.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a961)) = box36647_14_gram955_run16 := by decide +kernel

private def box36647_14_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run16.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051))).map Grid.toRows)
private def box36647_14_gram955_run24 : Option (Grid 11) := box36647_14_gram955_run24Rows.map Grid.ofRows
private theorem box36647_14_gram955_run24_eq : (box36647_14_gram955_run16.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051)) = box36647_14_gram955_run24 := by decide +kernel

private def box36647_14_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run24.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1))).map Grid.toRows)
private def box36647_14_gram955_run32 : Option (Grid 11) := box36647_14_gram955_run32Rows.map Grid.ofRows
private theorem box36647_14_gram955_run32_eq : (box36647_14_gram955_run24.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1)) = box36647_14_gram955_run32 := by decide +kernel

private def box36647_14_gram955_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run32.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a9))).map Grid.toRows)
private def box36647_14_gram955_run40 : Option (Grid 11) := box36647_14_gram955_run40Rows.map Grid.ofRows
private theorem box36647_14_gram955_run40_eq : (box36647_14_gram955_run32.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a9)) = box36647_14_gram955_run40 := by decide +kernel

private def box36647_14_gram955_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run40.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a97465))).map Grid.toRows)
private def box36647_14_gram955_run48 : Option (Grid 11) := box36647_14_gram955_run48Rows.map Grid.ofRows
private theorem box36647_14_gram955_run48_eq : (box36647_14_gram955_run40.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a97465)) = box36647_14_gram955_run48 := by decide +kernel

private def box36647_14_gram955_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run48.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073))).map Grid.toRows)
private def box36647_14_gram955_run56 : Option (Grid 11) := box36647_14_gram955_run56Rows.map Grid.ofRows
private theorem box36647_14_gram955_run56_eq : (box36647_14_gram955_run48.bind (run row36647Orientation.signs 8 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073)) = box36647_14_gram955_run56 := by decide +kernel

private def box36647_14_gram955_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run56.bind (run row36647Orientation.signs 8 0x60a56075a08450747083807360724072874280427042504276917451))).map Grid.toRows)
private def box36647_14_gram955_run64 : Option (Grid 11) := box36647_14_gram955_run64Rows.map Grid.ofRows
private theorem box36647_14_gram955_run64_eq : (box36647_14_gram955_run56.bind (run row36647Orientation.signs 8 0x60a56075a08450747083807360724072874280427042504276917451)) = box36647_14_gram955_run64 := by decide +kernel

private def box36647_14_gram955_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram955_run64.bind (run row36647Orientation.signs 6 0x60a56075a084507470838073))).map Grid.toRows)
private def box36647_14_gram955_run72 : Option (Grid 11) := box36647_14_gram955_run72Rows.map Grid.ofRows
private theorem box36647_14_gram955_run72_eq : (box36647_14_gram955_run64.bind (run row36647Orientation.signs 6 0x60a56075a084507470838073)) = box36647_14_gram955_run72 := by decide +kernel

private theorem box36647_14_gram955_run : box36647_14_gram953_right.bind (run row36647Orientation.signs 78 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a4654265216598649564865482549154615450424251) = box36647_14_gram955_run72 :=
  run_from_eq row36647Orientation.signs 8 70 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a4654265216598649564865482549154615450424251 box36647_14_gram955_run0_eq (run_from_eq row36647Orientation.signs 8 62 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a46542652165 box36647_14_gram955_run8_eq (run_from_eq row36647Orientation.signs 8 54 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a961 box36647_14_gram955_run16_eq (run_from_eq row36647Orientation.signs 8 46 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051 box36647_14_gram955_run24_eq (run_from_eq row36647Orientation.signs 8 38 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1 box36647_14_gram955_run32_eq (run_from_eq row36647Orientation.signs 8 30 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a9 box36647_14_gram955_run40_eq (run_from_eq row36647Orientation.signs 8 22 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a97465 box36647_14_gram955_run48_eq (run_from_eq row36647Orientation.signs 8 14 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073 box36647_14_gram955_run56_eq (run_from_eq row36647Orientation.signs 8 6 0x60a56075a08450747083807360724072874280427042504276917451 box36647_14_gram955_run64_eq (box36647_14_gram955_run72_eq)))))))))

def box36647_14_gram955 : Tree 11 := .close 78 0x60a56075a084507470838073607240728742804270425042769174518240712082a940a87465986470838073874280427042769186a982a980a974657165a0849864807387427042769186a982a980a972a5a76574657165986490a1769186a992a67165a0427691a9614051716592a4915490545042a7917691a96176514051502174957195a4654265216598649564865482549154615450424251
private theorem box36647_14_gram955_checked : box36647_14_gram955.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram953_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram955_run (by decide +kernel)

def box36647_14_gram953 : Tree 11 := .split 9 0x5021a2654265716521659564a06261526052 4 5 (108203419743134) box36647_14_gram954 box36647_14_gram955
private theorem box36647_14_gram953_checked : box36647_14_gram953.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram947_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram953_run box36647_14_gram953_left_eq box36647_14_gram953_right_eq box36647_14_gram954_checked box36647_14_gram955_checked

def box36647_14_gram947 : Tree 11 := .split 9 0x905150212165425142a621a6a96495646154 5 6 (65054350993799) box36647_14_gram948 box36647_14_gram953
private theorem box36647_14_gram947_checked : box36647_14_gram947.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram946_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram947_run box36647_14_gram947_left_eq box36647_14_gram947_right_eq box36647_14_gram948_checked box36647_14_gram953_checked

private def box36647_14_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram946_right.bind (run row36647Orientation.signs 5 0x42519051502121a66154))).map Grid.toRows)
private def box36647_14_gram956_run0 : Option (Grid 11) := box36647_14_gram956_run0Rows.map Grid.ofRows
private theorem box36647_14_gram956_run0_eq : (box36647_14_gram946_right.bind (run row36647Orientation.signs 5 0x42519051502121a66154)) = box36647_14_gram956_run0 := by decide +kernel

private theorem box36647_14_gram956_run : box36647_14_gram946_right.bind (run row36647Orientation.signs 5 0x42519051502121a66154) = box36647_14_gram956_run0 :=
  box36647_14_gram956_run0_eq

private def box36647_14_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram956_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram956_left : Option (Grid 11) := box36647_14_gram956_leftRows.map Grid.ofRows
private theorem box36647_14_gram956_left_eq : splitChild? row36647Orientation.signs box36647_14_gram956_run0 0 0 5 6 (65054350993799) false = box36647_14_gram956_left := by decide +kernel

private def box36647_14_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram956_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram956_right : Option (Grid 11) := box36647_14_gram956_rightRows.map Grid.ofRows
private theorem box36647_14_gram956_right_eq : splitChild? row36647Orientation.signs box36647_14_gram956_run0 0 0 5 6 (65054350993799) true = box36647_14_gram956_right := by decide +kernel

private def box36647_14_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram956_left.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram957_run0 : Option (Grid 11) := box36647_14_gram957_run0Rows.map Grid.ofRows
private theorem box36647_14_gram957_run0_eq : (box36647_14_gram956_left.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495a465a2654265a1652165956461546152)) = box36647_14_gram957_run0 := by decide +kernel

private def box36647_14_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run0.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495))).map Grid.toRows)
private def box36647_14_gram957_run8 : Option (Grid 11) := box36647_14_gram957_run8Rows.map Grid.ofRows
private theorem box36647_14_gram957_run8_eq : (box36647_14_gram957_run0.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495)) = box36647_14_gram957_run8 := by decide +kernel

private def box36647_14_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run8.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a47654))).map Grid.toRows)
private def box36647_14_gram957_run16 : Option (Grid 11) := box36647_14_gram957_run16Rows.map Grid.ofRows
private theorem box36647_14_gram957_run16_eq : (box36647_14_gram957_run8.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a47654)) = box36647_14_gram957_run16 := by decide +kernel

private def box36647_14_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run16.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165))).map Grid.toRows)
private def box36647_14_gram957_run24 : Option (Grid 11) := box36647_14_gram957_run24Rows.map Grid.ofRows
private theorem box36647_14_gram957_run24_eq : (box36647_14_gram957_run16.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165)) = box36647_14_gram957_run24 := by decide +kernel

private def box36647_14_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run24.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042))).map Grid.toRows)
private def box36647_14_gram957_run32 : Option (Grid 11) := box36647_14_gram957_run32Rows.map Grid.ofRows
private theorem box36647_14_gram957_run32_eq : (box36647_14_gram957_run24.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042)) = box36647_14_gram957_run32 := by decide +kernel

private def box36647_14_gram957_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run32.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8))).map Grid.toRows)
private def box36647_14_gram957_run40 : Option (Grid 11) := box36647_14_gram957_run40Rows.map Grid.ofRows
private theorem box36647_14_gram957_run40_eq : (box36647_14_gram957_run32.bind (run row36647Orientation.signs 8 0x4287749676947654748287328240823032103172324043a8)) = box36647_14_gram957_run40 := by decide +kernel

private def box36647_14_gram957_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram957_run40.bind (run row36647Orientation.signs 4 0x4287749676947654))).map Grid.toRows)
private def box36647_14_gram957_run48 : Option (Grid 11) := box36647_14_gram957_run48Rows.map Grid.ofRows
private theorem box36647_14_gram957_run48_eq : (box36647_14_gram957_run40.bind (run row36647Orientation.signs 4 0x4287749676947654)) = box36647_14_gram957_run48 := by decide +kernel

private theorem box36647_14_gram957_run : box36647_14_gram956_left.bind (run row36647Orientation.signs 52 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495a465a2654265a1652165956461546152) = box36647_14_gram957_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495a465a2654265a1652165956461546152 box36647_14_gram957_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495 box36647_14_gram957_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a47654 box36647_14_gram957_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165 box36647_14_gram957_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042 box36647_14_gram957_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x4287749676947654748287328240823032103172324043a8 box36647_14_gram957_run40_eq (box36647_14_gram957_run48_eq))))))

def box36647_14_gram957 : Tree 11 := .close 52 0x4287749676947654748287328240823032103172324043a8a3613120807363723270708387427042746571658042769182a980a992a67165986490a17691a9614051632086a4765491547154a06260525042405150217495a465a2654265a1652165956461546152
private theorem box36647_14_gram957_checked : box36647_14_gram957.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram956_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram957_run (by decide +kernel)

private def box36647_14_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram956_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265a1657165216598649564865461546152))).map Grid.toRows)
private def box36647_14_gram958_run0 : Option (Grid 11) := box36647_14_gram958_run0Rows.map Grid.ofRows
private theorem box36647_14_gram958_run0_eq : (box36647_14_gram956_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265a1657165216598649564865461546152)) = box36647_14_gram958_run0 := by decide +kernel

private def box36647_14_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram958_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265))).map Grid.toRows)
private def box36647_14_gram958_run8 : Option (Grid 11) := box36647_14_gram958_run8Rows.map Grid.ofRows
private theorem box36647_14_gram958_run8_eq : (box36647_14_gram958_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265)) = box36647_14_gram958_run8 := by decide +kernel

private def box36647_14_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram958_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a052))).map Grid.toRows)
private def box36647_14_gram958_run16 : Option (Grid 11) := box36647_14_gram958_run16Rows.map Grid.ofRows
private theorem box36647_14_gram958_run16_eq : (box36647_14_gram958_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a052)) = box36647_14_gram958_run16 := by decide +kernel

private def box36647_14_gram958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram958_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165))).map Grid.toRows)
private def box36647_14_gram958_run24 : Option (Grid 11) := box36647_14_gram958_run24Rows.map Grid.ofRows
private theorem box36647_14_gram958_run24_eq : (box36647_14_gram958_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165)) = box36647_14_gram958_run24 := by decide +kernel

private def box36647_14_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram958_run24.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742704274657691))).map Grid.toRows)
private def box36647_14_gram958_run32 : Option (Grid 11) := box36647_14_gram958_run32Rows.map Grid.ofRows
private theorem box36647_14_gram958_run32_eq : (box36647_14_gram958_run24.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742704274657691)) = box36647_14_gram958_run32 := by decide +kernel

private def box36647_14_gram958_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram958_run32.bind (run row36647Orientation.signs 2 0x87323240))).map Grid.toRows)
private def box36647_14_gram958_run40 : Option (Grid 11) := box36647_14_gram958_run40Rows.map Grid.ofRows
private theorem box36647_14_gram958_run40_eq : (box36647_14_gram958_run32.bind (run row36647Orientation.signs 2 0x87323240)) = box36647_14_gram958_run40 := by decide +kernel

private theorem box36647_14_gram958_run : box36647_14_gram956_right.bind (run row36647Orientation.signs 42 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265a1657165216598649564865461546152) = box36647_14_gram958_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265a1657165216598649564865461546152 box36647_14_gram958_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265 box36647_14_gram958_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a052 box36647_14_gram958_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165 box36647_14_gram958_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x87323240431040a8a08480738742704274657691 box36647_14_gram958_run32_eq (box36647_14_gram958_run40_eq)))))

def box36647_14_gram958 : Tree 11 := .close 42 0x87323240431040a8a084807387427042746576918041312082a981a992a672a5a7657165a7917691a9614051925491547154a05250427651405150217495a465a2654265a1657165216598649564865461546152
private theorem box36647_14_gram958_checked : box36647_14_gram958.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram956_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram958_run (by decide +kernel)

def box36647_14_gram956 : Tree 11 := .split 5 0x42519051502121a66154 5 6 (65054350993799) box36647_14_gram957 box36647_14_gram958
private theorem box36647_14_gram956_checked : box36647_14_gram956.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram946_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram956_run box36647_14_gram956_left_eq box36647_14_gram956_right_eq box36647_14_gram957_checked box36647_14_gram958_checked

def box36647_14_gram946 : Tree 11 := .split 3 0x619491549564 4 6 (-188337404563329) box36647_14_gram947 box36647_14_gram956
theorem box36647_14_gram946_checked : box36647_14_gram946.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram945_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram946_run box36647_14_gram946_left_eq box36647_14_gram946_right_eq box36647_14_gram947_checked box36647_14_gram956_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
