module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram205_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a642656194915482a642a661a5a465a2659564))).map Grid.toRows)
private def box36647_12_gram206_run0 : Option (Grid 11) := box36647_12_gram206_run0Rows.map Grid.ofRows
private theorem box36647_12_gram206_run0_eq : (box36647_12_gram205_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a642656194915482a642a661a5a465a2659564)) = box36647_12_gram206_run0 := by decide +kernel

private def box36647_12_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram206_run0.bind (run row36647Orientation.signs 6 0x21a6615221a6615221a64265))).map Grid.toRows)
private def box36647_12_gram206_run8 : Option (Grid 11) := box36647_12_gram206_run8Rows.map Grid.ofRows
private theorem box36647_12_gram206_run8_eq : (box36647_12_gram206_run0.bind (run row36647Orientation.signs 6 0x21a6615221a6615221a64265)) = box36647_12_gram206_run8 := by decide +kernel

private theorem box36647_12_gram206_run : box36647_12_gram205_left.bind (run row36647Orientation.signs 14 0x21a6615221a6615221a642656194915482a642a661a5a465a2659564) = box36647_12_gram206_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x21a6615221a6615221a642656194915482a642a661a5a465a2659564 box36647_12_gram206_run0_eq (box36647_12_gram206_run8_eq)

private def box36647_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram206_run8 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram206_left : Option (Grid 11) := box36647_12_gram206_leftRows.map Grid.ofRows
private theorem box36647_12_gram206_left_eq : splitChild? row36647Orientation.signs box36647_12_gram206_run8 0 0 4 5 (87961694398547) false = box36647_12_gram206_left := by decide +kernel

private def box36647_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram206_run8 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram206_right : Option (Grid 11) := box36647_12_gram206_rightRows.map Grid.ofRows
private theorem box36647_12_gram206_right_eq : splitChild? row36647Orientation.signs box36647_12_gram206_run8 0 0 4 5 (87961694398547) true = box36647_12_gram206_right := by decide +kernel

private def box36647_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram206_left.bind (run row36647Orientation.signs 3 0x425121544251))).map Grid.toRows)
private def box36647_12_gram207_run0 : Option (Grid 11) := box36647_12_gram207_run0Rows.map Grid.ofRows
private theorem box36647_12_gram207_run0_eq : (box36647_12_gram206_left.bind (run row36647Orientation.signs 3 0x425121544251)) = box36647_12_gram207_run0 := by decide +kernel

private theorem box36647_12_gram207_run : box36647_12_gram206_left.bind (run row36647Orientation.signs 3 0x425121544251) = box36647_12_gram207_run0 :=
  box36647_12_gram207_run0_eq

private def box36647_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram207_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram207_left : Option (Grid 11) := box36647_12_gram207_leftRows.map Grid.ofRows
private theorem box36647_12_gram207_left_eq : splitChild? row36647Orientation.signs box36647_12_gram207_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram207_left := by decide +kernel

private def box36647_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram207_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram207_right : Option (Grid 11) := box36647_12_gram207_rightRows.map Grid.ofRows
private theorem box36647_12_gram207_right_eq : splitChild? row36647Orientation.signs box36647_12_gram207_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram207_right := by decide +kernel

private def box36647_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram207_left.bind (run row36647Orientation.signs 8 0x90419154405150212165869495646154))).map Grid.toRows)
private def box36647_12_gram208_run0 : Option (Grid 11) := box36647_12_gram208_run0Rows.map Grid.ofRows
private theorem box36647_12_gram208_run0_eq : (box36647_12_gram207_left.bind (run row36647Orientation.signs 8 0x90419154405150212165869495646154)) = box36647_12_gram208_run0 := by decide +kernel

private theorem box36647_12_gram208_run : box36647_12_gram207_left.bind (run row36647Orientation.signs 8 0x90419154405150212165869495646154) = box36647_12_gram208_run0 :=
  box36647_12_gram208_run0_eq

private def box36647_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram208_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram208_left : Option (Grid 11) := box36647_12_gram208_leftRows.map Grid.ofRows
private theorem box36647_12_gram208_left_eq : splitChild? row36647Orientation.signs box36647_12_gram208_run0 0 0 5 6 (63107408756382) false = box36647_12_gram208_left := by decide +kernel

private def box36647_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram208_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram208_right : Option (Grid 11) := box36647_12_gram208_rightRows.map Grid.ofRows
private theorem box36647_12_gram208_right_eq : splitChild? row36647Orientation.signs box36647_12_gram208_run0 0 0 5 6 (63107408756382) true = box36647_12_gram208_right := by decide +kernel

private def box36647_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram208_left.bind (run row36647Orientation.signs 8 0x986486a4a964925450217495a465a2654265216595646154))).map Grid.toRows)
private def box36647_12_gram209_run0 : Option (Grid 11) := box36647_12_gram209_run0Rows.map Grid.ofRows
private theorem box36647_12_gram209_run0_eq : (box36647_12_gram208_left.bind (run row36647Orientation.signs 8 0x986486a4a964925450217495a465a2654265216595646154)) = box36647_12_gram209_run0 := by decide +kernel

private def box36647_12_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram209_run0.bind (run row36647Orientation.signs 4 0x986486a4a9649254))).map Grid.toRows)
private def box36647_12_gram209_run8 : Option (Grid 11) := box36647_12_gram209_run8Rows.map Grid.ofRows
private theorem box36647_12_gram209_run8_eq : (box36647_12_gram209_run0.bind (run row36647Orientation.signs 4 0x986486a4a9649254)) = box36647_12_gram209_run8 := by decide +kernel

private theorem box36647_12_gram209_run : box36647_12_gram208_left.bind (run row36647Orientation.signs 12 0x986486a4a964925450217495a465a2654265216595646154) = box36647_12_gram209_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x986486a4a964925450217495a465a2654265216595646154 box36647_12_gram209_run0_eq (box36647_12_gram209_run8_eq)

private def box36647_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram209_run8 0 0 4 5 (81748122988006) false).map Grid.toRows)
private def box36647_12_gram209_left : Option (Grid 11) := box36647_12_gram209_leftRows.map Grid.ofRows
private theorem box36647_12_gram209_left_eq : splitChild? row36647Orientation.signs box36647_12_gram209_run8 0 0 4 5 (81748122988006) false = box36647_12_gram209_left := by decide +kernel

private def box36647_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram209_run8 0 0 4 5 (81748122988006) true).map Grid.toRows)
private def box36647_12_gram209_right : Option (Grid 11) := box36647_12_gram209_rightRows.map Grid.ofRows
private theorem box36647_12_gram209_right_eq : splitChild? row36647Orientation.signs box36647_12_gram209_run8 0 0 4 5 (81748122988006) true = box36647_12_gram209_right := by decide +kernel

private def box36647_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram209_left.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a0626052504242514051))).map Grid.toRows)
private def box36647_12_gram210_run0 : Option (Grid 11) := box36647_12_gram210_run0Rows.map Grid.ofRows
private theorem box36647_12_gram210_run0_eq : (box36647_12_gram209_left.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a0626052504242514051)) = box36647_12_gram210_run0 := by decide +kernel

private def box36647_12_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram210_run0.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254))).map Grid.toRows)
private def box36647_12_gram210_run8 : Option (Grid 11) := box36647_12_gram210_run8Rows.map Grid.ofRows
private theorem box36647_12_gram210_run8_eq : (box36647_12_gram210_run0.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254)) = box36647_12_gram210_run8 := by decide +kernel

private def box36647_12_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram210_run8.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a14051))).map Grid.toRows)
private def box36647_12_gram210_run16 : Option (Grid 11) := box36647_12_gram210_run16Rows.map Grid.ofRows
private theorem box36647_12_gram210_run16_eq : (box36647_12_gram210_run8.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964925472547492a0626052504290a14051)) = box36647_12_gram210_run16 := by decide +kernel

private def box36647_12_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram210_run16.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964))).map Grid.toRows)
private def box36647_12_gram210_run24 : Option (Grid 11) := box36647_12_gram210_run24Rows.map Grid.ofRows
private theorem box36647_12_gram210_run24_eq : (box36647_12_gram210_run16.bind (run row36647Orientation.signs 8 0x72107154705470837492874282a980a9a964)) = box36647_12_gram210_run24 := by decide +kernel

private def box36647_12_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram210_run24.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_12_gram210_run32 : Option (Grid 11) := box36647_12_gram210_run32Rows.map Grid.ofRows
private theorem box36647_12_gram210_run32_eq : (box36647_12_gram210_run24.bind (run row36647Orientation.signs 1 0x7210)) = box36647_12_gram210_run32 := by decide +kernel

private theorem box36647_12_gram210_run : box36647_12_gram209_left.bind (run row36647Orientation.signs 33 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a0626052504242514051) = box36647_12_gram210_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a0626052504242514051 box36647_12_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254 box36647_12_gram210_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x72107154705470837492874282a980a9a964925472547492a0626052504290a14051 box36647_12_gram210_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x72107154705470837492874282a980a9a964 box36647_12_gram210_run24_eq (box36647_12_gram210_run32_eq))))

def box36647_12_gram210 : Tree 11 := .close 33 0x72107154705470837492874282a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a0626052504242514051
private theorem box36647_12_gram210_checked : box36647_12_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram209_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram210_run (by decide +kernel)

private def box36647_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram209_right.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564925491546154a0626052504242514051))).map Grid.toRows)
private def box36647_12_gram211_run0 : Option (Grid 11) := box36647_12_gram211_run0Rows.map Grid.ofRows
private theorem box36647_12_gram211_run0_eq : (box36647_12_gram209_right.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564925491546154a0626052504242514051)) = box36647_12_gram211_run0 := by decide +kernel

private def box36647_12_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram211_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564))).map Grid.toRows)
private def box36647_12_gram211_run8 : Option (Grid 11) := box36647_12_gram211_run8Rows.map Grid.ofRows
private theorem box36647_12_gram211_run8_eq : (box36647_12_gram211_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564)) = box36647_12_gram211_run8 := by decide +kernel

private def box36647_12_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram211_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a06260525042))).map Grid.toRows)
private def box36647_12_gram211_run16 : Option (Grid 11) := box36647_12_gram211_run16Rows.map Grid.ofRows
private theorem box36647_12_gram211_run16_eq : (box36647_12_gram211_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a06260525042)) = box36647_12_gram211_run16 := by decide +kernel

private def box36647_12_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram211_run16.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a9))).map Grid.toRows)
private def box36647_12_gram211_run24 : Option (Grid 11) := box36647_12_gram211_run24Rows.map Grid.ofRows
private theorem box36647_12_gram211_run24_eq : (box36647_12_gram211_run16.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a9)) = box36647_12_gram211_run24 := by decide +kernel

private def box36647_12_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram211_run24.bind (run row36647Orientation.signs 2 0x21707120))).map Grid.toRows)
private def box36647_12_gram211_run32 : Option (Grid 11) := box36647_12_gram211_run32Rows.map Grid.ofRows
private theorem box36647_12_gram211_run32_eq : (box36647_12_gram211_run24.bind (run row36647Orientation.signs 2 0x21707120)) = box36647_12_gram211_run32 := by decide +kernel

private theorem box36647_12_gram211_run : box36647_12_gram209_right.bind (run row36647Orientation.signs 34 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564925491546154a0626052504242514051) = box36647_12_gram211_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564925491546154a0626052504242514051 box36647_12_gram211_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564 box36647_12_gram211_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x21707120721071547054708374928742405182a980a9a964925472547492a06260525042 box36647_12_gram211_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x21707120721071547054708374928742405182a9 box36647_12_gram211_run24_eq (box36647_12_gram211_run32_eq))))

def box36647_12_gram211 : Tree 11 := .close 34 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a16521659564925491546154a0626052504242514051
private theorem box36647_12_gram211_checked : box36647_12_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram209_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram211_run (by decide +kernel)

def box36647_12_gram209 : Tree 11 := .split 12 0x986486a4a964925450217495a465a2654265216595646154 4 5 (81748122988006) box36647_12_gram210 box36647_12_gram211
private theorem box36647_12_gram209_checked : box36647_12_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram208_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram209_run box36647_12_gram209_left_eq box36647_12_gram209_right_eq box36647_12_gram210_checked box36647_12_gram211_checked

private def box36647_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram208_right.bind (run row36647Orientation.signs 8 0x986486a4a964915450217495a465a26521659564))).map Grid.toRows)
private def box36647_12_gram212_run0 : Option (Grid 11) := box36647_12_gram212_run0Rows.map Grid.ofRows
private theorem box36647_12_gram212_run0_eq : (box36647_12_gram208_right.bind (run row36647Orientation.signs 8 0x986486a4a964915450217495a465a26521659564)) = box36647_12_gram212_run0 := by decide +kernel

private def box36647_12_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram212_run0.bind (run row36647Orientation.signs 2 0x986486a4))).map Grid.toRows)
private def box36647_12_gram212_run8 : Option (Grid 11) := box36647_12_gram212_run8Rows.map Grid.ofRows
private theorem box36647_12_gram212_run8_eq : (box36647_12_gram212_run0.bind (run row36647Orientation.signs 2 0x986486a4)) = box36647_12_gram212_run8 := by decide +kernel

private theorem box36647_12_gram212_run : box36647_12_gram208_right.bind (run row36647Orientation.signs 10 0x986486a4a964915450217495a465a26521659564) = box36647_12_gram212_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986486a4a964915450217495a465a26521659564 box36647_12_gram212_run0_eq (box36647_12_gram212_run8_eq)

private def box36647_12_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram212_run8 0 0 5 6 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram212_left : Option (Grid 11) := box36647_12_gram212_leftRows.map Grid.ofRows
private theorem box36647_12_gram212_left_eq : splitChild? row36647Orientation.signs box36647_12_gram212_run8 0 0 5 6 (69320980166923) false = box36647_12_gram212_left := by decide +kernel

private def box36647_12_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram212_run8 0 0 5 6 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram212_right : Option (Grid 11) := box36647_12_gram212_rightRows.map Grid.ofRows
private theorem box36647_12_gram212_right_eq : splitChild? row36647Orientation.signs box36647_12_gram212_run8 0 0 5 6 (69320980166923) true = box36647_12_gram212_right := by decide +kernel

private def box36647_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram212_left.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a2654265a165216595646154a06261526052))).map Grid.toRows)
private def box36647_12_gram213_run0 : Option (Grid 11) := box36647_12_gram213_run0Rows.map Grid.ofRows
private theorem box36647_12_gram213_run0_eq : (box36647_12_gram212_left.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a2654265a165216595646154a06261526052)) = box36647_12_gram213_run0 := by decide +kernel

private def box36647_12_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run0.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a265))).map Grid.toRows)
private def box36647_12_gram213_run8 : Option (Grid 11) := box36647_12_gram213_run8Rows.map Grid.ofRows
private theorem box36647_12_gram213_run8_eq : (box36647_12_gram213_run0.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a265)) = box36647_12_gram213_run8 := by decide +kernel

private def box36647_12_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run8.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a06260525042))).map Grid.toRows)
private def box36647_12_gram213_run16 : Option (Grid 11) := box36647_12_gram213_run16Rows.map Grid.ofRows
private theorem box36647_12_gram213_run16_eq : (box36647_12_gram213_run8.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a06260525042)) = box36647_12_gram213_run16 := by decide +kernel

private def box36647_12_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run16.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a9))).map Grid.toRows)
private def box36647_12_gram213_run24 : Option (Grid 11) := box36647_12_gram213_run24Rows.map Grid.ofRows
private theorem box36647_12_gram213_run24_eq : (box36647_12_gram213_run16.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a9)) = box36647_12_gram213_run24 := by decide +kernel

private def box36647_12_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run24.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492))).map Grid.toRows)
private def box36647_12_gram213_run32 : Option (Grid 11) := box36647_12_gram213_run32Rows.map Grid.ofRows
private theorem box36647_12_gram213_run32_eq : (box36647_12_gram213_run24.bind (run row36647Orientation.signs 8 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492)) = box36647_12_gram213_run32 := by decide +kernel

private def box36647_12_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run32.bind (run row36647Orientation.signs 8 0x6075706576945074708374926072874276917651745140517120))).map Grid.toRows)
private def box36647_12_gram213_run40 : Option (Grid 11) := box36647_12_gram213_run40Rows.map Grid.ofRows
private theorem box36647_12_gram213_run40_eq : (box36647_12_gram213_run32.bind (run row36647Orientation.signs 8 0x6075706576945074708374926072874276917651745140517120)) = box36647_12_gram213_run40 := by decide +kernel

private def box36647_12_gram213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram213_run40.bind (run row36647Orientation.signs 5 0x60757065769450747083))).map Grid.toRows)
private def box36647_12_gram213_run48 : Option (Grid 11) := box36647_12_gram213_run48Rows.map Grid.ofRows
private theorem box36647_12_gram213_run48_eq : (box36647_12_gram213_run40.bind (run row36647Orientation.signs 5 0x60757065769450747083)) = box36647_12_gram213_run48 := by decide +kernel

private theorem box36647_12_gram213_run : box36647_12_gram212_left.bind (run row36647Orientation.signs 53 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a2654265a165216595646154a06261526052) = box36647_12_gram213_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a2654265a165216595646154a06261526052 box36647_12_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a265 box36647_12_gram213_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a06260525042 box36647_12_gram213_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a9 box36647_12_gram213_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492 box36647_12_gram213_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x6075706576945074708374926072874276917651745140517120 box36647_12_gram213_run40_eq (box36647_12_gram213_run48_eq))))))

def box36647_12_gram213 : Tree 11 := .close 53 0x607570657694507470837492607287427691765174514051712082a980a9986472547154705470837492a0626052874290a15061405182a980a986a4a964925472549154a0626052504290a1a9614051a02150217495a465a2654265a165216595646154a06261526052
private theorem box36647_12_gram213_checked : box36647_12_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram212_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram213_run (by decide +kernel)

private def box36647_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram212_right.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a16571652165956476546154a06261526052))).map Grid.toRows)
private def box36647_12_gram214_run0 : Option (Grid 11) := box36647_12_gram214_run0Rows.map Grid.ofRows
private theorem box36647_12_gram214_run0_eq : (box36647_12_gram212_right.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a16571652165956476546154a06261526052)) = box36647_12_gram214_run0 := by decide +kernel

private def box36647_12_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram214_run0.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a165))).map Grid.toRows)
private def box36647_12_gram214_run8 : Option (Grid 11) := box36647_12_gram214_run8Rows.map Grid.ofRows
private theorem box36647_12_gram214_run8_eq : (box36647_12_gram214_run0.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a165)) = box36647_12_gram214_run8 := by decide +kernel

private def box36647_12_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram214_run8.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a961))).map Grid.toRows)
private def box36647_12_gram214_run16 : Option (Grid 11) := box36647_12_gram214_run16Rows.map Grid.ofRows
private theorem box36647_12_gram214_run16_eq : (box36647_12_gram214_run8.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a961)) = box36647_12_gram214_run16 := by decide +kernel

private def box36647_12_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram214_run16.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254))).map Grid.toRows)
private def box36647_12_gram214_run24 : Option (Grid 11) := box36647_12_gram214_run24Rows.map Grid.ofRows
private theorem box36647_12_gram214_run24_eq : (box36647_12_gram214_run16.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254)) = box36647_12_gram214_run24 := by decide +kernel

private def box36647_12_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram214_run24.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a765716570657083))).map Grid.toRows)
private def box36647_12_gram214_run32 : Option (Grid 11) := box36647_12_gram214_run32Rows.map Grid.ofRows
private theorem box36647_12_gram214_run32_eq : (box36647_12_gram214_run24.bind (run row36647Orientation.signs 8 0x6075706576947083749280726072874274517021712072a5a765716570657083)) = box36647_12_gram214_run32 := by decide +kernel

private def box36647_12_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram214_run32.bind (run row36647Orientation.signs 8 0x60757065769470837492807260728742))).map Grid.toRows)
private def box36647_12_gram214_run40 : Option (Grid 11) := box36647_12_gram214_run40Rows.map Grid.ofRows
private theorem box36647_12_gram214_run40_eq : (box36647_12_gram214_run32.bind (run row36647Orientation.signs 8 0x60757065769470837492807260728742)) = box36647_12_gram214_run40 := by decide +kernel

private theorem box36647_12_gram214_run : box36647_12_gram212_right.bind (run row36647Orientation.signs 48 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a16571652165956476546154a06261526052) = box36647_12_gram214_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a16571652165956476546154a06261526052 box36647_12_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a165 box36647_12_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a961 box36647_12_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254 box36647_12_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x6075706576947083749280726072874274517021712072a5a765716570657083 box36647_12_gram214_run32_eq (box36647_12_gram214_run40_eq)))))

def box36647_12_gram214 : Tree 11 := .close 48 0x6075706576947083749280726072874274517021712072a5a7657165706570838742a7917691a96182a980a9a9649254725491547154a0626052504290a1a9614051a021502142a67495a465a265a16571652165956476546154a06261526052
private theorem box36647_12_gram214_checked : box36647_12_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram212_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram214_run (by decide +kernel)

def box36647_12_gram212 : Tree 11 := .split 10 0x986486a4a964915450217495a465a26521659564 5 6 (69320980166923) box36647_12_gram213 box36647_12_gram214
private theorem box36647_12_gram212_checked : box36647_12_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram208_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram212_run box36647_12_gram212_left_eq box36647_12_gram212_right_eq box36647_12_gram213_checked box36647_12_gram214_checked

def box36647_12_gram208 : Tree 11 := .split 8 0x90419154405150212165869495646154 5 6 (63107408756382) box36647_12_gram209 box36647_12_gram212
private theorem box36647_12_gram208_checked : box36647_12_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram207_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram208_run box36647_12_gram208_left_eq box36647_12_gram208_right_eq box36647_12_gram209_checked box36647_12_gram212_checked

private def box36647_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram207_right.bind (run row36647Orientation.signs 2 0x42659864))).map Grid.toRows)
private def box36647_12_gram215_run0 : Option (Grid 11) := box36647_12_gram215_run0Rows.map Grid.ofRows
private theorem box36647_12_gram215_run0_eq : (box36647_12_gram207_right.bind (run row36647Orientation.signs 2 0x42659864)) = box36647_12_gram215_run0 := by decide +kernel

private theorem box36647_12_gram215_run : box36647_12_gram207_right.bind (run row36647Orientation.signs 2 0x42659864) = box36647_12_gram215_run0 :=
  box36647_12_gram215_run0_eq

private def box36647_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram215_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram215_left : Option (Grid 11) := box36647_12_gram215_leftRows.map Grid.ofRows
private theorem box36647_12_gram215_left_eq : splitChild? row36647Orientation.signs box36647_12_gram215_run0 0 0 5 6 (63107408756382) false = box36647_12_gram215_left := by decide +kernel

private def box36647_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram215_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram215_right : Option (Grid 11) := box36647_12_gram215_rightRows.map Grid.ofRows
private theorem box36647_12_gram215_right_eq : splitChild? row36647Orientation.signs box36647_12_gram215_run0 0 0 5 6 (63107408756382) true = box36647_12_gram215_right := by decide +kernel

private def box36647_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram215_left.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a1904182a9a964925472549154a0626052405150217495a465a2654265216595646154))).map Grid.toRows)
private def box36647_12_gram216_run0 : Option (Grid 11) := box36647_12_gram216_run0Rows.map Grid.ofRows
private theorem box36647_12_gram216_run0_eq : (box36647_12_gram215_left.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a1904182a9a964925472549154a0626052405150217495a465a2654265216595646154)) = box36647_12_gram216_run0 := by decide +kernel

private def box36647_12_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram216_run0.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a1904182a9a964925472549154a06260524051))).map Grid.toRows)
private def box36647_12_gram216_run8 : Option (Grid 11) := box36647_12_gram216_run8Rows.map Grid.ofRows
private theorem box36647_12_gram216_run8_eq : (box36647_12_gram216_run0.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a1904182a9a964925472549154a06260524051)) = box36647_12_gram216_run8 := by decide +kernel

private def box36647_12_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram216_run8.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a19041))).map Grid.toRows)
private def box36647_12_gram216_run16 : Option (Grid 11) := box36647_12_gram216_run16Rows.map Grid.ofRows
private theorem box36647_12_gram216_run16_eq : (box36647_12_gram216_run8.bind (run row36647Orientation.signs 8 0x407550747083874282a980a97492984290a19041)) = box36647_12_gram216_run16 := by decide +kernel

private def box36647_12_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram216_run16.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_12_gram216_run24 : Option (Grid 11) := box36647_12_gram216_run24Rows.map Grid.ofRows
private theorem box36647_12_gram216_run24_eq : (box36647_12_gram216_run16.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_12_gram216_run24 := by decide +kernel

private theorem box36647_12_gram216_run : box36647_12_gram215_left.bind (run row36647Orientation.signs 26 0x407550747083874282a980a97492984290a1904182a9a964925472549154a0626052405150217495a465a2654265216595646154) = box36647_12_gram216_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x407550747083874282a980a97492984290a1904182a9a964925472549154a0626052405150217495a465a2654265216595646154 box36647_12_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x407550747083874282a980a97492984290a1904182a9a964925472549154a06260524051 box36647_12_gram216_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x407550747083874282a980a97492984290a19041 box36647_12_gram216_run16_eq (box36647_12_gram216_run24_eq)))

def box36647_12_gram216 : Tree 11 := .close 26 0x407550747083874282a980a97492984290a1904182a9a964925472549154a0626052405150217495a465a2654265216595646154
private theorem box36647_12_gram216_checked : box36647_12_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram215_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram216_run (by decide +kernel)

private def box36647_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram215_right.bind (run row36647Orientation.signs 3 0x546242515462))).map Grid.toRows)
private def box36647_12_gram217_run0 : Option (Grid 11) := box36647_12_gram217_run0Rows.map Grid.ofRows
private theorem box36647_12_gram217_run0_eq : (box36647_12_gram215_right.bind (run row36647Orientation.signs 3 0x546242515462)) = box36647_12_gram217_run0 := by decide +kernel

private theorem box36647_12_gram217_run : box36647_12_gram215_right.bind (run row36647Orientation.signs 3 0x546242515462) = box36647_12_gram217_run0 :=
  box36647_12_gram217_run0_eq

def box36647_12_gram217 : Tree 11 := .close 3 0x546242515462
private theorem box36647_12_gram217_checked : box36647_12_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram215_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram217_run (by decide +kernel)

def box36647_12_gram215 : Tree 11 := .split 2 0x42659864 5 6 (63107408756382) box36647_12_gram216 box36647_12_gram217
private theorem box36647_12_gram215_checked : box36647_12_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram207_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram215_run box36647_12_gram215_left_eq box36647_12_gram215_right_eq box36647_12_gram216_checked box36647_12_gram217_checked

def box36647_12_gram207 : Tree 11 := .split 3 0x425121544251 4 6 (-187378836967209) box36647_12_gram208 box36647_12_gram215
private theorem box36647_12_gram207_checked : box36647_12_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram206_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram207_run box36647_12_gram207_left_eq box36647_12_gram207_right_eq box36647_12_gram208_checked box36647_12_gram215_checked

private def box36647_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram206_right.bind (run row36647Orientation.signs 7 0x9051915450424251502121544251))).map Grid.toRows)
private def box36647_12_gram218_run0 : Option (Grid 11) := box36647_12_gram218_run0Rows.map Grid.ofRows
private theorem box36647_12_gram218_run0_eq : (box36647_12_gram206_right.bind (run row36647Orientation.signs 7 0x9051915450424251502121544251)) = box36647_12_gram218_run0 := by decide +kernel

private theorem box36647_12_gram218_run : box36647_12_gram206_right.bind (run row36647Orientation.signs 7 0x9051915450424251502121544251) = box36647_12_gram218_run0 :=
  box36647_12_gram218_run0_eq

private def box36647_12_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram218_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram218_left : Option (Grid 11) := box36647_12_gram218_leftRows.map Grid.ofRows
private theorem box36647_12_gram218_left_eq : splitChild? row36647Orientation.signs box36647_12_gram218_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram218_left := by decide +kernel

private def box36647_12_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram218_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram218_right : Option (Grid 11) := box36647_12_gram218_rightRows.map Grid.ofRows
private theorem box36647_12_gram218_right_eq : splitChild? row36647Orientation.signs box36647_12_gram218_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram218_right := by decide +kernel

private def box36647_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram218_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram219_run0 : Option (Grid 11) := box36647_12_gram219_run0Rows.map Grid.ofRows
private theorem box36647_12_gram219_run0_eq : (box36647_12_gram218_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram219_run0 := by decide +kernel

private theorem box36647_12_gram219_run : box36647_12_gram218_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram219_run0 :=
  box36647_12_gram219_run0_eq

private def box36647_12_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram219_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram219_left : Option (Grid 11) := box36647_12_gram219_leftRows.map Grid.ofRows
private theorem box36647_12_gram219_left_eq : splitChild? row36647Orientation.signs box36647_12_gram219_run0 0 0 5 6 (63107408756382) false = box36647_12_gram219_left := by decide +kernel

private def box36647_12_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram219_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram219_right : Option (Grid 11) := box36647_12_gram219_rightRows.map Grid.ofRows
private theorem box36647_12_gram219_right_eq : splitChild? row36647Orientation.signs box36647_12_gram219_run0 0 0 5 6 (63107408756382) true = box36647_12_gram219_right := by decide +kernel

private def box36647_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram219_left.bind (run row36647Orientation.signs 8 0x986482a686a4a9645021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_12_gram220_run0 : Option (Grid 11) := box36647_12_gram220_run0Rows.map Grid.ofRows
private theorem box36647_12_gram220_run0_eq : (box36647_12_gram219_left.bind (run row36647Orientation.signs 8 0x986482a686a4a9645021a465a26542652165956461546152)) = box36647_12_gram220_run0 := by decide +kernel

private def box36647_12_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram220_run0.bind (run row36647Orientation.signs 4 0x986482a686a4a964))).map Grid.toRows)
private def box36647_12_gram220_run8 : Option (Grid 11) := box36647_12_gram220_run8Rows.map Grid.ofRows
private theorem box36647_12_gram220_run8_eq : (box36647_12_gram220_run0.bind (run row36647Orientation.signs 4 0x986482a686a4a964)) = box36647_12_gram220_run8 := by decide +kernel

private theorem box36647_12_gram220_run : box36647_12_gram219_left.bind (run row36647Orientation.signs 12 0x986482a686a4a9645021a465a26542652165956461546152) = box36647_12_gram220_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x986482a686a4a9645021a465a26542652165956461546152 box36647_12_gram220_run0_eq (box36647_12_gram220_run8_eq)

private def box36647_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram220_run8 0 0 4 5 (94175265809088) false).map Grid.toRows)
private def box36647_12_gram220_left : Option (Grid 11) := box36647_12_gram220_leftRows.map Grid.ofRows
private theorem box36647_12_gram220_left_eq : splitChild? row36647Orientation.signs box36647_12_gram220_run8 0 0 4 5 (94175265809088) false = box36647_12_gram220_left := by decide +kernel

private def box36647_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram220_run8 0 0 4 5 (94175265809088) true).map Grid.toRows)
private def box36647_12_gram220_right : Option (Grid 11) := box36647_12_gram220_rightRows.map Grid.ofRows
private theorem box36647_12_gram220_right_eq : splitChild? row36647Orientation.signs box36647_12_gram220_run8 0 0 4 5 (94175265809088) true = box36647_12_gram220_right := by decide +kernel

private def box36647_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram220_left.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564925491546154a0626052504242514051))).map Grid.toRows)
private def box36647_12_gram221_run0 : Option (Grid 11) := box36647_12_gram221_run0Rows.map Grid.ofRows
private theorem box36647_12_gram221_run0_eq : (box36647_12_gram220_left.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564925491546154a0626052504242514051)) = box36647_12_gram221_run0 := by decide +kernel

private def box36647_12_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run0.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564))).map Grid.toRows)
private def box36647_12_gram221_run8 : Option (Grid 11) := box36647_12_gram221_run8Rows.map Grid.ofRows
private theorem box36647_12_gram221_run8_eq : (box36647_12_gram221_run0.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564)) = box36647_12_gram221_run8 := by decide +kernel

private def box36647_12_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run8.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051))).map Grid.toRows)
private def box36647_12_gram221_run16 : Option (Grid 11) := box36647_12_gram221_run16Rows.map Grid.ofRows
private theorem box36647_12_gram221_run16_eq : (box36647_12_gram221_run8.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051)) = box36647_12_gram221_run16 := by decide +kernel

private def box36647_12_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run16.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073))).map Grid.toRows)
private def box36647_12_gram221_run24 : Option (Grid 11) := box36647_12_gram221_run24Rows.map Grid.ofRows
private theorem box36647_12_gram221_run24_eq : (box36647_12_gram221_run16.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073)) = box36647_12_gram221_run24 := by decide +kernel

private def box36647_12_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run24.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a14051))).map Grid.toRows)
private def box36647_12_gram221_run32 : Option (Grid 11) := box36647_12_gram221_run32Rows.map Grid.ofRows
private theorem box36647_12_gram221_run32_eq : (box36647_12_gram221_run24.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a14051)) = box36647_12_gram221_run32 := by decide +kernel

private def box36647_12_gram221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run32.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a0849864))).map Grid.toRows)
private def box36647_12_gram221_run40 : Option (Grid 11) := box36647_12_gram221_run40Rows.map Grid.ofRows
private theorem box36647_12_gram221_run40_eq : (box36647_12_gram221_run32.bind (run row36647Orientation.signs 8 0x40757465769450747083407287427451712082a980a9a0849864)) = box36647_12_gram221_run40 := by decide +kernel

private def box36647_12_gram221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram221_run40.bind (run row36647Orientation.signs 5 0x40757465769450747083))).map Grid.toRows)
private def box36647_12_gram221_run48 : Option (Grid 11) := box36647_12_gram221_run48Rows.map Grid.ofRows
private theorem box36647_12_gram221_run48_eq : (box36647_12_gram221_run40.bind (run row36647Orientation.signs 5 0x40757465769450747083)) = box36647_12_gram221_run48 := by decide +kernel

private theorem box36647_12_gram221_run : box36647_12_gram220_left.bind (run row36647Orientation.signs 53 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564925491546154a0626052504242514051) = box36647_12_gram221_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564925491546154a0626052504242514051 box36647_12_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564 box36647_12_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051 box36647_12_gram221_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073 box36647_12_gram221_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a14051 box36647_12_gram221_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x40757465769450747083407287427451712082a980a9a0849864 box36647_12_gram221_run40_eq (box36647_12_gram221_run48_eq))))))

def box36647_12_gram221 : Tree 11 := .close 53 0x40757465769450747083407287427451712082a980a9a084986470547083807374928742704290a1405182a980a986a4a084a964925491548073a062605287427042504290a1a9614051502182a97495a4654265a16521659564925491546154a0626052504242514051
private theorem box36647_12_gram221_checked : box36647_12_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram221_run (by decide +kernel)

private def box36647_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram220_right.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a1652165956491546154a052504242514051))).map Grid.toRows)
private def box36647_12_gram222_run0 : Option (Grid 11) := box36647_12_gram222_run0Rows.map Grid.ofRows
private theorem box36647_12_gram222_run0_eq : (box36647_12_gram220_right.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a1652165956491546154a052504242514051)) = box36647_12_gram222_run0 := by decide +kernel

private def box36647_12_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram222_run0.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a165))).map Grid.toRows)
private def box36647_12_gram222_run8 : Option (Grid 11) := box36647_12_gram222_run8Rows.map Grid.ofRows
private theorem box36647_12_gram222_run8_eq : (box36647_12_gram222_run0.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a165)) = box36647_12_gram222_run8 := by decide +kernel

private def box36647_12_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram222_run8.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a0626052874270425042))).map Grid.toRows)
private def box36647_12_gram222_run16 : Option (Grid 11) := box36647_12_gram222_run16Rows.map Grid.ofRows
private theorem box36647_12_gram222_run16_eq : (box36647_12_gram222_run8.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9a08492548073a0626052874270425042)) = box36647_12_gram222_run16 := by decide +kernel

private def box36647_12_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram222_run16.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9))).map Grid.toRows)
private def box36647_12_gram222_run24 : Option (Grid 11) := box36647_12_gram222_run24Rows.map Grid.ofRows
private theorem box36647_12_gram222_run24_eq : (box36647_12_gram222_run16.bind (run row36647Orientation.signs 8 0x742040a87083807387428042405182a980a9)) = box36647_12_gram222_run24 := by decide +kernel

private def box36647_12_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram222_run24.bind (run row36647Orientation.signs 1 0x7420))).map Grid.toRows)
private def box36647_12_gram222_run32 : Option (Grid 11) := box36647_12_gram222_run32Rows.map Grid.ofRows
private theorem box36647_12_gram222_run32_eq : (box36647_12_gram222_run24.bind (run row36647Orientation.signs 1 0x7420)) = box36647_12_gram222_run32 := by decide +kernel

private theorem box36647_12_gram222_run : box36647_12_gram220_right.bind (run row36647Orientation.signs 33 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a1652165956491546154a052504242514051) = box36647_12_gram222_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a1652165956491546154a052504242514051 box36647_12_gram222_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a165 box36647_12_gram222_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x742040a87083807387428042405182a980a9a08492548073a0626052874270425042 box36647_12_gram222_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x742040a87083807387428042405182a980a9 box36647_12_gram222_run24_eq (box36647_12_gram222_run32_eq))))

def box36647_12_gram222 : Tree 11 := .close 33 0x742040a87083807387428042405182a980a9a08492548073a062605287427042504290a1a961405150217495a4654265a1652165956491546154a052504242514051
private theorem box36647_12_gram222_checked : box36647_12_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram220_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram222_run (by decide +kernel)

def box36647_12_gram220 : Tree 11 := .split 12 0x986482a686a4a9645021a465a26542652165956461546152 4 5 (94175265809088) box36647_12_gram221 box36647_12_gram222
private theorem box36647_12_gram220_checked : box36647_12_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram220_run box36647_12_gram220_left_eq box36647_12_gram220_right_eq box36647_12_gram221_checked box36647_12_gram222_checked

private def box36647_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram219_right.bind (run row36647Orientation.signs 8 0x72a5a7657691a76182a992a6716598647691a96186a476549154715450217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_12_gram223_run0 : Option (Grid 11) := box36647_12_gram223_run0Rows.map Grid.ofRows
private theorem box36647_12_gram223_run0_eq : (box36647_12_gram219_right.bind (run row36647Orientation.signs 8 0x72a5a7657691a76182a992a6716598647691a96186a476549154715450217495a465a26542652165956461546152)) = box36647_12_gram223_run0 := by decide +kernel

private def box36647_12_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram223_run0.bind (run row36647Orientation.signs 8 0x72a5a7657691a76182a992a6716598647691a96186a47654915471545021))).map Grid.toRows)
private def box36647_12_gram223_run8 : Option (Grid 11) := box36647_12_gram223_run8Rows.map Grid.ofRows
private theorem box36647_12_gram223_run8_eq : (box36647_12_gram223_run0.bind (run row36647Orientation.signs 8 0x72a5a7657691a76182a992a6716598647691a96186a47654915471545021)) = box36647_12_gram223_run8 := by decide +kernel

private def box36647_12_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram223_run8.bind (run row36647Orientation.signs 7 0x72a5a7657691a76182a992a67165))).map Grid.toRows)
private def box36647_12_gram223_run16 : Option (Grid 11) := box36647_12_gram223_run16Rows.map Grid.ofRows
private theorem box36647_12_gram223_run16_eq : (box36647_12_gram223_run8.bind (run row36647Orientation.signs 7 0x72a5a7657691a76182a992a67165)) = box36647_12_gram223_run16 := by decide +kernel

private theorem box36647_12_gram223_run : box36647_12_gram219_right.bind (run row36647Orientation.signs 23 0x72a5a7657691a76182a992a6716598647691a96186a476549154715450217495a465a26542652165956461546152) = box36647_12_gram223_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72a5a7657691a76182a992a6716598647691a96186a476549154715450217495a465a26542652165956461546152 box36647_12_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72a5a7657691a76182a992a6716598647691a96186a47654915471545021 box36647_12_gram223_run8_eq (box36647_12_gram223_run16_eq))

private def box36647_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram223_run16 0 0 4 5 (94175265809088) false).map Grid.toRows)
private def box36647_12_gram223_left : Option (Grid 11) := box36647_12_gram223_leftRows.map Grid.ofRows
private theorem box36647_12_gram223_left_eq : splitChild? row36647Orientation.signs box36647_12_gram223_run16 0 0 4 5 (94175265809088) false = box36647_12_gram223_left := by decide +kernel

private def box36647_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram223_run16 0 0 4 5 (94175265809088) true).map Grid.toRows)
private def box36647_12_gram223_right : Option (Grid 11) := box36647_12_gram223_rightRows.map Grid.ofRows
private theorem box36647_12_gram223_right_eq : splitChild? row36647Orientation.signs box36647_12_gram223_run16 0 0 4 5 (94175265809088) true = box36647_12_gram223_right := by decide +kernel

private def box36647_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram223_left.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a1652165956491546154a052504242514051))).map Grid.toRows)
private def box36647_12_gram224_run0 : Option (Grid 11) := box36647_12_gram224_run0Rows.map Grid.ofRows
private theorem box36647_12_gram224_run0_eq : (box36647_12_gram223_left.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a1652165956491546154a052504242514051)) = box36647_12_gram224_run0 := by decide +kernel

private def box36647_12_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram224_run0.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a165))).map Grid.toRows)
private def box36647_12_gram224_run8 : Option (Grid 11) := box36647_12_gram224_run8Rows.map Grid.ofRows
private theorem box36647_12_gram224_run8_eq : (box36647_12_gram224_run0.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a165)) = box36647_12_gram224_run8 := by decide +kernel

private def box36647_12_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram224_run8.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a961))).map Grid.toRows)
private def box36647_12_gram224_run16 : Option (Grid 11) := box36647_12_gram224_run16Rows.map Grid.ofRows
private theorem box36647_12_gram224_run16_eq : (box36647_12_gram224_run8.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a961)) = box36647_12_gram224_run16 := by decide +kernel

private def box36647_12_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram224_run16.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a084))).map Grid.toRows)
private def box36647_12_gram224_run24 : Option (Grid 11) := box36647_12_gram224_run24Rows.map Grid.ofRows
private theorem box36647_12_gram224_run24_eq : (box36647_12_gram224_run16.bind (run row36647Orientation.signs 8 0x742040a870838073749287427042405182a980a990a8a084)) = box36647_12_gram224_run24 := by decide +kernel

private def box36647_12_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram224_run24.bind (run row36647Orientation.signs 4 0x742040a870838073))).map Grid.toRows)
private def box36647_12_gram224_run32 : Option (Grid 11) := box36647_12_gram224_run32Rows.map Grid.ofRows
private theorem box36647_12_gram224_run32_eq : (box36647_12_gram224_run24.bind (run row36647Orientation.signs 4 0x742040a870838073)) = box36647_12_gram224_run32 := by decide +kernel

private theorem box36647_12_gram224_run : box36647_12_gram223_left.bind (run row36647Orientation.signs 36 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a1652165956491546154a052504242514051) = box36647_12_gram224_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a1652165956491546154a052504242514051 box36647_12_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a165 box36647_12_gram224_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a961 box36647_12_gram224_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a870838073749287427042405182a980a990a8a084 box36647_12_gram224_run24_eq (box36647_12_gram224_run32_eq))))

def box36647_12_gram224 : Tree 11 := .close 36 0x742040a870838073749287427042405182a980a990a8a08492548073a05287427042504290a1a96140518041502181a97495a4654265a1652165956491546154a052504242514051
private theorem box36647_12_gram224_checked : box36647_12_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram223_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram224_run (by decide +kernel)

private def box36647_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram223_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265a1652165956491546154504242514051))).map Grid.toRows)
private def box36647_12_gram225_run0 : Option (Grid 11) := box36647_12_gram225_run0Rows.map Grid.ofRows
private theorem box36647_12_gram225_run0_eq : (box36647_12_gram223_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265a1652165956491546154504242514051)) = box36647_12_gram225_run0 := by decide +kernel

private def box36647_12_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram225_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265))).map Grid.toRows)
private def box36647_12_gram225_run8 : Option (Grid 11) := box36647_12_gram225_run8Rows.map Grid.ofRows
private theorem box36647_12_gram225_run8_eq : (box36647_12_gram225_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265)) = box36647_12_gram225_run8 := by decide +kernel

private def box36647_12_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram225_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052))).map Grid.toRows)
private def box36647_12_gram225_run16 : Option (Grid 11) := box36647_12_gram225_run16Rows.map Grid.ofRows
private theorem box36647_12_gram225_run16_eq : (box36647_12_gram225_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052)) = box36647_12_gram225_run16 := by decide +kernel

private def box36647_12_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram225_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042))).map Grid.toRows)
private def box36647_12_gram225_run24 : Option (Grid 11) := box36647_12_gram225_run24Rows.map Grid.ofRows
private theorem box36647_12_gram225_run24_eq : (box36647_12_gram225_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a084807387427042)) = box36647_12_gram225_run24 := by decide +kernel

private theorem box36647_12_gram225_run : box36647_12_gram223_right.bind (run row36647Orientation.signs 32 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265a1652165956491546154504242514051) = box36647_12_gram225_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265a1652165956491546154504242514051 box36647_12_gram225_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265 box36647_12_gram225_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052 box36647_12_gram225_run16_eq (box36647_12_gram225_run24_eq)))

def box36647_12_gram225 : Tree 11 := .close 32 0x87323240431040a8a0848073874270424051312082a980a9a08490548073a052874270425042a9614051502174954265a1652165956491546154504242514051
private theorem box36647_12_gram225_checked : box36647_12_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram225_run (by decide +kernel)

def box36647_12_gram223 : Tree 11 := .split 23 0x72a5a7657691a76182a992a6716598647691a96186a476549154715450217495a465a26542652165956461546152 4 5 (94175265809088) box36647_12_gram224 box36647_12_gram225
private theorem box36647_12_gram223_checked : box36647_12_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram223_run box36647_12_gram223_left_eq box36647_12_gram223_right_eq box36647_12_gram224_checked box36647_12_gram225_checked

def box36647_12_gram219 : Tree 11 := .split 1 0x8694 5 6 (63107408756382) box36647_12_gram220 box36647_12_gram223
private theorem box36647_12_gram219_checked : box36647_12_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram219_run box36647_12_gram219_left_eq box36647_12_gram219_right_eq box36647_12_gram220_checked box36647_12_gram223_checked

private def box36647_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram218_right.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a49564615454626542425142655462654242515462a46542656542426565424265))).map Grid.toRows)
private def box36647_12_gram226_run0 : Option (Grid 11) := box36647_12_gram226_run0Rows.map Grid.ofRows
private theorem box36647_12_gram226_run0_eq : (box36647_12_gram218_right.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a49564615454626542425142655462654242515462a46542656542426565424265)) = box36647_12_gram226_run0 := by decide +kernel

private def box36647_12_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run0.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a495646154546265424251426554626542))).map Grid.toRows)
private def box36647_12_gram226_run8 : Option (Grid 11) := box36647_12_gram226_run8Rows.map Grid.ofRows
private theorem box36647_12_gram226_run8_eq : (box36647_12_gram226_run0.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a495646154546265424251426554626542)) = box36647_12_gram226_run8 := by decide +kernel

private def box36647_12_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run8.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a4))).map Grid.toRows)
private def box36647_12_gram226_run16 : Option (Grid 11) := box36647_12_gram226_run16Rows.map Grid.ofRows
private theorem box36647_12_gram226_run16_eq : (box36647_12_gram226_run8.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a4)) = box36647_12_gram226_run16 := by decide +kernel

private def box36647_12_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run16.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052))).map Grid.toRows)
private def box36647_12_gram226_run24 : Option (Grid 11) := box36647_12_gram226_run24Rows.map Grid.ofRows
private theorem box36647_12_gram226_run24_eq : (box36647_12_gram226_run16.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052)) = box36647_12_gram226_run24 := by decide +kernel

private def box36647_12_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run24.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a964))).map Grid.toRows)
private def box36647_12_gram226_run32 : Option (Grid 11) := box36647_12_gram226_run32Rows.map Grid.ofRows
private theorem box36647_12_gram226_run32_eq : (box36647_12_gram226_run24.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a964)) = box36647_12_gram226_run32 := by decide +kernel

private def box36647_12_gram226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run32.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a9614251))).map Grid.toRows)
private def box36647_12_gram226_run40 : Option (Grid 11) := box36647_12_gram226_run40Rows.map Grid.ofRows
private theorem box36647_12_gram226_run40_eq : (box36647_12_gram226_run32.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a9614251)) = box36647_12_gram226_run40 := by decide +kernel

private def box36647_12_gram226_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run40.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a9))).map Grid.toRows)
private def box36647_12_gram226_run48 : Option (Grid 11) := box36647_12_gram226_run48Rows.map Grid.ofRows
private theorem box36647_12_gram226_run48_eq : (box36647_12_gram226_run40.bind (run row36647Orientation.signs 8 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a9)) = box36647_12_gram226_run48 := by decide +kernel

private def box36647_12_gram226_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram226_run48.bind (run row36647Orientation.signs 7 0x40a8a46580a4a0848073a462a062))).map Grid.toRows)
private def box36647_12_gram226_run56 : Option (Grid 11) := box36647_12_gram226_run56Rows.map Grid.ofRows
private theorem box36647_12_gram226_run56_eq : (box36647_12_gram226_run48.bind (run row36647Orientation.signs 7 0x40a8a46580a4a0848073a462a062)) = box36647_12_gram226_run56 := by decide +kernel

private theorem box36647_12_gram226_run : box36647_12_gram218_right.bind (run row36647Orientation.signs 63 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a49564615454626542425142655462654242515462a46542656542426565424265) = box36647_12_gram226_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a49564615454626542425142655462654242515462a46542656542426565424265 box36647_12_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a495646154546265424251426554626542 box36647_12_gram226_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a4 box36647_12_gram226_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052 box36647_12_gram226_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a964 box36647_12_gram226_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a9614251 box36647_12_gram226_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a9 box36647_12_gram226_run48_eq (box36647_12_gram226_run56_eq)))))))

def box36647_12_gram226 : Tree 11 := .close 63 0x40a8a46580a4a0848073a462a062605287426542704250424251405182a980a974925462a062504290a1a961425140515021a465a2654265a1652165a96498649254915461545462a06261526052654250424251405150214265216586a49564615454626542425142655462654242515462a46542656542426565424265
private theorem box36647_12_gram226_checked : box36647_12_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram218_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram226_run (by decide +kernel)

def box36647_12_gram218 : Tree 11 := .split 7 0x9051915450424251502121544251 4 6 (-187378836967209) box36647_12_gram219 box36647_12_gram226
private theorem box36647_12_gram218_checked : box36647_12_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram206_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram218_run box36647_12_gram218_left_eq box36647_12_gram218_right_eq box36647_12_gram219_checked box36647_12_gram226_checked

def box36647_12_gram206 : Tree 11 := .split 14 0x21a6615221a6615221a642656194915482a642a661a5a465a2659564 4 5 (87961694398547) box36647_12_gram207 box36647_12_gram218
theorem box36647_12_gram206_checked : box36647_12_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram206_run box36647_12_gram206_left_eq box36647_12_gram206_right_eq box36647_12_gram207_checked box36647_12_gram218_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
