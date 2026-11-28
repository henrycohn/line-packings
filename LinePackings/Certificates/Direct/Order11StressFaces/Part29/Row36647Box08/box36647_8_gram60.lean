module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_8_gram60_run0 : Option (Grid 11) := box36647_8_gram60_run0Rows.map Grid.ofRows
private theorem box36647_8_gram60_run0_eq : (box36647_8_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_8_gram60_run0 := by decide +kernel

private theorem box36647_8_gram60_run : box36647_8_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_8_gram60_run0 :=
  box36647_8_gram60_run0_eq

private def box36647_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram60_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram60_left : Option (Grid 11) := box36647_8_gram60_leftRows.map Grid.ofRows
private theorem box36647_8_gram60_left_eq : splitChild? row36647Orientation.signs box36647_8_gram60_run0 0 0 5 6 (46612339976207) false = box36647_8_gram60_left := by decide +kernel

private def box36647_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram60_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram60_right : Option (Grid 11) := box36647_8_gram60_rightRows.map Grid.ofRows
private theorem box36647_8_gram60_right_eq : splitChild? row36647Orientation.signs box36647_8_gram60_run0 0 0 5 6 (46612339976207) true = box36647_8_gram60_right := by decide +kernel

private def box36647_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram60_left.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a26521656194915465a261a5a26595648564))).map Grid.toRows)
private def box36647_8_gram61_run0 : Option (Grid 11) := box36647_8_gram61_run0Rows.map Grid.ofRows
private theorem box36647_8_gram61_run0_eq : (box36647_8_gram60_left.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a26521656194915465a261a5a26595648564)) = box36647_8_gram61_run0 := by decide +kernel

private def box36647_8_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_run0.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a265))).map Grid.toRows)
private def box36647_8_gram61_run8 : Option (Grid 11) := box36647_8_gram61_run8Rows.map Grid.ofRows
private theorem box36647_8_gram61_run8_eq : (box36647_8_gram61_run0.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a265)) = box36647_8_gram61_run8 := by decide +kernel

private def box36647_8_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_run8.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a1312085648164))).map Grid.toRows)
private def box36647_8_gram61_run16 : Option (Grid 11) := box36647_8_gram61_run16Rows.map Grid.ofRows
private theorem box36647_8_gram61_run16_eq : (box36647_8_gram61_run8.bind (run row36647Orientation.signs 8 0x3210928682a5216565a27692856131203210928682a5a2654265986486a1312085648164)) = box36647_8_gram61_run16 := by decide +kernel

private def box36647_8_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_run16.bind (run row36647Orientation.signs 8 0x3210928682a5216565a276928561312032109286))).map Grid.toRows)
private def box36647_8_gram61_run24 : Option (Grid 11) := box36647_8_gram61_run24Rows.map Grid.ofRows
private theorem box36647_8_gram61_run24_eq : (box36647_8_gram61_run16.bind (run row36647Orientation.signs 8 0x3210928682a5216565a276928561312032109286)) = box36647_8_gram61_run24 := by decide +kernel

private def box36647_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_run24.bind (run row36647Orientation.signs 2 0x32109286))).map Grid.toRows)
private def box36647_8_gram61_run32 : Option (Grid 11) := box36647_8_gram61_run32Rows.map Grid.ofRows
private theorem box36647_8_gram61_run32_eq : (box36647_8_gram61_run24.bind (run row36647Orientation.signs 2 0x32109286)) = box36647_8_gram61_run32 := by decide +kernel

private theorem box36647_8_gram61_run : box36647_8_gram60_left.bind (run row36647Orientation.signs 34 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a26521656194915465a261a5a26595648564) = box36647_8_gram61_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a26521656194915465a261a5a26595648564 box36647_8_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a265 box36647_8_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x3210928682a5216565a27692856131203210928682a5a2654265986486a1312085648164 box36647_8_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x3210928682a5216565a276928561312032109286 box36647_8_gram61_run24_eq (box36647_8_gram61_run32_eq))))

private def box36647_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram61_run32 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram61_left : Option (Grid 11) := box36647_8_gram61_leftRows.map Grid.ofRows
private theorem box36647_8_gram61_left_eq : splitChild? row36647Orientation.signs box36647_8_gram61_run32 0 0 4 5 (21366643384856) false = box36647_8_gram61_left := by decide +kernel

private def box36647_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram61_run32 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram61_right : Option (Grid 11) := box36647_8_gram61_rightRows.map Grid.ofRows
private theorem box36647_8_gram61_right_eq : splitChild? row36647Orientation.signs box36647_8_gram61_run32 0 0 4 5 (21366643384856) true = box36647_8_gram61_right := by decide +kernel

private def box36647_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_left.bind (run row36647Orientation.signs 8 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254708380928742749676549041749676547692749240515021928682a542658564))).map Grid.toRows)
private def box36647_8_gram62_run0 : Option (Grid 11) := box36647_8_gram62_run0Rows.map Grid.ofRows
private theorem box36647_8_gram62_run0_eq : (box36647_8_gram61_left.bind (run row36647Orientation.signs 8 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254708380928742749676549041749676547692749240515021928682a542658564)) = box36647_8_gram62_run0 := by decide +kernel

private def box36647_8_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram62_run0.bind (run row36647Orientation.signs 8 0x72967654927072547083809290728742749692867654725470838273769280929072874274967654725470838092874274967654904174967654))).map Grid.toRows)
private def box36647_8_gram62_run8 : Option (Grid 11) := box36647_8_gram62_run8Rows.map Grid.ofRows
private theorem box36647_8_gram62_run8_eq : (box36647_8_gram62_run0.bind (run row36647Orientation.signs 8 0x72967654927072547083809290728742749692867654725470838273769280929072874274967654725470838092874274967654904174967654)) = box36647_8_gram62_run8 := by decide +kernel

private def box36647_8_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram62_run8.bind (run row36647Orientation.signs 8 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254))).map Grid.toRows)
private def box36647_8_gram62_run16 : Option (Grid 11) := box36647_8_gram62_run16Rows.map Grid.ofRows
private theorem box36647_8_gram62_run16_eq : (box36647_8_gram62_run8.bind (run row36647Orientation.signs 8 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254)) = box36647_8_gram62_run16 := by decide +kernel

private def box36647_8_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram62_run16.bind (run row36647Orientation.signs 8 0x7296765492707254708380929072874274969286765472547083))).map Grid.toRows)
private def box36647_8_gram62_run24 : Option (Grid 11) := box36647_8_gram62_run24Rows.map Grid.ofRows
private theorem box36647_8_gram62_run24_eq : (box36647_8_gram62_run16.bind (run row36647Orientation.signs 8 0x7296765492707254708380929072874274969286765472547083)) = box36647_8_gram62_run24 := by decide +kernel

private def box36647_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram62_run24.bind (run row36647Orientation.signs 5 0x72967654927072547083))).map Grid.toRows)
private def box36647_8_gram62_run32 : Option (Grid 11) := box36647_8_gram62_run32Rows.map Grid.ofRows
private theorem box36647_8_gram62_run32_eq : (box36647_8_gram62_run24.bind (run row36647Orientation.signs 5 0x72967654927072547083)) = box36647_8_gram62_run32 := by decide +kernel

private theorem box36647_8_gram62_run : box36647_8_gram61_left.bind (run row36647Orientation.signs 37 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254708380928742749676549041749676547692749240515021928682a542658564) = box36647_8_gram62_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254708380928742749676549041749676547692749240515021928682a542658564 box36647_8_gram62_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x72967654927072547083809290728742749692867654725470838273769280929072874274967654725470838092874274967654904174967654 box36647_8_gram62_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254 box36647_8_gram62_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7296765492707254708380929072874274969286765472547083 box36647_8_gram62_run24_eq (box36647_8_gram62_run32_eq))))

def box36647_8_gram62 : Tree 11 := .close 37 0x729676549270725470838092907287427496928676547254708382737692809290728742749676547254708380928742749676549041749676547692749240515021928682a542658564
private theorem box36647_8_gram62_checked : box36647_8_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram62_run (by decide +kernel)

private def box36647_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram61_right.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a165216598649564926491647654725461547492a06260526451425140515021))).map Grid.toRows)
private def box36647_8_gram63_run0 : Option (Grid 11) := box36647_8_gram63_run0Rows.map Grid.ofRows
private theorem box36647_8_gram63_run0_eq : (box36647_8_gram61_right.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a165216598649564926491647654725461547492a06260526451425140515021)) = box36647_8_gram63_run0 := by decide +kernel

private def box36647_8_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram63_run0.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a1652165986495649264916476547254))).map Grid.toRows)
private def box36647_8_gram63_run8 : Option (Grid 11) := box36647_8_gram63_run8Rows.map Grid.ofRows
private theorem box36647_8_gram63_run8_eq : (box36647_8_gram63_run0.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a1652165986495649264916476547254)) = box36647_8_gram63_run8 := by decide +kernel

private def box36647_8_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram63_run8.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265))).map Grid.toRows)
private def box36647_8_gram63_run16 : Option (Grid 11) := box36647_8_gram63_run16Rows.map Grid.ofRows
private theorem box36647_8_gram63_run16_eq : (box36647_8_gram63_run8.bind (run row36647Orientation.signs 8 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265)) = box36647_8_gram63_run16 := by decide +kernel

private def box36647_8_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram63_run16.bind (run row36647Orientation.signs 8 0x721071a5a7652165765472547154615470547083749280928742))).map Grid.toRows)
private def box36647_8_gram63_run24 : Option (Grid 11) := box36647_8_gram63_run24Rows.map Grid.ofRows
private theorem box36647_8_gram63_run24_eq : (box36647_8_gram63_run16.bind (run row36647Orientation.signs 8 0x721071a5a7652165765472547154615470547083749280928742)) = box36647_8_gram63_run24 := by decide +kernel

private def box36647_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram63_run24.bind (run row36647Orientation.signs 5 0x721071a5a76521657654))).map Grid.toRows)
private def box36647_8_gram63_run32 : Option (Grid 11) := box36647_8_gram63_run32Rows.map Grid.ofRows
private theorem box36647_8_gram63_run32_eq : (box36647_8_gram63_run24.bind (run row36647Orientation.signs 5 0x721071a5a76521657654)) = box36647_8_gram63_run32 := by decide +kernel

private theorem box36647_8_gram63_run : box36647_8_gram61_right.bind (run row36647Orientation.signs 37 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a165216598649564926491647654725461547492a06260526451425140515021) = box36647_8_gram63_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a165216598649564926491647654725461547492a06260526451425140515021 box36647_8_gram63_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a1652165986495649264916476547254 box36647_8_gram63_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265 box36647_8_gram63_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x721071a5a7652165765472547154615470547083749280928742 box36647_8_gram63_run24_eq (box36647_8_gram63_run32_eq))))

def box36647_8_gram63 : Tree 11 := .close 37 0x721071a5a765216576547254715461547054708374928092874290a154619041a02150217496a9654265a165216598649564926491647654725461547492a06260526451425140515021
private theorem box36647_8_gram63_checked : box36647_8_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram63_run (by decide +kernel)

def box36647_8_gram61 : Tree 11 := .split 34 0x3210928682a5216565a27692856131203210928682a5a2654265986486a131208564816486a1819461949864916465a286a5a26521656194915465a261a5a26595648564 4 5 (21366643384856) box36647_8_gram62 box36647_8_gram63
private theorem box36647_8_gram61_checked : box36647_8_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram61_run box36647_8_gram61_left_eq box36647_8_gram61_right_eq box36647_8_gram62_checked box36647_8_gram63_checked

private def box36647_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram60_right.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_8_gram64_run0 : Option (Grid 11) := box36647_8_gram64_run0Rows.map Grid.ofRows
private theorem box36647_8_gram64_run0_eq : (box36647_8_gram60_right.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_8_gram64_run0 := by decide +kernel

private theorem box36647_8_gram64_run : box36647_8_gram60_right.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_8_gram64_run0 :=
  box36647_8_gram64_run0_eq

private def box36647_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram64_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram64_left : Option (Grid 11) := box36647_8_gram64_leftRows.map Grid.ofRows
private theorem box36647_8_gram64_left_eq : splitChild? row36647Orientation.signs box36647_8_gram64_run0 0 0 4 5 (21366643384856) false = box36647_8_gram64_left := by decide +kernel

private def box36647_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram64_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram64_right : Option (Grid 11) := box36647_8_gram64_rightRows.map Grid.ofRows
private theorem box36647_8_gram64_right_eq : splitChild? row36647Orientation.signs box36647_8_gram64_run0 0 0 4 5 (21366643384856) true = box36647_8_gram64_right := by decide +kernel

private def box36647_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram64_left.bind (run row36647Orientation.signs 4 0x61949154a4519541))).map Grid.toRows)
private def box36647_8_gram65_run0 : Option (Grid 11) := box36647_8_gram65_run0Rows.map Grid.ofRows
private theorem box36647_8_gram65_run0_eq : (box36647_8_gram64_left.bind (run row36647Orientation.signs 4 0x61949154a4519541)) = box36647_8_gram65_run0 := by decide +kernel

private theorem box36647_8_gram65_run : box36647_8_gram64_left.bind (run row36647Orientation.signs 4 0x61949154a4519541) = box36647_8_gram65_run0 :=
  box36647_8_gram65_run0_eq

private def box36647_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram65_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram65_left : Option (Grid 11) := box36647_8_gram65_leftRows.map Grid.ofRows
private theorem box36647_8_gram65_left_eq : splitChild? row36647Orientation.signs box36647_8_gram65_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram65_left := by decide +kernel

private def box36647_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram65_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram65_right : Option (Grid 11) := box36647_8_gram65_rightRows.map Grid.ofRows
private theorem box36647_8_gram65_right_eq : splitChild? row36647Orientation.signs box36647_8_gram65_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram65_right := by decide +kernel

private def box36647_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram65_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312021a686a58194619485649164))).map Grid.toRows)
private def box36647_8_gram66_run0 : Option (Grid 11) := box36647_8_gram66_run0Rows.map Grid.ofRows
private theorem box36647_8_gram66_run0_eq : (box36647_8_gram65_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312021a686a58194619485649164)) = box36647_8_gram66_run0 := by decide +kernel

private def box36647_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram66_run0.bind (run row36647Orientation.signs 6 0x321031203210312032103120))).map Grid.toRows)
private def box36647_8_gram66_run8 : Option (Grid 11) := box36647_8_gram66_run8Rows.map Grid.ofRows
private theorem box36647_8_gram66_run8_eq : (box36647_8_gram66_run0.bind (run row36647Orientation.signs 6 0x321031203210312032103120)) = box36647_8_gram66_run8 := by decide +kernel

private theorem box36647_8_gram66_run : box36647_8_gram65_left.bind (run row36647Orientation.signs 14 0x3210312032103120321031203210312021a686a58194619485649164) = box36647_8_gram66_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x3210312032103120321031203210312021a686a58194619485649164 box36647_8_gram66_run0_eq (box36647_8_gram66_run8_eq)

private def box36647_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram66_run8 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram66_left : Option (Grid 11) := box36647_8_gram66_leftRows.map Grid.ofRows
private theorem box36647_8_gram66_left_eq : splitChild? row36647Orientation.signs box36647_8_gram66_run8 0 0 5 6 (71858036567557) false = box36647_8_gram66_left := by decide +kernel

private def box36647_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram66_run8 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram66_right : Option (Grid 11) := box36647_8_gram66_rightRows.map Grid.ofRows
private theorem box36647_8_gram66_right_eq : splitChild? row36647Orientation.signs box36647_8_gram66_run8 0 0 5 6 (71858036567557) true = box36647_8_gram66_right := by decide +kernel

private def box36647_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram66_left.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_8_gram67_run0 : Option (Grid 11) := box36647_8_gram67_run0Rows.map Grid.ofRows
private theorem box36647_8_gram67_run0_eq : (box36647_8_gram66_left.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495a2654265216595648564916481646152)) = box36647_8_gram67_run0 := by decide +kernel

private def box36647_8_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run0.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495))).map Grid.toRows)
private def box36647_8_gram67_run8 : Option (Grid 11) := box36647_8_gram67_run8Rows.map Grid.ofRows
private theorem box36647_8_gram67_run8_eq : (box36647_8_gram67_run0.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495)) = box36647_8_gram67_run8 := by decide +kernel

private def box36647_8_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run8.bind (run row36647Orientation.signs 8 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286765472548273769287427496765472547692749676547254769274967654725474967654749676547692749692869864))).map Grid.toRows)
private def box36647_8_gram67_run16 : Option (Grid 11) := box36647_8_gram67_run16Rows.map Grid.ofRows
private theorem box36647_8_gram67_run16_eq : (box36647_8_gram67_run8.bind (run row36647Orientation.signs 8 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286765472548273769287427496765472547692749676547254769274967654725474967654749676547692749692869864)) = box36647_8_gram67_run16 := by decide +kernel

private def box36647_8_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run16.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_8_gram67_run24 : Option (Grid 11) := box36647_8_gram67_run24Rows.map Grid.ofRows
private theorem box36647_8_gram67_run24_eq : (box36647_8_gram67_run16.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254)) = box36647_8_gram67_run24 := by decide +kernel

private def box36647_8_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run24.bind (run row36647Orientation.signs 8 0x92867254708382738092874290417496928676547254827376928742749692867654725482737692874274969286765472548273769287427496928676547254827376928742749676547254))).map Grid.toRows)
private def box36647_8_gram67_run32 : Option (Grid 11) := box36647_8_gram67_run32Rows.map Grid.ofRows
private theorem box36647_8_gram67_run32_eq : (box36647_8_gram67_run24.bind (run row36647Orientation.signs 8 0x92867254708382738092874290417496928676547254827376928742749692867654725482737692874274969286765472548273769287427496928676547254827376928742749676547254)) = box36647_8_gram67_run32 := by decide +kernel

private def box36647_8_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run32.bind (run row36647Orientation.signs 8 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286))).map Grid.toRows)
private def box36647_8_gram67_run40 : Option (Grid 11) := box36647_8_gram67_run40Rows.map Grid.ofRows
private theorem box36647_8_gram67_run40_eq : (box36647_8_gram67_run32.bind (run row36647Orientation.signs 8 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286)) = box36647_8_gram67_run40 := by decide +kernel

private def box36647_8_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run40.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496))).map Grid.toRows)
private def box36647_8_gram67_run48 : Option (Grid 11) := box36647_8_gram67_run48Rows.map Grid.ofRows
private theorem box36647_8_gram67_run48_eq : (box36647_8_gram67_run40.bind (run row36647Orientation.signs 8 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496)) = box36647_8_gram67_run48 := by decide +kernel

private def box36647_8_gram67_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run48.bind (run row36647Orientation.signs 8 0x92867254708382738092874290417496928676547254827376928742))).map Grid.toRows)
private def box36647_8_gram67_run56 : Option (Grid 11) := box36647_8_gram67_run56Rows.map Grid.ofRows
private theorem box36647_8_gram67_run56_eq : (box36647_8_gram67_run48.bind (run row36647Orientation.signs 8 0x92867254708382738092874290417496928676547254827376928742)) = box36647_8_gram67_run56 := by decide +kernel

private def box36647_8_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_run56.bind (run row36647Orientation.signs 6 0x928672547083827380928742))).map Grid.toRows)
private def box36647_8_gram67_run64 : Option (Grid 11) := box36647_8_gram67_run64Rows.map Grid.ofRows
private theorem box36647_8_gram67_run64_eq : (box36647_8_gram67_run56.bind (run row36647Orientation.signs 6 0x928672547083827380928742)) = box36647_8_gram67_run64 := by decide +kernel

private theorem box36647_8_gram67_run : box36647_8_gram66_left.bind (run row36647Orientation.signs 70 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495a2654265216595648564916481646152) = box36647_8_gram67_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495a2654265216595648564916481646152 box36647_8_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495 box36647_8_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286765472548273769287427496765472547692749676547254769274967654725474967654749676547692749692869864 box36647_8_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254 box36647_8_gram67_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x92867254708382738092874290417496928676547254827376928742749692867654725482737692874274969286765472548273769287427496928676547254827376928742749676547254 box36647_8_gram67_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x928672547083827380928742904174969286765472548273769287427496928676547254827376928742749692867654725482737692874274969286 box36647_8_gram67_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496 box36647_8_gram67_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x92867254708382738092874290417496928676547254827376928742 box36647_8_gram67_run56_eq (box36647_8_gram67_run64_eq))))))))

private def box36647_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram67_run64 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram67_left : Option (Grid 11) := box36647_8_gram67_leftRows.map Grid.ofRows
private theorem box36647_8_gram67_left_eq : splitChild? row36647Orientation.signs box36647_8_gram67_run64 0 0 4 5 (8743795089181) false = box36647_8_gram67_left := by decide +kernel

private def box36647_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram67_run64 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram67_right : Option (Grid 11) := box36647_8_gram67_rightRows.map Grid.ofRows
private theorem box36647_8_gram67_right_eq : splitChild? row36647Orientation.signs box36647_8_gram67_run64 0 0 4 5 (8743795089181) true = box36647_8_gram67_right := by decide +kernel

private def box36647_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_left.bind (run row36647Orientation.signs 8 0x205121505097708380929072874290417496928682a5426595648564765472549154708382738792769280929072))).map Grid.toRows)
private def box36647_8_gram68_run0 : Option (Grid 11) := box36647_8_gram68_run0Rows.map Grid.ofRows
private theorem box36647_8_gram68_run0_eq : (box36647_8_gram67_left.bind (run row36647Orientation.signs 8 0x205121505097708380929072874290417496928682a5426595648564765472549154708382738792769280929072)) = box36647_8_gram68_run0 := by decide +kernel

private def box36647_8_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram68_run0.bind (run row36647Orientation.signs 8 0x205121505097708380929072874290417496928682a54265956485647654))).map Grid.toRows)
private def box36647_8_gram68_run8 : Option (Grid 11) := box36647_8_gram68_run8Rows.map Grid.ofRows
private theorem box36647_8_gram68_run8_eq : (box36647_8_gram68_run0.bind (run row36647Orientation.signs 8 0x205121505097708380929072874290417496928682a54265956485647654)) = box36647_8_gram68_run8 := by decide +kernel

private def box36647_8_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram68_run8.bind (run row36647Orientation.signs 7 0x2051215050977083809290728742))).map Grid.toRows)
private def box36647_8_gram68_run16 : Option (Grid 11) := box36647_8_gram68_run16Rows.map Grid.ofRows
private theorem box36647_8_gram68_run16_eq : (box36647_8_gram68_run8.bind (run row36647Orientation.signs 7 0x2051215050977083809290728742)) = box36647_8_gram68_run16 := by decide +kernel

private theorem box36647_8_gram68_run : box36647_8_gram67_left.bind (run row36647Orientation.signs 23 0x205121505097708380929072874290417496928682a5426595648564765472549154708382738792769280929072) = box36647_8_gram68_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x205121505097708380929072874290417496928682a5426595648564765472549154708382738792769280929072 box36647_8_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x205121505097708380929072874290417496928682a54265956485647654 box36647_8_gram68_run8_eq (box36647_8_gram68_run16_eq))

def box36647_8_gram68 : Tree 11 := .close 23 0x205121505097708380929072874290417496928682a5426595648564765472549154708382738792769280929072
private theorem box36647_8_gram68_checked : box36647_8_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram68_run (by decide +kernel)

private def box36647_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram67_right.bind (run row36647Orientation.signs 8 0x90729062605192705097928695647254708382738092907287424251))).map Grid.toRows)
private def box36647_8_gram69_run0 : Option (Grid 11) := box36647_8_gram69_run0Rows.map Grid.ofRows
private theorem box36647_8_gram69_run0_eq : (box36647_8_gram67_right.bind (run row36647Orientation.signs 8 0x90729062605192705097928695647254708382738092907287424251)) = box36647_8_gram69_run0 := by decide +kernel

private def box36647_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram69_run0.bind (run row36647Orientation.signs 6 0x907290626051927050979286))).map Grid.toRows)
private def box36647_8_gram69_run8 : Option (Grid 11) := box36647_8_gram69_run8Rows.map Grid.ofRows
private theorem box36647_8_gram69_run8_eq : (box36647_8_gram69_run0.bind (run row36647Orientation.signs 6 0x907290626051927050979286)) = box36647_8_gram69_run8 := by decide +kernel

private theorem box36647_8_gram69_run : box36647_8_gram67_right.bind (run row36647Orientation.signs 14 0x90729062605192705097928695647254708382738092907287424251) = box36647_8_gram69_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x90729062605192705097928695647254708382738092907287424251 box36647_8_gram69_run0_eq (box36647_8_gram69_run8_eq)

def box36647_8_gram69 : Tree 11 := .close 14 0x90729062605192705097928695647254708382738092907287424251
private theorem box36647_8_gram69_checked : box36647_8_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram69_run (by decide +kernel)

def box36647_8_gram67 : Tree 11 := .split 70 0x9286725470838273809287429041749692867654725482737692874274969286765472548273769287427496928676547254827376928742749692867654725482737692874274967654725476927496765472547692749676547254749676547496765476927496928698647654769286a192514051502182a57495a2654265216595648564916481646152 4 5 (8743795089181) box36647_8_gram68 box36647_8_gram69
private theorem box36647_8_gram67_checked : box36647_8_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram67_run box36647_8_gram67_left_eq box36647_8_gram67_right_eq box36647_8_gram68_checked box36647_8_gram69_checked

private def box36647_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram66_right.bind (run row36647Orientation.signs 8 0x406160525061604186a140515021216581646152))).map Grid.toRows)
private def box36647_8_gram70_run0 : Option (Grid 11) := box36647_8_gram70_run0Rows.map Grid.ofRows
private theorem box36647_8_gram70_run0_eq : (box36647_8_gram66_right.bind (run row36647Orientation.signs 8 0x406160525061604186a140515021216581646152)) = box36647_8_gram70_run0 := by decide +kernel

private def box36647_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram70_run0.bind (run row36647Orientation.signs 2 0x40616052))).map Grid.toRows)
private def box36647_8_gram70_run8 : Option (Grid 11) := box36647_8_gram70_run8Rows.map Grid.ofRows
private theorem box36647_8_gram70_run8_eq : (box36647_8_gram70_run0.bind (run row36647Orientation.signs 2 0x40616052)) = box36647_8_gram70_run8 := by decide +kernel

private theorem box36647_8_gram70_run : box36647_8_gram66_right.bind (run row36647Orientation.signs 10 0x406160525061604186a140515021216581646152) = box36647_8_gram70_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x406160525061604186a140515021216581646152 box36647_8_gram70_run0_eq (box36647_8_gram70_run8_eq)

private def box36647_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram70_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram70_left : Option (Grid 11) := box36647_8_gram70_leftRows.map Grid.ofRows
private theorem box36647_8_gram70_left_eq : splitChild? row36647Orientation.signs box36647_8_gram70_run8 0 0 5 6 (84480884863232) false = box36647_8_gram70_left := by decide +kernel

private def box36647_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram70_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram70_right : Option (Grid 11) := box36647_8_gram70_rightRows.map Grid.ofRows
private theorem box36647_8_gram70_right_eq : splitChild? row36647Orientation.signs box36647_8_gram70_run8 0 0 5 6 (84480884863232) true = box36647_8_gram70_right := by decide +kernel

private def box36647_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram70_left.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a2654265a165216595648564916481646152))).map Grid.toRows)
private def box36647_8_gram71_run0 : Option (Grid 11) := box36647_8_gram71_run0Rows.map Grid.ofRows
private theorem box36647_8_gram71_run0_eq : (box36647_8_gram70_left.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a2654265a165216595648564916481646152)) = box36647_8_gram71_run0 := by decide +kernel

private def box36647_8_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram71_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a265))).map Grid.toRows)
private def box36647_8_gram71_run8 : Option (Grid 11) := box36647_8_gram71_run8Rows.map Grid.ofRows
private theorem box36647_8_gram71_run8_eq : (box36647_8_gram71_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a265)) = box36647_8_gram71_run8 := by decide +kernel

private def box36647_8_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram71_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a18061))).map Grid.toRows)
private def box36647_8_gram71_run16 : Option (Grid 11) := box36647_8_gram71_run16Rows.map Grid.ofRows
private theorem box36647_8_gram71_run16_eq : (box36647_8_gram71_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928061829092a6a9649864605286a18061)) = box36647_8_gram71_run16 := by decide +kernel

private def box36647_8_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram71_run16.bind (run row36647Orientation.signs 5 0x52105097708380738792))).map Grid.toRows)
private def box36647_8_gram71_run24 : Option (Grid 11) := box36647_8_gram71_run24Rows.map Grid.ofRows
private theorem box36647_8_gram71_run24_eq : (box36647_8_gram71_run16.bind (run row36647Orientation.signs 5 0x52105097708380738792)) = box36647_8_gram71_run24 := by decide +kernel

private theorem box36647_8_gram71_run : box36647_8_gram70_left.bind (run row36647Orientation.signs 29 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a2654265a165216595648564916481646152) = box36647_8_gram71_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a2654265a165216595648564916481646152 box36647_8_gram71_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a265 box36647_8_gram71_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x521050977083807387928061829092a6a9649864605286a18061 box36647_8_gram71_run16_eq (box36647_8_gram71_run24_eq)))

def box36647_8_gram71 : Tree 11 := .close 29 0x521050977083807387928061829092a6a9649864605286a180615061904160415021402182a5a465a2654265a165216595648564916481646152
private theorem box36647_8_gram71_checked : box36647_8_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram71_run (by decide +kernel)

private def box36647_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram70_right.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a682a5a465a265a1659564916481646152))).map Grid.toRows)
private def box36647_8_gram72_run0 : Option (Grid 11) := box36647_8_gram72_run0Rows.map Grid.ofRows
private theorem box36647_8_gram72_run0_eq : (box36647_8_gram70_right.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a682a5a465a265a1659564916481646152)) = box36647_8_gram72_run0 := by decide +kernel

private def box36647_8_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram72_run0.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a6))).map Grid.toRows)
private def box36647_8_gram72_run8 : Option (Grid 11) := box36647_8_gram72_run8Rows.map Grid.ofRows
private theorem box36647_8_gram72_run8_eq : (box36647_8_gram72_run0.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a6)) = box36647_8_gram72_run8 := by decide +kernel

private def box36647_8_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram72_run8.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a062))).map Grid.toRows)
private def box36647_8_gram72_run16 : Option (Grid 11) := box36647_8_gram72_run16Rows.map Grid.ofRows
private theorem box36647_8_gram72_run16_eq : (box36647_8_gram72_run8.bind (run row36647Orientation.signs 8 0x215050977083807387928092829080a992a68096a9649864a062)) = box36647_8_gram72_run16 := by decide +kernel

private def box36647_8_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram72_run16.bind (run row36647Orientation.signs 5 0x21505097708380738792))).map Grid.toRows)
private def box36647_8_gram72_run24 : Option (Grid 11) := box36647_8_gram72_run24Rows.map Grid.ofRows
private theorem box36647_8_gram72_run24_eq : (box36647_8_gram72_run16.bind (run row36647Orientation.signs 5 0x21505097708380738792)) = box36647_8_gram72_run24 := by decide +kernel

private theorem box36647_8_gram72_run : box36647_8_gram70_right.bind (run row36647Orientation.signs 29 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a682a5a465a265a1659564916481646152) = box36647_8_gram72_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a682a5a465a265a1659564916481646152 box36647_8_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a6 box36647_8_gram72_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x215050977083807387928092829080a992a68096a9649864a062 box36647_8_gram72_run16_eq (box36647_8_gram72_run24_eq)))

def box36647_8_gram72 : Tree 11 := .close 29 0x215050977083807387928092829080a992a68096a9649864a0625062605286a190416041402142a621a682a5a465a265a1659564916481646152
private theorem box36647_8_gram72_checked : box36647_8_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram72_run (by decide +kernel)

def box36647_8_gram70 : Tree 11 := .split 10 0x406160525061604186a140515021216581646152 5 6 (84480884863232) box36647_8_gram71 box36647_8_gram72
private theorem box36647_8_gram70_checked : box36647_8_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram70_run box36647_8_gram70_left_eq box36647_8_gram70_right_eq box36647_8_gram71_checked box36647_8_gram72_checked

def box36647_8_gram66 : Tree 11 := .split 14 0x3210312032103120321031203210312021a686a58194619485649164 5 6 (71858036567557) box36647_8_gram67 box36647_8_gram70
private theorem box36647_8_gram66_checked : box36647_8_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram66_run box36647_8_gram66_left_eq box36647_8_gram66_right_eq box36647_8_gram67_checked box36647_8_gram70_checked

private def box36647_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram65_right.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021312021a686a48194619495649164a461))).map Grid.toRows)
private def box36647_8_gram73_run0 : Option (Grid 11) := box36647_8_gram73_run0Rows.map Grid.ofRows
private theorem box36647_8_gram73_run0_eq : (box36647_8_gram65_right.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021312021a686a48194619495649164a461)) = box36647_8_gram73_run0 := by decide +kernel

private def box36647_8_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram73_run0.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021))).map Grid.toRows)
private def box36647_8_gram73_run8 : Option (Grid 11) := box36647_8_gram73_run8Rows.map Grid.ofRows
private theorem box36647_8_gram73_run8_eq : (box36647_8_gram73_run0.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021)) = box36647_8_gram73_run8 := by decide +kernel

private def box36647_8_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram73_run8.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a19041))).map Grid.toRows)
private def box36647_8_gram73_run16 : Option (Grid 11) := box36647_8_gram73_run16Rows.map Grid.ofRows
private theorem box36647_8_gram73_run16_eq : (box36647_8_gram73_run8.bind (run row36647Orientation.signs 8 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a19041)) = box36647_8_gram73_run16 := by decide +kernel

private def box36647_8_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram73_run16.bind (run row36647Orientation.signs 8 0x957095205097928690757083827380738792809270929072506250619041604182909286708382738792))).map Grid.toRows)
private def box36647_8_gram73_run24 : Option (Grid 11) := box36647_8_gram73_run24Rows.map Grid.ofRows
private theorem box36647_8_gram73_run24_eq : (box36647_8_gram73_run16.bind (run row36647Orientation.signs 8 0x957095205097928690757083827380738792809270929072506250619041604182909286708382738792)) = box36647_8_gram73_run24 := by decide +kernel

private def box36647_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram73_run24.bind (run row36647Orientation.signs 8 0x9570952050979286907570838273807387928092709290725062))).map Grid.toRows)
private def box36647_8_gram73_run32 : Option (Grid 11) := box36647_8_gram73_run32Rows.map Grid.ofRows
private theorem box36647_8_gram73_run32_eq : (box36647_8_gram73_run24.bind (run row36647Orientation.signs 8 0x9570952050979286907570838273807387928092709290725062)) = box36647_8_gram73_run32 := by decide +kernel

private def box36647_8_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram73_run32.bind (run row36647Orientation.signs 5 0x95709520509792869075))).map Grid.toRows)
private def box36647_8_gram73_run40 : Option (Grid 11) := box36647_8_gram73_run40Rows.map Grid.ofRows
private theorem box36647_8_gram73_run40_eq : (box36647_8_gram73_run32.bind (run row36647Orientation.signs 5 0x95709520509792869075)) = box36647_8_gram73_run40 := by decide +kernel

private theorem box36647_8_gram73_run : box36647_8_gram65_right.bind (run row36647Orientation.signs 45 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021312021a686a48194619495649164a461) = box36647_8_gram73_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021312021a686a48194619495649164a461 box36647_8_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021 box36647_8_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a19041 box36647_8_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x957095205097928690757083827380738792809270929072506250619041604182909286708382738792 box36647_8_gram73_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x9570952050979286907570838273807387928092709290725062 box36647_8_gram73_run32_eq (box36647_8_gram73_run40_eq)))))

def box36647_8_gram73 : Tree 11 := .close 45 0x95709520509792869075708382738073879280927092907250625061904160418290928670838273879280924051321092869864506286a1904160413120321082a58564816440515021312021a686a48194619495649164a461
private theorem box36647_8_gram73_checked : box36647_8_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram73_run (by decide +kernel)

def box36647_8_gram65 : Tree 11 := .split 4 0x61949154a4519541 4 6 (-122349429750259) box36647_8_gram66 box36647_8_gram73
private theorem box36647_8_gram65_checked : box36647_8_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram65_run box36647_8_gram65_left_eq box36647_8_gram65_right_eq box36647_8_gram66_checked box36647_8_gram73_checked

private def box36647_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram64_right.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a48194986491646154a462a4526452615265424251))).map Grid.toRows)
private def box36647_8_gram74_run0 : Option (Grid 11) := box36647_8_gram74_run0Rows.map Grid.ofRows
private theorem box36647_8_gram74_run0_eq : (box36647_8_gram64_right.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a48194986491646154a462a4526452615265424251)) = box36647_8_gram74_run0 := by decide +kernel

private def box36647_8_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram74_run0.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a481949864))).map Grid.toRows)
private def box36647_8_gram74_run8 : Option (Grid 11) := box36647_8_gram74_run8Rows.map Grid.ofRows
private theorem box36647_8_gram74_run8_eq : (box36647_8_gram74_run0.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a481949864)) = box36647_8_gram74_run8 := by decide +kernel

private def box36647_8_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram74_run8.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a1))).map Grid.toRows)
private def box36647_8_gram74_run16 : Option (Grid 11) := box36647_8_gram74_run16Rows.map Grid.ofRows
private theorem box36647_8_gram74_run16_eq : (box36647_8_gram74_run8.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a1)) = box36647_8_gram74_run16 := by decide +kernel

private def box36647_8_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram74_run16.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864))).map Grid.toRows)
private def box36647_8_gram74_run24 : Option (Grid 11) := box36647_8_gram74_run24Rows.map Grid.ofRows
private theorem box36647_8_gram74_run24_eq : (box36647_8_gram74_run16.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280925461904182a5a2659864)) = box36647_8_gram74_run24 := by decide +kernel

private def box36647_8_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram74_run24.bind (run row36647Orientation.signs 5 0x72107254715470547083))).map Grid.toRows)
private def box36647_8_gram74_run32 : Option (Grid 11) := box36647_8_gram74_run32Rows.map Grid.ofRows
private theorem box36647_8_gram74_run32_eq : (box36647_8_gram74_run24.bind (run row36647Orientation.signs 5 0x72107254715470547083)) = box36647_8_gram74_run32 := by decide +kernel

private theorem box36647_8_gram74_run : box36647_8_gram64_right.bind (run row36647Orientation.signs 37 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a48194986491646154a462a4526452615265424251) = box36647_8_gram74_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a48194986491646154a462a4526452615265424251 box36647_8_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a481949864 box36647_8_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a1 box36647_8_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x721072547154705470838792749280925461904182a5a2659864 box36647_8_gram74_run24_eq (box36647_8_gram74_run32_eq))))

def box36647_8_gram74 : Tree 11 := .close 37 0x721072547154705470838792749280925461904182a5a2659864856492649164925464526152654286a14051954150214265216586a48194986491646154a462a4526452615265424251
private theorem box36647_8_gram74_checked : box36647_8_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram74_run (by decide +kernel)

def box36647_8_gram64 : Tree 11 := .split 3 0xa26542656152 4 5 (21366643384856) box36647_8_gram65 box36647_8_gram74
private theorem box36647_8_gram64_checked : box36647_8_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram64_run box36647_8_gram64_left_eq box36647_8_gram64_right_eq box36647_8_gram65_checked box36647_8_gram74_checked

def box36647_8_gram60 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (46612339976207) box36647_8_gram61 box36647_8_gram64
theorem box36647_8_gram60_checked : box36647_8_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram60_run box36647_8_gram60_left_eq box36647_8_gram60_right_eq box36647_8_gram61_checked box36647_8_gram64_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
