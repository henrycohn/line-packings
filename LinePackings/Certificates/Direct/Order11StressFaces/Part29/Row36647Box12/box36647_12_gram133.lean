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
private def box36647_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram132_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_12_gram133_run0 : Option (Grid 11) := box36647_12_gram133_run0Rows.map Grid.ofRows
private theorem box36647_12_gram133_run0_eq : (box36647_12_gram132_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a2659564)) = box36647_12_gram133_run0 := by decide +kernel

private def box36647_12_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram133_run0.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram133_run8 : Option (Grid 11) := box36647_12_gram133_run8Rows.map Grid.ofRows
private theorem box36647_12_gram133_run8_eq : (box36647_12_gram133_run0.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram133_run8 := by decide +kernel

private theorem box36647_12_gram133_run : box36647_12_gram132_left.bind (run row36647Orientation.signs 9 0xa26565a2a26565a2a26565a261a5a2659564) = box36647_12_gram133_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa26565a2a26565a2a26565a261a5a2659564 box36647_12_gram133_run0_eq (box36647_12_gram133_run8_eq)

private def box36647_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram133_run8 0 0 4 5 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram133_left : Option (Grid 11) := box36647_12_gram133_leftRows.map Grid.ofRows
private theorem box36647_12_gram133_left_eq : splitChild? row36647Orientation.signs box36647_12_gram133_run8 0 0 4 5 (75534551577465) false = box36647_12_gram133_left := by decide +kernel

private def box36647_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram133_run8 0 0 4 5 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram133_right : Option (Grid 11) := box36647_12_gram133_rightRows.map Grid.ofRows
private theorem box36647_12_gram133_right_eq : splitChild? row36647Orientation.signs box36647_12_gram133_run8 0 0 4 5 (75534551577465) true = box36647_12_gram133_right := by decide +kernel

private def box36647_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram133_left.bind (run row36647Orientation.signs 8 0xa4524251216521a6615465a2a2656194915465a2))).map Grid.toRows)
private def box36647_12_gram134_run0 : Option (Grid 11) := box36647_12_gram134_run0Rows.map Grid.ofRows
private theorem box36647_12_gram134_run0_eq : (box36647_12_gram133_left.bind (run row36647Orientation.signs 8 0xa4524251216521a6615465a2a2656194915465a2)) = box36647_12_gram134_run0 := by decide +kernel

private def box36647_12_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram134_run0.bind (run row36647Orientation.signs 2 0xa4524251))).map Grid.toRows)
private def box36647_12_gram134_run8 : Option (Grid 11) := box36647_12_gram134_run8Rows.map Grid.ofRows
private theorem box36647_12_gram134_run8_eq : (box36647_12_gram134_run0.bind (run row36647Orientation.signs 2 0xa4524251)) = box36647_12_gram134_run8 := by decide +kernel

private theorem box36647_12_gram134_run : box36647_12_gram133_left.bind (run row36647Orientation.signs 10 0xa4524251216521a6615465a2a2656194915465a2) = box36647_12_gram134_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa4524251216521a6615465a2a2656194915465a2 box36647_12_gram134_run0_eq (box36647_12_gram134_run8_eq)

private def box36647_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram134_run8 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram134_left : Option (Grid 11) := box36647_12_gram134_leftRows.map Grid.ofRows
private theorem box36647_12_gram134_left_eq : splitChild? row36647Orientation.signs box36647_12_gram134_run8 0 0 4 6 (-174951694146126) false = box36647_12_gram134_left := by decide +kernel

private def box36647_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram134_run8 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram134_right : Option (Grid 11) := box36647_12_gram134_rightRows.map Grid.ofRows
private theorem box36647_12_gram134_right_eq : splitChild? row36647Orientation.signs box36647_12_gram134_run8 0 0 4 6 (-174951694146126) true = box36647_12_gram134_right := by decide +kernel

private def box36647_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram134_left.bind (run row36647Orientation.signs 3 0x502186949564))).map Grid.toRows)
private def box36647_12_gram135_run0 : Option (Grid 11) := box36647_12_gram135_run0Rows.map Grid.ofRows
private theorem box36647_12_gram135_run0_eq : (box36647_12_gram134_left.bind (run row36647Orientation.signs 3 0x502186949564)) = box36647_12_gram135_run0 := by decide +kernel

private theorem box36647_12_gram135_run : box36647_12_gram134_left.bind (run row36647Orientation.signs 3 0x502186949564) = box36647_12_gram135_run0 :=
  box36647_12_gram135_run0_eq

private def box36647_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram135_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram135_left : Option (Grid 11) := box36647_12_gram135_leftRows.map Grid.ofRows
private theorem box36647_12_gram135_left_eq : splitChild? row36647Orientation.signs box36647_12_gram135_run0 0 0 4 5 (63107408756382) false = box36647_12_gram135_left := by decide +kernel

private def box36647_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram135_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram135_right : Option (Grid 11) := box36647_12_gram135_rightRows.map Grid.ofRows
private theorem box36647_12_gram135_right_eq : splitChild? row36647Orientation.signs box36647_12_gram135_run0 0 0 4 5 (63107408756382) true = box36647_12_gram135_right := by decide +kernel

private def box36647_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram135_left.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052904150217495a4654265a165216595649154615442514051))).map Grid.toRows)
private def box36647_12_gram136_run0 : Option (Grid 11) := box36647_12_gram136_run0Rows.map Grid.ofRows
private theorem box36647_12_gram136_run0_eq : (box36647_12_gram135_left.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052904150217495a4654265a165216595649154615442514051)) = box36647_12_gram136_run0 := by decide +kernel

private def box36647_12_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram136_run0.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052904150217495a465))).map Grid.toRows)
private def box36647_12_gram136_run8 : Option (Grid 11) := box36647_12_gram136_run8Rows.map Grid.ofRows
private theorem box36647_12_gram136_run8_eq : (box36647_12_gram136_run0.bind (run row36647Orientation.signs 8 0x90a186a4a96492549154a0626052904150217495a465)) = box36647_12_gram136_run8 := by decide +kernel

private def box36647_12_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram136_run8.bind (run row36647Orientation.signs 3 0x90a186a4a964))).map Grid.toRows)
private def box36647_12_gram136_run16 : Option (Grid 11) := box36647_12_gram136_run16Rows.map Grid.ofRows
private theorem box36647_12_gram136_run16_eq : (box36647_12_gram136_run8.bind (run row36647Orientation.signs 3 0x90a186a4a964)) = box36647_12_gram136_run16 := by decide +kernel

private theorem box36647_12_gram136_run : box36647_12_gram135_left.bind (run row36647Orientation.signs 19 0x90a186a4a96492549154a0626052904150217495a4654265a165216595649154615442514051) = box36647_12_gram136_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x90a186a4a96492549154a0626052904150217495a4654265a165216595649154615442514051 box36647_12_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x90a186a4a96492549154a0626052904150217495a465 box36647_12_gram136_run8_eq (box36647_12_gram136_run16_eq))

private def box36647_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram136_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram136_left : Option (Grid 11) := box36647_12_gram136_leftRows.map Grid.ofRows
private theorem box36647_12_gram136_left_eq : splitChild? row36647Orientation.signs box36647_12_gram136_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram136_left := by decide +kernel

private def box36647_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram136_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram136_right : Option (Grid 11) := box36647_12_gram136_rightRows.map Grid.ofRows
private theorem box36647_12_gram136_right_eq : splitChild? row36647Orientation.signs box36647_12_gram136_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram136_right := by decide +kernel

private def box36647_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram136_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a182a9986492547254915474929265426586a48694a9649564))).map Grid.toRows)
private def box36647_12_gram137_run0 : Option (Grid 11) := box36647_12_gram137_run0Rows.map Grid.ofRows
private theorem box36647_12_gram137_run0_eq : (box36647_12_gram136_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a182a9986492547254915474929265426586a48694a9649564)) = box36647_12_gram137_run0 := by decide +kernel

private def box36647_12_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram137_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a182a9986492547254))).map Grid.toRows)
private def box36647_12_gram137_run8 : Option (Grid 11) := box36647_12_gram137_run8Rows.map Grid.ofRows
private theorem box36647_12_gram137_run8_eq : (box36647_12_gram137_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874290a182a9986492547254)) = box36647_12_gram137_run8 := by decide +kernel

private def box36647_12_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram137_run8.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_12_gram137_run16 : Option (Grid 11) := box36647_12_gram137_run16Rows.map Grid.ofRows
private theorem box36647_12_gram137_run16_eq : (box36647_12_gram137_run8.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_12_gram137_run16 := by decide +kernel

private theorem box36647_12_gram137_run : box36647_12_gram136_left.bind (run row36647Orientation.signs 21 0x7210725471547083749280929842874290a182a9986492547254915474929265426586a48694a9649564) = box36647_12_gram137_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x7210725471547083749280929842874290a182a9986492547254915474929265426586a48694a9649564 box36647_12_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547083749280929842874290a182a9986492547254 box36647_12_gram137_run8_eq (box36647_12_gram137_run16_eq))

def box36647_12_gram137 : Tree 11 := .close 21 0x7210725471547083749280929842874290a182a9986492547254915474929265426586a48694a9649564
private theorem box36647_12_gram137_checked : box36647_12_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram137_run (by decide +kernel)

private def box36647_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram136_right.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a165216586a4a964986495647654725461547492))).map Grid.toRows)
private def box36647_12_gram138_run0 : Option (Grid 11) := box36647_12_gram138_run0Rows.map Grid.ofRows
private theorem box36647_12_gram138_run0_eq : (box36647_12_gram136_right.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a165216586a4a964986495647654725461547492)) = box36647_12_gram138_run0 := by decide +kernel

private def box36647_12_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram138_run0.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a1652165))).map Grid.toRows)
private def box36647_12_gram138_run8 : Option (Grid 11) := box36647_12_gram138_run8Rows.map Grid.ofRows
private theorem box36647_12_gram138_run8_eq : (box36647_12_gram138_run0.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a1652165)) = box36647_12_gram138_run8 := by decide +kernel

private def box36647_12_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram138_run8.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a15021))).map Grid.toRows)
private def box36647_12_gram138_run16 : Option (Grid 11) := box36647_12_gram138_run16Rows.map Grid.ofRows
private theorem box36647_12_gram138_run16_eq : (box36647_12_gram138_run8.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a15021)) = box36647_12_gram138_run16 := by decide +kernel

private def box36647_12_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram138_run16.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254))).map Grid.toRows)
private def box36647_12_gram138_run24 : Option (Grid 11) := box36647_12_gram138_run24Rows.map Grid.ofRows
private theorem box36647_12_gram138_run24_eq : (box36647_12_gram138_run16.bind (run row36647Orientation.signs 8 0x40755074708380738792749280929072984290a1405182a9a96498649254)) = box36647_12_gram138_run24 := by decide +kernel

private def box36647_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram138_run24.bind (run row36647Orientation.signs 7 0x4075507470838073879274928092))).map Grid.toRows)
private def box36647_12_gram138_run32 : Option (Grid 11) := box36647_12_gram138_run32Rows.map Grid.ofRows
private theorem box36647_12_gram138_run32_eq : (box36647_12_gram138_run24.bind (run row36647Orientation.signs 7 0x4075507470838073879274928092)) = box36647_12_gram138_run32 := by decide +kernel

private theorem box36647_12_gram138_run : box36647_12_gram136_right.bind (run row36647Orientation.signs 39 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a165216586a4a964986495647654725461547492) = box36647_12_gram138_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a165216586a4a964986495647654725461547492 box36647_12_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a1652165 box36647_12_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a15021 box36647_12_gram138_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40755074708380738792749280929072984290a1405182a9a96498649254 box36647_12_gram138_run24_eq (box36647_12_gram138_run32_eq))))

def box36647_12_gram138 : Tree 11 := .close 39 0x40755074708380738792749280929072984290a1405182a9a96498649254725470837492a0626052874250a1502182a980a97496a46592654265a165216586a4a964986495647654725461547492
private theorem box36647_12_gram138_checked : box36647_12_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram138_run (by decide +kernel)

def box36647_12_gram136 : Tree 11 := .split 19 0x90a186a4a96492549154a0626052904150217495a4654265a165216595649154615442514051 4 6 (-187378836967209) box36647_12_gram137 box36647_12_gram138
private theorem box36647_12_gram136_checked : box36647_12_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram136_run box36647_12_gram136_left_eq box36647_12_gram136_right_eq box36647_12_gram137_checked box36647_12_gram138_checked

private def box36647_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram135_right.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052605190415021a465a165216595649154615442514051))).map Grid.toRows)
private def box36647_12_gram139_run0 : Option (Grid 11) := box36647_12_gram139_run0Rows.map Grid.ofRows
private theorem box36647_12_gram139_run0_eq : (box36647_12_gram135_right.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052605190415021a465a165216595649154615442514051)) = box36647_12_gram139_run0 := by decide +kernel

private def box36647_12_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram139_run0.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052605190415021))).map Grid.toRows)
private def box36647_12_gram139_run8 : Option (Grid 11) := box36647_12_gram139_run8Rows.map Grid.ofRows
private theorem box36647_12_gram139_run8_eq : (box36647_12_gram139_run0.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052605190415021)) = box36647_12_gram139_run8 := by decide +kernel

private theorem box36647_12_gram139_run : box36647_12_gram135_right.bind (run row36647Orientation.signs 16 0x86a4a9649154a0626052605190415021a465a165216595649154615442514051) = box36647_12_gram139_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x86a4a9649154a0626052605190415021a465a165216595649154615442514051 box36647_12_gram139_run0_eq (box36647_12_gram139_run8_eq)

private def box36647_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram139_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram139_left : Option (Grid 11) := box36647_12_gram139_leftRows.map Grid.ofRows
private theorem box36647_12_gram139_left_eq : splitChild? row36647Orientation.signs box36647_12_gram139_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram139_left := by decide +kernel

private def box36647_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram139_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram139_right : Option (Grid 11) := box36647_12_gram139_rightRows.map Grid.ofRows
private theorem box36647_12_gram139_right_eq : splitChild? row36647Orientation.signs box36647_12_gram139_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram139_right := by decide +kernel

private def box36647_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram139_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1))).map Grid.toRows)
private def box36647_12_gram140_run0 : Option (Grid 11) := box36647_12_gram140_run0Rows.map Grid.ofRows
private theorem box36647_12_gram140_run0_eq : (box36647_12_gram139_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1)) = box36647_12_gram140_run0 := by decide +kernel

private def box36647_12_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram140_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165))).map Grid.toRows)
private def box36647_12_gram140_run8 : Option (Grid 11) := box36647_12_gram140_run8Rows.map Grid.ofRows
private theorem box36647_12_gram140_run8_eq : (box36647_12_gram140_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165)) = box36647_12_gram140_run8 := by decide +kernel

private def box36647_12_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram140_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062))).map Grid.toRows)
private def box36647_12_gram140_run16 : Option (Grid 11) := box36647_12_gram140_run16Rows.map Grid.ofRows
private theorem box36647_12_gram140_run16_eq : (box36647_12_gram140_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062)) = box36647_12_gram140_run16 := by decide +kernel

private def box36647_12_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram140_run16.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165))).map Grid.toRows)
private def box36647_12_gram140_run24 : Option (Grid 11) := box36647_12_gram140_run24Rows.map Grid.ofRows
private theorem box36647_12_gram140_run24_eq : (box36647_12_gram140_run16.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a182a980a9a7657165)) = box36647_12_gram140_run24 := by decide +kernel

private def box36647_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram140_run24.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_12_gram140_run32 : Option (Grid 11) := box36647_12_gram140_run32Rows.map Grid.ofRows
private theorem box36647_12_gram140_run32_eq : (box36647_12_gram140_run24.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_12_gram140_run32 := by decide +kernel

private theorem box36647_12_gram140_run : box36647_12_gram139_left.bind (run row36647Orientation.signs 35 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1) = box36647_12_gram140_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1 box36647_12_gram140_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165 box36647_12_gram140_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062 box36647_12_gram140_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x72107254715470837492874270a182a980a9a7657165 box36647_12_gram140_run24_eq (box36647_12_gram140_run32_eq))))

def box36647_12_gram140 : Tree 11 := .close 35 0x72107254715470837492874270a182a980a9a7657165a964986476549254725471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1
private theorem box36647_12_gram140_checked : box36647_12_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram140_run (by decide +kernel)

private def box36647_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram139_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495a46592652165a96498649564615490a1))).map Grid.toRows)
private def box36647_12_gram141_run0 : Option (Grid 11) := box36647_12_gram141_run0Rows.map Grid.ofRows
private theorem box36647_12_gram141_run0_eq : (box36647_12_gram139_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495a46592652165a96498649564615490a1)) = box36647_12_gram141_run0 := by decide +kernel

private def box36647_12_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram141_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495))).map Grid.toRows)
private def box36647_12_gram141_run8 : Option (Grid 11) := box36647_12_gram141_run8Rows.map Grid.ofRows
private theorem box36647_12_gram141_run8_eq : (box36647_12_gram141_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495)) = box36647_12_gram141_run8 := by decide +kernel

private def box36647_12_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram141_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154))).map Grid.toRows)
private def box36647_12_gram141_run16 : Option (Grid 11) := box36647_12_gram141_run16Rows.map Grid.ofRows
private theorem box36647_12_gram141_run16_eq : (box36647_12_gram141_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a17021712082a9a9649264925472547154)) = box36647_12_gram141_run16 := by decide +kernel

private def box36647_12_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram141_run16.bind (run row36647Orientation.signs 6 0x8073809290729842874290a1))).map Grid.toRows)
private def box36647_12_gram141_run24 : Option (Grid 11) := box36647_12_gram141_run24Rows.map Grid.ofRows
private theorem box36647_12_gram141_run24_eq : (box36647_12_gram141_run16.bind (run row36647Orientation.signs 6 0x8073809290729842874290a1)) = box36647_12_gram141_run24 := by decide +kernel

private theorem box36647_12_gram141_run : box36647_12_gram139_right.bind (run row36647Orientation.signs 30 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495a46592652165a96498649564615490a1) = box36647_12_gram141_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495a46592652165a96498649564615490a1 box36647_12_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495 box36647_12_gram141_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8073809290729842874290a17021712082a9a9649264925472547154 box36647_12_gram141_run16_eq (box36647_12_gram141_run24_eq)))

def box36647_12_gram141 : Tree 11 := .close 30 0x8073809290729842874290a17021712082a9a9649264925472547154708374929842874282a980a942a67495a46592652165a96498649564615490a1
private theorem box36647_12_gram141_checked : box36647_12_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram141_run (by decide +kernel)

def box36647_12_gram139 : Tree 11 := .split 16 0x86a4a9649154a0626052605190415021a465a165216595649154615442514051 4 6 (-187378836967209) box36647_12_gram140 box36647_12_gram141
private theorem box36647_12_gram139_checked : box36647_12_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram139_run box36647_12_gram139_left_eq box36647_12_gram139_right_eq box36647_12_gram140_checked box36647_12_gram141_checked

def box36647_12_gram135 : Tree 11 := .split 3 0x502186949564 4 5 (63107408756382) box36647_12_gram136 box36647_12_gram139
private theorem box36647_12_gram135_checked : box36647_12_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram135_run box36647_12_gram135_left_eq box36647_12_gram135_right_eq box36647_12_gram136_checked box36647_12_gram139_checked

private def box36647_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram134_right.bind (run row36647Orientation.signs 8 0x925472547492954182a686a4916492549154a0626052a4615021a4654265a165216595646154))).map Grid.toRows)
private def box36647_12_gram142_run0 : Option (Grid 11) := box36647_12_gram142_run0Rows.map Grid.ofRows
private theorem box36647_12_gram142_run0_eq : (box36647_12_gram134_right.bind (run row36647Orientation.signs 8 0x925472547492954182a686a4916492549154a0626052a4615021a4654265a165216595646154)) = box36647_12_gram142_run0 := by decide +kernel

private def box36647_12_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram142_run0.bind (run row36647Orientation.signs 8 0x925472547492954182a686a4916492549154a0626052))).map Grid.toRows)
private def box36647_12_gram142_run8 : Option (Grid 11) := box36647_12_gram142_run8Rows.map Grid.ofRows
private theorem box36647_12_gram142_run8_eq : (box36647_12_gram142_run0.bind (run row36647Orientation.signs 8 0x925472547492954182a686a4916492549154a0626052)) = box36647_12_gram142_run8 := by decide +kernel

private def box36647_12_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram142_run8.bind (run row36647Orientation.signs 3 0x925472547492))).map Grid.toRows)
private def box36647_12_gram142_run16 : Option (Grid 11) := box36647_12_gram142_run16Rows.map Grid.ofRows
private theorem box36647_12_gram142_run16_eq : (box36647_12_gram142_run8.bind (run row36647Orientation.signs 3 0x925472547492)) = box36647_12_gram142_run16 := by decide +kernel

private theorem box36647_12_gram142_run : box36647_12_gram134_right.bind (run row36647Orientation.signs 19 0x925472547492954182a686a4916492549154a0626052a4615021a4654265a165216595646154) = box36647_12_gram142_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x925472547492954182a686a4916492549154a0626052a4615021a4654265a165216595646154 box36647_12_gram142_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x925472547492954182a686a4916492549154a0626052 box36647_12_gram142_run8_eq (box36647_12_gram142_run16_eq))

private def box36647_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram142_run16 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram142_left : Option (Grid 11) := box36647_12_gram142_leftRows.map Grid.ofRows
private theorem box36647_12_gram142_left_eq : splitChild? row36647Orientation.signs box36647_12_gram142_run16 0 0 4 5 (63107408756382) false = box36647_12_gram142_left := by decide +kernel

private def box36647_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram142_run16 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram142_right : Option (Grid 11) := box36647_12_gram142_rightRows.map Grid.ofRows
private theorem box36647_12_gram142_right_eq : splitChild? row36647Orientation.signs box36647_12_gram142_run16 0 0 4 5 (63107408756382) true = box36647_12_gram142_right := by decide +kernel

private def box36647_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram142_left.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492a062a452954260a150a1645142514051))).map Grid.toRows)
private def box36647_12_gram143_run0 : Option (Grid 11) := box36647_12_gram143_run0Rows.map Grid.ofRows
private theorem box36647_12_gram143_run0_eq : (box36647_12_gram142_left.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492a062a452954260a150a1645142514051)) = box36647_12_gram143_run0 := by decide +kernel

private def box36647_12_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram143_run0.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492))).map Grid.toRows)
private def box36647_12_gram143_run8 : Option (Grid 11) := box36647_12_gram143_run8Rows.map Grid.ofRows
private theorem box36647_12_gram143_run8_eq : (box36647_12_gram143_run0.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492)) = box36647_12_gram143_run8 := by decide +kernel

private def box36647_12_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram143_run8.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a964))).map Grid.toRows)
private def box36647_12_gram143_run16 : Option (Grid 11) := box36647_12_gram143_run16Rows.map Grid.ofRows
private theorem box36647_12_gram143_run16_eq : (box36647_12_gram143_run8.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a140519041502182a94265a1652165a964)) = box36647_12_gram143_run16 := by decide +kernel

private def box36647_12_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram143_run16.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a1))).map Grid.toRows)
private def box36647_12_gram143_run24 : Option (Grid 11) := box36647_12_gram143_run24Rows.map Grid.ofRows
private theorem box36647_12_gram143_run24_eq : (box36647_12_gram143_run16.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a1)) = box36647_12_gram143_run24 := by decide +kernel

private theorem box36647_12_gram143_run : box36647_12_gram142_left.bind (run row36647Orientation.signs 32 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492a062a452954260a150a1645142514051) = box36647_12_gram143_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492a062a452954260a150a1645142514051 box36647_12_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492 box36647_12_gram143_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x407550747083879274928092984290a140519041502182a94265a1652165a964 box36647_12_gram143_run16_eq (box36647_12_gram143_run24_eq)))

def box36647_12_gram143 : Tree 11 := .close 32 0x407550747083879274928092984290a140519041502182a94265a1652165a96498649264916492547254915461547492a062a452954260a150a1645142514051
private theorem box36647_12_gram143_checked : box36647_12_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram143_run (by decide +kernel)

private def box36647_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram142_right.bind (run row36647Orientation.signs 4 0xa652654161a56541))).map Grid.toRows)
private def box36647_12_gram144_run0 : Option (Grid 11) := box36647_12_gram144_run0Rows.map Grid.ofRows
private theorem box36647_12_gram144_run0_eq : (box36647_12_gram142_right.bind (run row36647Orientation.signs 4 0xa652654161a56541)) = box36647_12_gram144_run0 := by decide +kernel

private theorem box36647_12_gram144_run : box36647_12_gram142_right.bind (run row36647Orientation.signs 4 0xa652654161a56541) = box36647_12_gram144_run0 :=
  box36647_12_gram144_run0_eq

def box36647_12_gram144 : Tree 11 := .close 4 0xa652654161a56541
private theorem box36647_12_gram144_checked : box36647_12_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram144_run (by decide +kernel)

def box36647_12_gram142 : Tree 11 := .split 19 0x925472547492954182a686a4916492549154a0626052a4615021a4654265a165216595646154 4 5 (63107408756382) box36647_12_gram143 box36647_12_gram144
private theorem box36647_12_gram142_checked : box36647_12_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram142_run box36647_12_gram142_left_eq box36647_12_gram142_right_eq box36647_12_gram143_checked box36647_12_gram144_checked

def box36647_12_gram134 : Tree 11 := .split 10 0xa4524251216521a6615465a2a2656194915465a2 4 6 (-174951694146126) box36647_12_gram135 box36647_12_gram142
private theorem box36647_12_gram134_checked : box36647_12_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram133_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram134_run box36647_12_gram134_left_eq box36647_12_gram134_right_eq box36647_12_gram135_checked box36647_12_gram142_checked

private def box36647_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram133_right.bind (run row36647Orientation.signs 8 0xa4524251216521a5a165615421a66194915465a29564))).map Grid.toRows)
private def box36647_12_gram145_run0 : Option (Grid 11) := box36647_12_gram145_run0Rows.map Grid.ofRows
private theorem box36647_12_gram145_run0_eq : (box36647_12_gram133_right.bind (run row36647Orientation.signs 8 0xa4524251216521a5a165615421a66194915465a29564)) = box36647_12_gram145_run0 := by decide +kernel

private def box36647_12_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram145_run0.bind (run row36647Orientation.signs 3 0xa45242512165))).map Grid.toRows)
private def box36647_12_gram145_run8 : Option (Grid 11) := box36647_12_gram145_run8Rows.map Grid.ofRows
private theorem box36647_12_gram145_run8_eq : (box36647_12_gram145_run0.bind (run row36647Orientation.signs 3 0xa45242512165)) = box36647_12_gram145_run8 := by decide +kernel

private theorem box36647_12_gram145_run : box36647_12_gram133_right.bind (run row36647Orientation.signs 11 0xa4524251216521a5a165615421a66194915465a29564) = box36647_12_gram145_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa4524251216521a5a165615421a66194915465a29564 box36647_12_gram145_run0_eq (box36647_12_gram145_run8_eq)

private def box36647_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram145_run8 0 0 4 6 (-179305805937918) false).map Grid.toRows)
private def box36647_12_gram145_left : Option (Grid 11) := box36647_12_gram145_leftRows.map Grid.ofRows
private theorem box36647_12_gram145_left_eq : splitChild? row36647Orientation.signs box36647_12_gram145_run8 0 0 4 6 (-179305805937918) false = box36647_12_gram145_left := by decide +kernel

private def box36647_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram145_run8 0 0 4 6 (-179305805937918) true).map Grid.toRows)
private def box36647_12_gram145_right : Option (Grid 11) := box36647_12_gram145_rightRows.map Grid.ofRows
private theorem box36647_12_gram145_right_eq : splitChild? row36647Orientation.signs box36647_12_gram145_run8 0 0 4 6 (-179305805937918) true = box36647_12_gram145_right := by decide +kernel

private def box36647_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram145_left.bind (run row36647Orientation.signs 7 0x9041915440515021749586949564))).map Grid.toRows)
private def box36647_12_gram146_run0 : Option (Grid 11) := box36647_12_gram146_run0Rows.map Grid.ofRows
private theorem box36647_12_gram146_run0_eq : (box36647_12_gram145_left.bind (run row36647Orientation.signs 7 0x9041915440515021749586949564)) = box36647_12_gram146_run0 := by decide +kernel

private theorem box36647_12_gram146_run : box36647_12_gram145_left.bind (run row36647Orientation.signs 7 0x9041915440515021749586949564) = box36647_12_gram146_run0 :=
  box36647_12_gram146_run0_eq

private def box36647_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram146_run0 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram146_left : Option (Grid 11) := box36647_12_gram146_leftRows.map Grid.ofRows
private theorem box36647_12_gram146_left_eq : splitChild? row36647Orientation.signs box36647_12_gram146_run0 0 0 4 5 (87961694398547) false = box36647_12_gram146_left := by decide +kernel

private def box36647_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram146_run0 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram146_right : Option (Grid 11) := box36647_12_gram146_rightRows.map Grid.ofRows
private theorem box36647_12_gram146_right_eq : splitChild? row36647Orientation.signs box36647_12_gram146_run0 0 0 4 5 (87961694398547) true = box36647_12_gram146_right := by decide +kernel

private def box36647_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram146_left.bind (run row36647Orientation.signs 8 0x86a4a9649154a062605260515021a465a1652165956461544251))).map Grid.toRows)
private def box36647_12_gram147_run0 : Option (Grid 11) := box36647_12_gram147_run0Rows.map Grid.ofRows
private theorem box36647_12_gram147_run0_eq : (box36647_12_gram146_left.bind (run row36647Orientation.signs 8 0x86a4a9649154a062605260515021a465a1652165956461544251)) = box36647_12_gram147_run0 := by decide +kernel

private def box36647_12_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram147_run0.bind (run row36647Orientation.signs 5 0x86a4a9649154a0626052))).map Grid.toRows)
private def box36647_12_gram147_run8 : Option (Grid 11) := box36647_12_gram147_run8Rows.map Grid.ofRows
private theorem box36647_12_gram147_run8_eq : (box36647_12_gram147_run0.bind (run row36647Orientation.signs 5 0x86a4a9649154a0626052)) = box36647_12_gram147_run8 := by decide +kernel

private theorem box36647_12_gram147_run : box36647_12_gram146_left.bind (run row36647Orientation.signs 13 0x86a4a9649154a062605260515021a465a1652165956461544251) = box36647_12_gram147_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x86a4a9649154a062605260515021a465a1652165956461544251 box36647_12_gram147_run0_eq (box36647_12_gram147_run8_eq)

private def box36647_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram147_run8 0 0 4 6 (-189555892863105) false).map Grid.toRows)
private def box36647_12_gram147_left : Option (Grid 11) := box36647_12_gram147_leftRows.map Grid.ofRows
private theorem box36647_12_gram147_left_eq : splitChild? row36647Orientation.signs box36647_12_gram147_run8 0 0 4 6 (-189555892863105) false = box36647_12_gram147_left := by decide +kernel

private def box36647_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram147_run8 0 0 4 6 (-189555892863105) true).map Grid.toRows)
private def box36647_12_gram147_right : Option (Grid 11) := box36647_12_gram147_rightRows.map Grid.ofRows
private theorem box36647_12_gram147_right_eq : splitChild? row36647Orientation.signs box36647_12_gram147_run8 0 0 4 6 (-189555892863105) true = box36647_12_gram147_right := by decide +kernel

private def box36647_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram147_left.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120715470837492874250a182a980a942a67495a4659265a96498649564a06290a160a1))).map Grid.toRows)
private def box36647_12_gram148_run0 : Option (Grid 11) := box36647_12_gram148_run0Rows.map Grid.ofRows
private theorem box36647_12_gram148_run0_eq : (box36647_12_gram147_left.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120715470837492874250a182a980a942a67495a4659265a96498649564a06290a160a1)) = box36647_12_gram148_run0 := by decide +kernel

private def box36647_12_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram148_run0.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120715470837492874250a182a980a942a67495))).map Grid.toRows)
private def box36647_12_gram148_run8 : Option (Grid 11) := box36647_12_gram148_run8Rows.map Grid.ofRows
private theorem box36647_12_gram148_run8_eq : (box36647_12_gram148_run0.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120715470837492874250a182a980a942a67495)) = box36647_12_gram148_run8 := by decide +kernel

private def box36647_12_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram148_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171207154))).map Grid.toRows)
private def box36647_12_gram148_run16 : Option (Grid 11) := box36647_12_gram148_run16Rows.map Grid.ofRows
private theorem box36647_12_gram148_run16_eq : (box36647_12_gram148_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171207154)) = box36647_12_gram148_run16 := by decide +kernel

private def box36647_12_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram148_run16.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_12_gram148_run24 : Option (Grid 11) := box36647_12_gram148_run24Rows.map Grid.ofRows
private theorem box36647_12_gram148_run24_eq : (box36647_12_gram148_run16.bind (run row36647Orientation.signs 1 0x8073)) = box36647_12_gram148_run24 := by decide +kernel

private theorem box36647_12_gram148_run : box36647_12_gram147_left.bind (run row36647Orientation.signs 25 0x80738072874270424071745140517120715470837492874250a182a980a942a67495a4659265a96498649564a06290a160a1) = box36647_12_gram148_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x80738072874270424071745140517120715470837492874250a182a980a942a67495a4659265a96498649564a06290a160a1 box36647_12_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x80738072874270424071745140517120715470837492874250a182a980a942a67495 box36647_12_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x807380728742704240717451405171207154 box36647_12_gram148_run16_eq (box36647_12_gram148_run24_eq)))

def box36647_12_gram148 : Tree 11 := .close 25 0x80738072874270424071745140517120715470837492874250a182a980a942a67495a4659265a96498649564a06290a160a1
private theorem box36647_12_gram148_checked : box36647_12_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram148_run (by decide +kernel)

private def box36647_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram147_right.bind (run row36647Orientation.signs 8 0x72107254715470837492874282a980a942a67495a4659265a96498649564a06290a160a1))).map Grid.toRows)
private def box36647_12_gram149_run0 : Option (Grid 11) := box36647_12_gram149_run0Rows.map Grid.ofRows
private theorem box36647_12_gram149_run0_eq : (box36647_12_gram147_right.bind (run row36647Orientation.signs 8 0x72107254715470837492874282a980a942a67495a4659265a96498649564a06290a160a1)) = box36647_12_gram149_run0 := by decide +kernel

private def box36647_12_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram149_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874282a980a942a67495))).map Grid.toRows)
private def box36647_12_gram149_run8 : Option (Grid 11) := box36647_12_gram149_run8Rows.map Grid.ofRows
private theorem box36647_12_gram149_run8_eq : (box36647_12_gram149_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874282a980a942a67495)) = box36647_12_gram149_run8 := by decide +kernel

private def box36647_12_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram149_run8.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_12_gram149_run16 : Option (Grid 11) := box36647_12_gram149_run16Rows.map Grid.ofRows
private theorem box36647_12_gram149_run16_eq : (box36647_12_gram149_run8.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_12_gram149_run16 := by decide +kernel

private theorem box36647_12_gram149_run : box36647_12_gram147_right.bind (run row36647Orientation.signs 18 0x72107254715470837492874282a980a942a67495a4659265a96498649564a06290a160a1) = box36647_12_gram149_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x72107254715470837492874282a980a942a67495a4659265a96498649564a06290a160a1 box36647_12_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470837492874282a980a942a67495 box36647_12_gram149_run8_eq (box36647_12_gram149_run16_eq))

def box36647_12_gram149 : Tree 11 := .close 18 0x72107254715470837492874282a980a942a67495a4659265a96498649564a06290a160a1
private theorem box36647_12_gram149_checked : box36647_12_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram149_run (by decide +kernel)

def box36647_12_gram147 : Tree 11 := .split 13 0x86a4a9649154a062605260515021a465a1652165956461544251 4 6 (-189555892863105) box36647_12_gram148 box36647_12_gram149
private theorem box36647_12_gram147_checked : box36647_12_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram146_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram147_run box36647_12_gram147_left_eq box36647_12_gram147_right_eq box36647_12_gram148_checked box36647_12_gram149_checked

private def box36647_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram146_right.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a17492a06292a686a4a964915460525021a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_12_gram150_run0 : Option (Grid 11) := box36647_12_gram150_run0Rows.map Grid.ofRows
private theorem box36647_12_gram150_run0_eq : (box36647_12_gram146_right.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a17492a06292a686a4a964915460525021a4654265a1652165956461544251)) = box36647_12_gram150_run0 := by decide +kernel

private def box36647_12_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram150_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a17492a06292a686a4a96491546052))).map Grid.toRows)
private def box36647_12_gram150_run8 : Option (Grid 11) := box36647_12_gram150_run8Rows.map Grid.ofRows
private theorem box36647_12_gram150_run8_eq : (box36647_12_gram150_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a17492a06292a686a4a96491546052)) = box36647_12_gram150_run8 := by decide +kernel

private def box36647_12_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram150_run8.bind (run row36647Orientation.signs 5 0xa06260a1a06260a1a062))).map Grid.toRows)
private def box36647_12_gram150_run16 : Option (Grid 11) := box36647_12_gram150_run16Rows.map Grid.ofRows
private theorem box36647_12_gram150_run16_eq : (box36647_12_gram150_run8.bind (run row36647Orientation.signs 5 0xa06260a1a06260a1a062)) = box36647_12_gram150_run16 := by decide +kernel

private theorem box36647_12_gram150_run : box36647_12_gram146_right.bind (run row36647Orientation.signs 21 0xa06260a1a06260a1a06260a17492a06292a686a4a964915460525021a4654265a1652165956461544251) = box36647_12_gram150_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa06260a1a06260a1a06260a17492a06292a686a4a964915460525021a4654265a1652165956461544251 box36647_12_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa06260a1a06260a1a06260a17492a06292a686a4a96491546052 box36647_12_gram150_run8_eq (box36647_12_gram150_run16_eq))

private def box36647_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram150_run16 0 0 4 6 (-189555892863105) false).map Grid.toRows)
private def box36647_12_gram150_left : Option (Grid 11) := box36647_12_gram150_leftRows.map Grid.ofRows
private theorem box36647_12_gram150_left_eq : splitChild? row36647Orientation.signs box36647_12_gram150_run16 0 0 4 6 (-189555892863105) false = box36647_12_gram150_left := by decide +kernel

private def box36647_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram150_run16 0 0 4 6 (-189555892863105) true).map Grid.toRows)
private def box36647_12_gram150_right : Option (Grid 11) := box36647_12_gram150_rightRows.map Grid.ofRows
private theorem box36647_12_gram150_right_eq : splitChild? row36647Orientation.signs box36647_12_gram150_run16 0 0 4 6 (-189555892863105) true = box36647_12_gram150_right := by decide +kernel

private def box36647_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram150_left.bind (run row36647Orientation.signs 8 0x6594957474927451712092a6a96470838742704240a1405182a980a9a4659265a96498649564a06290a160a1))).map Grid.toRows)
private def box36647_12_gram151_run0 : Option (Grid 11) := box36647_12_gram151_run0Rows.map Grid.ofRows
private theorem box36647_12_gram151_run0_eq : (box36647_12_gram150_left.bind (run row36647Orientation.signs 8 0x6594957474927451712092a6a96470838742704240a1405182a980a9a4659265a96498649564a06290a160a1)) = box36647_12_gram151_run0 := by decide +kernel

private def box36647_12_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram151_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092a6a96470838742704240a1405182a980a9))).map Grid.toRows)
private def box36647_12_gram151_run8 : Option (Grid 11) := box36647_12_gram151_run8Rows.map Grid.ofRows
private theorem box36647_12_gram151_run8_eq : (box36647_12_gram151_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092a6a96470838742704240a1405182a980a9)) = box36647_12_gram151_run8 := by decide +kernel

private def box36647_12_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram151_run8.bind (run row36647Orientation.signs 6 0x6594957474927451712092a6))).map Grid.toRows)
private def box36647_12_gram151_run16 : Option (Grid 11) := box36647_12_gram151_run16Rows.map Grid.ofRows
private theorem box36647_12_gram151_run16_eq : (box36647_12_gram151_run8.bind (run row36647Orientation.signs 6 0x6594957474927451712092a6)) = box36647_12_gram151_run16 := by decide +kernel

private theorem box36647_12_gram151_run : box36647_12_gram150_left.bind (run row36647Orientation.signs 22 0x6594957474927451712092a6a96470838742704240a1405182a980a9a4659265a96498649564a06290a160a1) = box36647_12_gram151_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x6594957474927451712092a6a96470838742704240a1405182a980a9a4659265a96498649564a06290a160a1 box36647_12_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x6594957474927451712092a6a96470838742704240a1405182a980a9 box36647_12_gram151_run8_eq (box36647_12_gram151_run16_eq))

def box36647_12_gram151 : Tree 11 := .close 22 0x6594957474927451712092a6a96470838742704240a1405182a980a9a4659265a96498649564a06290a160a1
private theorem box36647_12_gram151_checked : box36647_12_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram150_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram151_run (by decide +kernel)

private def box36647_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram150_right.bind (run row36647Orientation.signs 8 0x4075507470837492874280424051502182a980a942a692652165a96498649564615490a1))).map Grid.toRows)
private def box36647_12_gram152_run0 : Option (Grid 11) := box36647_12_gram152_run0Rows.map Grid.ofRows
private theorem box36647_12_gram152_run0_eq : (box36647_12_gram150_right.bind (run row36647Orientation.signs 8 0x4075507470837492874280424051502182a980a942a692652165a96498649564615490a1)) = box36647_12_gram152_run0 := by decide +kernel

private def box36647_12_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram152_run0.bind (run row36647Orientation.signs 8 0x4075507470837492874280424051502182a980a9))).map Grid.toRows)
private def box36647_12_gram152_run8 : Option (Grid 11) := box36647_12_gram152_run8Rows.map Grid.ofRows
private theorem box36647_12_gram152_run8_eq : (box36647_12_gram152_run0.bind (run row36647Orientation.signs 8 0x4075507470837492874280424051502182a980a9)) = box36647_12_gram152_run8 := by decide +kernel

private def box36647_12_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram152_run8.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_12_gram152_run16 : Option (Grid 11) := box36647_12_gram152_run16Rows.map Grid.ofRows
private theorem box36647_12_gram152_run16_eq : (box36647_12_gram152_run8.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_12_gram152_run16 := by decide +kernel

private theorem box36647_12_gram152_run : box36647_12_gram150_right.bind (run row36647Orientation.signs 18 0x4075507470837492874280424051502182a980a942a692652165a96498649564615490a1) = box36647_12_gram152_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x4075507470837492874280424051502182a980a942a692652165a96498649564615490a1 box36647_12_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4075507470837492874280424051502182a980a9 box36647_12_gram152_run8_eq (box36647_12_gram152_run16_eq))

def box36647_12_gram152 : Tree 11 := .close 18 0x4075507470837492874280424051502182a980a942a692652165a96498649564615490a1
private theorem box36647_12_gram152_checked : box36647_12_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram150_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram152_run (by decide +kernel)

def box36647_12_gram150 : Tree 11 := .split 21 0xa06260a1a06260a1a06260a17492a06292a686a4a964915460525021a4654265a1652165956461544251 4 6 (-189555892863105) box36647_12_gram151 box36647_12_gram152
private theorem box36647_12_gram150_checked : box36647_12_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram146_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram150_run box36647_12_gram150_left_eq box36647_12_gram150_right_eq box36647_12_gram151_checked box36647_12_gram152_checked

def box36647_12_gram146 : Tree 11 := .split 7 0x9041915440515021749586949564 4 5 (87961694398547) box36647_12_gram147 box36647_12_gram150
private theorem box36647_12_gram146_checked : box36647_12_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram146_run box36647_12_gram146_left_eq box36647_12_gram146_right_eq box36647_12_gram147_checked box36647_12_gram150_checked

private def box36647_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram145_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_12_gram153_run0 : Option (Grid 11) := box36647_12_gram153_run0Rows.map Grid.ofRows
private theorem box36647_12_gram153_run0_eq : (box36647_12_gram145_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_12_gram153_run0 := by decide +kernel

private theorem box36647_12_gram153_run : box36647_12_gram145_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_12_gram153_run0 :=
  box36647_12_gram153_run0_eq

def box36647_12_gram153 : Tree 11 := .close 1 0x6541
private theorem box36647_12_gram153_checked : box36647_12_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram153_run (by decide +kernel)

def box36647_12_gram145 : Tree 11 := .split 11 0xa4524251216521a5a165615421a66194915465a29564 4 6 (-179305805937918) box36647_12_gram146 box36647_12_gram153
private theorem box36647_12_gram145_checked : box36647_12_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram133_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram145_run box36647_12_gram145_left_eq box36647_12_gram145_right_eq box36647_12_gram146_checked box36647_12_gram153_checked

def box36647_12_gram133 : Tree 11 := .split 9 0xa26565a2a26565a2a26565a261a5a2659564 4 5 (75534551577465) box36647_12_gram134 box36647_12_gram145
theorem box36647_12_gram133_checked : box36647_12_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram133_run box36647_12_gram133_left_eq box36647_12_gram133_right_eq box36647_12_gram134_checked box36647_12_gram145_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
