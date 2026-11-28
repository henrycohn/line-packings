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
private def box36647_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram120_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_11_gram121_run0 : Option (Grid 11) := box36647_11_gram121_run0Rows.map Grid.ofRows
private theorem box36647_11_gram121_run0_eq : (box36647_11_gram120_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a2659564)) = box36647_11_gram121_run0 := by decide +kernel

private def box36647_11_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram121_run0.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram121_run8 : Option (Grid 11) := box36647_11_gram121_run8Rows.map Grid.ofRows
private theorem box36647_11_gram121_run8_eq : (box36647_11_gram121_run0.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram121_run8 := by decide +kernel

private theorem box36647_11_gram121_run : box36647_11_gram120_left.bind (run row36647Orientation.signs 9 0xa26565a2a26565a2a26565a261a5a2659564) = box36647_11_gram121_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa26565a2a26565a2a26565a261a5a2659564 box36647_11_gram121_run0_eq (box36647_11_gram121_run8_eq)

private def box36647_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram121_run8 0 0 4 5 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram121_left : Option (Grid 11) := box36647_11_gram121_leftRows.map Grid.ofRows
private theorem box36647_11_gram121_left_eq : splitChild? row36647Orientation.signs box36647_11_gram121_run8 0 0 4 5 (74612961007904) false = box36647_11_gram121_left := by decide +kernel

private def box36647_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram121_run8 0 0 4 5 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram121_right : Option (Grid 11) := box36647_11_gram121_rightRows.map Grid.ofRows
private theorem box36647_11_gram121_right_eq : splitChild? row36647Orientation.signs box36647_11_gram121_run8 0 0 4 5 (74612961007904) true = box36647_11_gram121_right := by decide +kernel

private def box36647_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram121_left.bind (run row36647Orientation.signs 8 0xa4524251216521a5a165615465a221a6a2656194915465a2))).map Grid.toRows)
private def box36647_11_gram122_run0 : Option (Grid 11) := box36647_11_gram122_run0Rows.map Grid.ofRows
private theorem box36647_11_gram122_run0_eq : (box36647_11_gram121_left.bind (run row36647Orientation.signs 8 0xa4524251216521a5a165615465a221a6a2656194915465a2)) = box36647_11_gram122_run0 := by decide +kernel

private def box36647_11_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram122_run0.bind (run row36647Orientation.signs 4 0xa4524251216521a5))).map Grid.toRows)
private def box36647_11_gram122_run8 : Option (Grid 11) := box36647_11_gram122_run8Rows.map Grid.ofRows
private theorem box36647_11_gram122_run8_eq : (box36647_11_gram122_run0.bind (run row36647Orientation.signs 4 0xa4524251216521a5)) = box36647_11_gram122_run8 := by decide +kernel

private theorem box36647_11_gram122_run : box36647_11_gram121_left.bind (run row36647Orientation.signs 12 0xa4524251216521a5a165615465a221a6a2656194915465a2) = box36647_11_gram122_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa4524251216521a5a165615465a221a6a2656194915465a2 box36647_11_gram122_run0_eq (box36647_11_gram122_run8_eq)

private def box36647_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram122_run8 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram122_left : Option (Grid 11) := box36647_11_gram122_leftRows.map Grid.ofRows
private theorem box36647_11_gram122_left_eq : splitChild? row36647Orientation.signs box36647_11_gram122_run8 0 0 4 6 (-174423483979418) false = box36647_11_gram122_left := by decide +kernel

private def box36647_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram122_run8 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram122_right : Option (Grid 11) := box36647_11_gram122_rightRows.map Grid.ofRows
private theorem box36647_11_gram122_right_eq : splitChild? row36647Orientation.signs box36647_11_gram122_run8 0 0 4 6 (-174423483979418) true = box36647_11_gram122_right := by decide +kernel

private def box36647_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram122_left.bind (run row36647Orientation.signs 4 0x5021749586949564))).map Grid.toRows)
private def box36647_11_gram123_run0 : Option (Grid 11) := box36647_11_gram123_run0Rows.map Grid.ofRows
private theorem box36647_11_gram123_run0_eq : (box36647_11_gram122_left.bind (run row36647Orientation.signs 4 0x5021749586949564)) = box36647_11_gram123_run0 := by decide +kernel

private theorem box36647_11_gram123_run : box36647_11_gram122_left.bind (run row36647Orientation.signs 4 0x5021749586949564) = box36647_11_gram123_run0 :=
  box36647_11_gram123_run0_eq

private def box36647_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram123_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram123_left : Option (Grid 11) := box36647_11_gram123_leftRows.map Grid.ofRows
private theorem box36647_11_gram123_left_eq : splitChild? row36647Orientation.signs box36647_11_gram123_run0 0 0 4 5 (62136645636465) false = box36647_11_gram123_left := by decide +kernel

private def box36647_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram123_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram123_right : Option (Grid 11) := box36647_11_gram123_rightRows.map Grid.ofRows
private theorem box36647_11_gram123_right_eq : splitChild? row36647Orientation.signs box36647_11_gram123_run0 0 0 4 5 (62136645636465) true = box36647_11_gram123_right := by decide +kernel

private def box36647_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram123_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a4654265a165216595649154615442514051))).map Grid.toRows)
private def box36647_11_gram124_run0 : Option (Grid 11) := box36647_11_gram124_run0Rows.map Grid.ofRows
private theorem box36647_11_gram124_run0_eq : (box36647_11_gram123_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a4654265a165216595649154615442514051)) = box36647_11_gram124_run0 := by decide +kernel

private def box36647_11_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram124_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a465))).map Grid.toRows)
private def box36647_11_gram124_run8 : Option (Grid 11) := box36647_11_gram124_run8Rows.map Grid.ofRows
private theorem box36647_11_gram124_run8_eq : (box36647_11_gram124_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a465)) = box36647_11_gram124_run8 := by decide +kernel

private def box36647_11_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram124_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a964))).map Grid.toRows)
private def box36647_11_gram124_run16 : Option (Grid 11) := box36647_11_gram124_run16Rows.map Grid.ofRows
private theorem box36647_11_gram124_run16_eq : (box36647_11_gram124_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749290a186a4a964)) = box36647_11_gram124_run16 := by decide +kernel

private def box36647_11_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram124_run16.bind (run row36647Orientation.signs 3 0x725474927254))).map Grid.toRows)
private def box36647_11_gram124_run24 : Option (Grid 11) := box36647_11_gram124_run24Rows.map Grid.ofRows
private theorem box36647_11_gram124_run24_eq : (box36647_11_gram124_run16.bind (run row36647Orientation.signs 3 0x725474927254)) = box36647_11_gram124_run24 := by decide +kernel

private theorem box36647_11_gram124_run : box36647_11_gram123_left.bind (run row36647Orientation.signs 27 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a4654265a165216595649154615442514051) = box36647_11_gram124_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a4654265a165216595649154615442514051 box36647_11_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a465 box36647_11_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x7254749272547492725474927254749290a186a4a964 box36647_11_gram124_run16_eq (box36647_11_gram124_run24_eq)))

private def box36647_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram124_run24 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram124_left : Option (Grid 11) := box36647_11_gram124_leftRows.map Grid.ofRows
private theorem box36647_11_gram124_left_eq : splitChild? row36647Orientation.signs box36647_11_gram124_run24 0 0 4 6 (-186899799350857) false = box36647_11_gram124_left := by decide +kernel

private def box36647_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram124_run24 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram124_right : Option (Grid 11) := box36647_11_gram124_rightRows.map Grid.ofRows
private theorem box36647_11_gram124_right_eq : splitChild? row36647Orientation.signs box36647_11_gram124_run24 0 0 4 6 (-186899799350857) true = box36647_11_gram124_right := by decide +kernel

private def box36647_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram124_left.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265216586a48694a9649864956461547492))).map Grid.toRows)
private def box36647_11_gram125_run0 : Option (Grid 11) := box36647_11_gram125_run0Rows.map Grid.ofRows
private theorem box36647_11_gram125_run0_eq : (box36647_11_gram124_left.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265216586a48694a9649864956461547492)) = box36647_11_gram125_run0 := by decide +kernel

private def box36647_11_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram125_run0.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265))).map Grid.toRows)
private def box36647_11_gram125_run8 : Option (Grid 11) := box36647_11_gram125_run8Rows.map Grid.ofRows
private theorem box36647_11_gram125_run8_eq : (box36647_11_gram125_run0.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265)) = box36647_11_gram125_run8 := by decide +kernel

private def box36647_11_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram125_run8.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a9649864765492547254708374928742))).map Grid.toRows)
private def box36647_11_gram125_run16 : Option (Grid 11) := box36647_11_gram125_run16Rows.map Grid.ofRows
private theorem box36647_11_gram125_run16_eq : (box36647_11_gram125_run8.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a9649864765492547254708374928742)) = box36647_11_gram125_run16 := by decide +kernel

private def box36647_11_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram125_run16.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9))).map Grid.toRows)
private def box36647_11_gram125_run24 : Option (Grid 11) := box36647_11_gram125_run24Rows.map Grid.ofRows
private theorem box36647_11_gram125_run24_eq : (box36647_11_gram125_run16.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9)) = box36647_11_gram125_run24 := by decide +kernel

private def box36647_11_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram125_run24.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492809290726072))).map Grid.toRows)
private def box36647_11_gram125_run32 : Option (Grid 11) := box36647_11_gram125_run32Rows.map Grid.ofRows
private theorem box36647_11_gram125_run32_eq : (box36647_11_gram125_run24.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492809290726072)) = box36647_11_gram125_run32 := by decide +kernel

private def box36647_11_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram125_run32.bind (run row36647Orientation.signs 3 0x607570657694))).map Grid.toRows)
private def box36647_11_gram125_run40 : Option (Grid 11) := box36647_11_gram125_run40Rows.map Grid.ofRows
private theorem box36647_11_gram125_run40_eq : (box36647_11_gram125_run32.bind (run row36647Orientation.signs 3 0x607570657694)) = box36647_11_gram125_run40 := by decide +kernel

private theorem box36647_11_gram125_run : box36647_11_gram124_left.bind (run row36647Orientation.signs 43 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265216586a48694a9649864956461547492) = box36647_11_gram125_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265216586a48694a9649864956461547492 box36647_11_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265 box36647_11_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a9649864765492547254708374928742 box36647_11_gram125_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9 box36647_11_gram125_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x60757065769450747654708380737492809290726072 box36647_11_gram125_run32_eq (box36647_11_gram125_run40_eq)))))

def box36647_11_gram125 : Tree 11 := .close 43 0x6075706576945074765470838073749280929072607240729842874290a174514051712082a9a964986476549254725470837492874250a1502182a980a982a6a46592654265216586a48694a9649864956461547492
private theorem box36647_11_gram125_checked : box36647_11_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram125_run (by decide +kernel)

private def box36647_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram124_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a980a9a4659265426586a4a96498649564))).map Grid.toRows)
private def box36647_11_gram126_run0 : Option (Grid 11) := box36647_11_gram126_run0Rows.map Grid.ofRows
private theorem box36647_11_gram126_run0_eq : (box36647_11_gram124_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a980a9a4659265426586a4a96498649564)) = box36647_11_gram126_run0 := by decide +kernel

private def box36647_11_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram126_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a9))).map Grid.toRows)
private def box36647_11_gram126_run8 : Option (Grid 11) := box36647_11_gram126_run8Rows.map Grid.ofRows
private theorem box36647_11_gram126_run8_eq : (box36647_11_gram126_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a9)) = box36647_11_gram126_run8 := by decide +kernel

private def box36647_11_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram126_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864))).map Grid.toRows)
private def box36647_11_gram126_run16 : Option (Grid 11) := box36647_11_gram126_run16Rows.map Grid.ofRows
private theorem box36647_11_gram126_run16_eq : (box36647_11_gram126_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a17451712082a9a765a9649864)) = box36647_11_gram126_run16 := by decide +kernel

private def box36647_11_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram126_run16.bind (run row36647Orientation.signs 5 0x80738092907298428742))).map Grid.toRows)
private def box36647_11_gram126_run24 : Option (Grid 11) := box36647_11_gram126_run24Rows.map Grid.ofRows
private theorem box36647_11_gram126_run24_eq : (box36647_11_gram126_run16.bind (run row36647Orientation.signs 5 0x80738092907298428742)) = box36647_11_gram126_run24 := by decide +kernel

private theorem box36647_11_gram126_run : box36647_11_gram124_right.bind (run row36647Orientation.signs 29 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a980a9a4659265426586a4a96498649564) = box36647_11_gram126_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a980a9a4659265426586a4a96498649564 box36647_11_gram126_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a9 box36647_11_gram126_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8073809290729842874290a170a17451712082a9a765a9649864 box36647_11_gram126_run16_eq (box36647_11_gram126_run24_eq)))

def box36647_11_gram126 : Tree 11 := .close 29 0x8073809290729842874290a170a17451712082a9a765a9649864765492547254715470837492874282a980a9a4659265426586a4a96498649564
private theorem box36647_11_gram126_checked : box36647_11_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram126_run (by decide +kernel)

def box36647_11_gram124 : Tree 11 := .split 27 0x7254749272547492725474927254749290a186a4a96492549154a0626052605190415021a4654265a165216595649154615442514051 4 6 (-186899799350857) box36647_11_gram125 box36647_11_gram126
private theorem box36647_11_gram124_checked : box36647_11_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram124_run box36647_11_gram124_left_eq box36647_11_gram124_right_eq box36647_11_gram125_checked box36647_11_gram126_checked

private def box36647_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram123_right.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a4654265a165216595649154615442514051))).map Grid.toRows)
private def box36647_11_gram127_run0 : Option (Grid 11) := box36647_11_gram127_run0Rows.map Grid.ofRows
private theorem box36647_11_gram127_run0_eq : (box36647_11_gram123_right.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a4654265a165216595649154615442514051)) = box36647_11_gram127_run0 := by decide +kernel

private def box36647_11_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_run0.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a465))).map Grid.toRows)
private def box36647_11_gram127_run8 : Option (Grid 11) := box36647_11_gram127_run8Rows.map Grid.ofRows
private theorem box36647_11_gram127_run8_eq : (box36647_11_gram127_run0.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a465)) = box36647_11_gram127_run8 := by decide +kernel

private def box36647_11_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_run8.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4))).map Grid.toRows)
private def box36647_11_gram127_run16 : Option (Grid 11) := box36647_11_gram127_run16Rows.map Grid.ofRows
private theorem box36647_11_gram127_run16_eq : (box36647_11_gram127_run8.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4)) = box36647_11_gram127_run16 := by decide +kernel

private def box36647_11_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_run16.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a062))).map Grid.toRows)
private def box36647_11_gram127_run24 : Option (Grid 11) := box36647_11_gram127_run24Rows.map Grid.ofRows
private theorem box36647_11_gram127_run24_eq : (box36647_11_gram127_run16.bind (run row36647Orientation.signs 8 0x72547492a06260a172547492a06260a172547492a062)) = box36647_11_gram127_run24 := by decide +kernel

private def box36647_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_run24.bind (run row36647Orientation.signs 3 0x72547492a062))).map Grid.toRows)
private def box36647_11_gram127_run32 : Option (Grid 11) := box36647_11_gram127_run32Rows.map Grid.ofRows
private theorem box36647_11_gram127_run32_eq : (box36647_11_gram127_run24.bind (run row36647Orientation.signs 3 0x72547492a062)) = box36647_11_gram127_run32 := by decide +kernel

private theorem box36647_11_gram127_run : box36647_11_gram123_right.bind (run row36647Orientation.signs 35 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a4654265a165216595649154615442514051) = box36647_11_gram127_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a4654265a165216595649154615442514051 box36647_11_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a465 box36647_11_gram127_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4 box36647_11_gram127_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x72547492a06260a172547492a06260a172547492a062 box36647_11_gram127_run24_eq (box36647_11_gram127_run32_eq))))

private def box36647_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram127_run32 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram127_left : Option (Grid 11) := box36647_11_gram127_leftRows.map Grid.ofRows
private theorem box36647_11_gram127_left_eq : splitChild? row36647Orientation.signs box36647_11_gram127_run32 0 0 4 6 (-186899799350857) false = box36647_11_gram127_left := by decide +kernel

private def box36647_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram127_run32 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram127_right : Option (Grid 11) := box36647_11_gram127_rightRows.map Grid.ofRows
private theorem box36647_11_gram127_right_eq : splitChild? row36647Orientation.signs box36647_11_gram127_run32 0 0 4 6 (-186899799350857) true = box36647_11_gram127_right := by decide +kernel

private def box36647_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470837492874282a980a942a6a4659265a9649864956490a1))).map Grid.toRows)
private def box36647_11_gram128_run0 : Option (Grid 11) := box36647_11_gram128_run0Rows.map Grid.ofRows
private theorem box36647_11_gram128_run0_eq : (box36647_11_gram127_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470837492874282a980a942a6a4659265a9649864956490a1)) = box36647_11_gram128_run0 := by decide +kernel

private def box36647_11_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram128_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470837492874282a9))).map Grid.toRows)
private def box36647_11_gram128_run8 : Option (Grid 11) := box36647_11_gram128_run8Rows.map Grid.ofRows
private theorem box36647_11_gram128_run8_eq : (box36647_11_gram128_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470837492874282a9)) = box36647_11_gram128_run8 := by decide +kernel

private def box36647_11_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram128_run8.bind (run row36647Orientation.signs 2 0x95747492))).map Grid.toRows)
private def box36647_11_gram128_run16 : Option (Grid 11) := box36647_11_gram128_run16Rows.map Grid.ofRows
private theorem box36647_11_gram128_run16_eq : (box36647_11_gram128_run8.bind (run row36647Orientation.signs 2 0x95747492)) = box36647_11_gram128_run16 := by decide +kernel

private theorem box36647_11_gram128_run : box36647_11_gram127_left.bind (run row36647Orientation.signs 18 0x95747492745171209254725470837492874282a980a942a6a4659265a9649864956490a1) = box36647_11_gram128_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x95747492745171209254725470837492874282a980a942a6a4659265a9649864956490a1 box36647_11_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x95747492745171209254725470837492874282a9 box36647_11_gram128_run8_eq (box36647_11_gram128_run16_eq))

def box36647_11_gram128 : Tree 11 := .close 18 0x95747492745171209254725470837492874282a980a942a6a4659265a9649864956490a1
private theorem box36647_11_gram128_checked : box36647_11_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram128_run (by decide +kernel)

private def box36647_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram127_right.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a96498649564916476547254715461547492a06290a160a1))).map Grid.toRows)
private def box36647_11_gram129_run0 : Option (Grid 11) := box36647_11_gram129_run0Rows.map Grid.ofRows
private theorem box36647_11_gram129_run0_eq : (box36647_11_gram127_right.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a96498649564916476547254715461547492a06290a160a1)) = box36647_11_gram129_run0 := by decide +kernel

private def box36647_11_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run0.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a964986495649164))).map Grid.toRows)
private def box36647_11_gram129_run8 : Option (Grid 11) := box36647_11_gram129_run8Rows.map Grid.ofRows
private theorem box36647_11_gram129_run8_eq : (box36647_11_gram129_run0.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a964986495649164)) = box36647_11_gram129_run8 := by decide +kernel

private def box36647_11_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run8.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265))).map Grid.toRows)
private def box36647_11_gram129_run16 : Option (Grid 11) := box36647_11_gram129_run16Rows.map Grid.ofRows
private theorem box36647_11_gram129_run16_eq : (box36647_11_gram129_run8.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265)) = box36647_11_gram129_run16 := by decide +kernel

private def box36647_11_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run16.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021))).map Grid.toRows)
private def box36647_11_gram129_run24 : Option (Grid 11) := box36647_11_gram129_run24Rows.map Grid.ofRows
private theorem box36647_11_gram129_run24_eq : (box36647_11_gram129_run16.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021)) = box36647_11_gram129_run24 := by decide +kernel

private def box36647_11_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run24.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a0626052))).map Grid.toRows)
private def box36647_11_gram129_run32 : Option (Grid 11) := box36647_11_gram129_run32Rows.map Grid.ofRows
private theorem box36647_11_gram129_run32_eq : (box36647_11_gram129_run24.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a0626052)) = box36647_11_gram129_run32 := by decide +kernel

private def box36647_11_gram129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run32.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254))).map Grid.toRows)
private def box36647_11_gram129_run40 : Option (Grid 11) := box36647_11_gram129_run40Rows.map Grid.ofRows
private theorem box36647_11_gram129_run40_eq : (box36647_11_gram129_run32.bind (run row36647Orientation.signs 8 0x873087208210721082a980a990a8a0987165a964926476549254)) = box36647_11_gram129_run40 := by decide +kernel

private def box36647_11_gram129_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram129_run40.bind (run row36647Orientation.signs 5 0x873087208210721082a9))).map Grid.toRows)
private def box36647_11_gram129_run48 : Option (Grid 11) := box36647_11_gram129_run48Rows.map Grid.ofRows
private theorem box36647_11_gram129_run48_eq : (box36647_11_gram129_run40.bind (run row36647Orientation.signs 5 0x873087208210721082a9)) = box36647_11_gram129_run48 := by decide +kernel

private theorem box36647_11_gram129_run : box36647_11_gram127_right.bind (run row36647Orientation.signs 53 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a96498649564916476547254715461547492a06290a160a1) = box36647_11_gram129_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a96498649564916476547254715461547492a06290a160a1 box36647_11_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a964986495649164 box36647_11_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265 box36647_11_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021 box36647_11_gram129_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a0626052 box36647_11_gram129_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x873087208210721082a980a990a8a0987165a964926476549254 box36647_11_gram129_run40_eq (box36647_11_gram129_run48_eq))))))

def box36647_11_gram129 : Tree 11 := .close 53 0x873087208210721082a980a990a8a0987165a964926476549254725471547054708380737492a06260529842874290a170a160a1a7514051a021502182a980a942a67496a765a4659265a165716521658194a96498649564916476547254715461547492a06290a160a1
private theorem box36647_11_gram129_checked : box36647_11_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram129_run (by decide +kernel)

def box36647_11_gram127 : Tree 11 := .split 35 0x72547492a06260a172547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a062605290415021a4654265a165216595649154615442514051 4 6 (-186899799350857) box36647_11_gram128 box36647_11_gram129
private theorem box36647_11_gram127_checked : box36647_11_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram127_run box36647_11_gram127_left_eq box36647_11_gram127_right_eq box36647_11_gram128_checked box36647_11_gram129_checked

def box36647_11_gram123 : Tree 11 := .split 4 0x5021749586949564 4 5 (62136645636465) box36647_11_gram124 box36647_11_gram127
private theorem box36647_11_gram123_checked : box36647_11_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram123_run box36647_11_gram123_left_eq box36647_11_gram123_right_eq box36647_11_gram124_checked box36647_11_gram127_checked

private def box36647_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram122_right.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a062906260525461605150214265216595646154))).map Grid.toRows)
private def box36647_11_gram130_run0 : Option (Grid 11) := box36647_11_gram130_run0Rows.map Grid.ofRows
private theorem box36647_11_gram130_run0_eq : (box36647_11_gram122_right.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a062906260525461605150214265216595646154)) = box36647_11_gram130_run0 := by decide +kernel

private def box36647_11_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a0629062))).map Grid.toRows)
private def box36647_11_gram130_run8 : Option (Grid 11) := box36647_11_gram130_run8Rows.map Grid.ofRows
private theorem box36647_11_gram130_run8_eq : (box36647_11_gram130_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a0629062)) = box36647_11_gram130_run8 := by decide +kernel

private def box36647_11_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a465))).map Grid.toRows)
private def box36647_11_gram130_run16 : Option (Grid 11) := box36647_11_gram130_run16Rows.map Grid.ofRows
private theorem box36647_11_gram130_run16_eq : (box36647_11_gram130_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a465)) = box36647_11_gram130_run16 := by decide +kernel

private def box36647_11_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a1))).map Grid.toRows)
private def box36647_11_gram130_run24 : Option (Grid 11) := box36647_11_gram130_run24Rows.map Grid.ofRows
private theorem box36647_11_gram130_run24_eq : (box36647_11_gram130_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a1)) = box36647_11_gram130_run24 := by decide +kernel

private def box36647_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run24.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964))).map Grid.toRows)
private def box36647_11_gram130_run32 : Option (Grid 11) := box36647_11_gram130_run32Rows.map Grid.ofRows
private theorem box36647_11_gram130_run32_eq : (box36647_11_gram130_run24.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964)) = box36647_11_gram130_run32 := by decide +kernel

private def box36647_11_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run32.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451))).map Grid.toRows)
private def box36647_11_gram130_run40 : Option (Grid 11) := box36647_11_gram130_run40Rows.map Grid.ofRows
private theorem box36647_11_gram130_run40_eq : (box36647_11_gram130_run32.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451)) = box36647_11_gram130_run40 := by decide +kernel

private def box36647_11_gram130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run40.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a96498647654925472547154))).map Grid.toRows)
private def box36647_11_gram130_run48 : Option (Grid 11) := box36647_11_gram130_run48Rows.map Grid.ofRows
private theorem box36647_11_gram130_run48_eq : (box36647_11_gram130_run40.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a96498647654925472547154)) = box36647_11_gram130_run48 := by decide +kernel

private def box36647_11_gram130_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run48.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a9))).map Grid.toRows)
private def box36647_11_gram130_run56 : Option (Grid 11) := box36647_11_gram130_run56Rows.map Grid.ofRows
private theorem box36647_11_gram130_run56_eq : (box36647_11_gram130_run48.bind (run row36647Orientation.signs 8 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a9)) = box36647_11_gram130_run56 := by decide +kernel

private def box36647_11_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram130_run56.bind (run row36647Orientation.signs 7 0x914090a840a8a4658073a0629842))).map Grid.toRows)
private def box36647_11_gram130_run64 : Option (Grid 11) := box36647_11_gram130_run64Rows.map Grid.ofRows
private theorem box36647_11_gram130_run64_eq : (box36647_11_gram130_run56.bind (run row36647Orientation.signs 7 0x914090a840a8a4658073a0629842)) = box36647_11_gram130_run64 := by decide +kernel

private theorem box36647_11_gram130_run : box36647_11_gram122_right.bind (run row36647Orientation.signs 71 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a062906260525461605150214265216595646154) = box36647_11_gram130_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a062906260525461605150214265216595646154 box36647_11_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a0629062 box36647_11_gram130_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a465 box36647_11_gram130_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a1 box36647_11_gram130_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964 box36647_11_gram130_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451 box36647_11_gram130_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a96498647654925472547154 box36647_11_gram130_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a9 box36647_11_gram130_run56_eq (box36647_11_gram130_run64_eq))))))))

def box36647_11_gram130 : Tree 11 := .close 71 0x914090a840a8a4658073a0629842874290a170a160a1a7514051904182a980a9a765a964986476549254725471547492a06290a160a150a1a46154616451425140519541a165716586a48694a964916476549254725461547492a06260a150a1a461546164514251954182a6a4654265a1659164925491546154a062906260525461605150214265216595646154
private theorem box36647_11_gram130_checked : box36647_11_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram122_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram130_run (by decide +kernel)

def box36647_11_gram122 : Tree 11 := .split 12 0xa4524251216521a5a165615465a221a6a2656194915465a2 4 6 (-174423483979418) box36647_11_gram123 box36647_11_gram130
private theorem box36647_11_gram122_checked : box36647_11_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram121_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram122_run box36647_11_gram122_left_eq box36647_11_gram122_right_eq box36647_11_gram123_checked box36647_11_gram130_checked

private def box36647_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram121_right.bind (run row36647Orientation.signs 8 0x9062605250212165615421a66194915465a2a265956465a2))).map Grid.toRows)
private def box36647_11_gram131_run0 : Option (Grid 11) := box36647_11_gram131_run0Rows.map Grid.ofRows
private theorem box36647_11_gram131_run0_eq : (box36647_11_gram121_right.bind (run row36647Orientation.signs 8 0x9062605250212165615421a66194915465a2a265956465a2)) = box36647_11_gram131_run0 := by decide +kernel

private def box36647_11_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram131_run0.bind (run row36647Orientation.signs 4 0x9062605250212165))).map Grid.toRows)
private def box36647_11_gram131_run8 : Option (Grid 11) := box36647_11_gram131_run8Rows.map Grid.ofRows
private theorem box36647_11_gram131_run8_eq : (box36647_11_gram131_run0.bind (run row36647Orientation.signs 4 0x9062605250212165)) = box36647_11_gram131_run8 := by decide +kernel

private theorem box36647_11_gram131_run : box36647_11_gram121_right.bind (run row36647Orientation.signs 12 0x9062605250212165615421a66194915465a2a265956465a2) = box36647_11_gram131_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9062605250212165615421a66194915465a2a265956465a2 box36647_11_gram131_run0_eq (box36647_11_gram131_run8_eq)

private def box36647_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram131_run8 0 0 4 6 (-179943613251653) false).map Grid.toRows)
private def box36647_11_gram131_left : Option (Grid 11) := box36647_11_gram131_leftRows.map Grid.ofRows
private theorem box36647_11_gram131_left_eq : splitChild? row36647Orientation.signs box36647_11_gram131_run8 0 0 4 6 (-179943613251653) false = box36647_11_gram131_left := by decide +kernel

private def box36647_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram131_run8 0 0 4 6 (-179943613251653) true).map Grid.toRows)
private def box36647_11_gram131_right : Option (Grid 11) := box36647_11_gram131_rightRows.map Grid.ofRows
private theorem box36647_11_gram131_right_eq : splitChild? row36647Orientation.signs box36647_11_gram131_run8 0 0 4 6 (-179943613251653) true = box36647_11_gram131_right := by decide +kernel

private def box36647_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram131_left.bind (run row36647Orientation.signs 4 0x82a6749586949564))).map Grid.toRows)
private def box36647_11_gram132_run0 : Option (Grid 11) := box36647_11_gram132_run0Rows.map Grid.ofRows
private theorem box36647_11_gram132_run0_eq : (box36647_11_gram131_left.bind (run row36647Orientation.signs 4 0x82a6749586949564)) = box36647_11_gram132_run0 := by decide +kernel

private theorem box36647_11_gram132_run : box36647_11_gram131_left.bind (run row36647Orientation.signs 4 0x82a6749586949564) = box36647_11_gram132_run0 :=
  box36647_11_gram132_run0_eq

private def box36647_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram132_run0 0 0 4 5 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram132_left : Option (Grid 11) := box36647_11_gram132_leftRows.map Grid.ofRows
private theorem box36647_11_gram132_left_eq : splitChild? row36647Orientation.signs box36647_11_gram132_run0 0 0 4 5 (87089276379343) false = box36647_11_gram132_left := by decide +kernel

private def box36647_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram132_run0 0 0 4 5 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram132_right : Option (Grid 11) := box36647_11_gram132_rightRows.map Grid.ofRows
private theorem box36647_11_gram132_right_eq : splitChild? row36647Orientation.signs box36647_11_gram132_run0 0 0 4 5 (87089276379343) true = box36647_11_gram132_right := by decide +kernel

private def box36647_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram132_left.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021a4654265a165216595646154a4524251))).map Grid.toRows)
private def box36647_11_gram133_run0 : Option (Grid 11) := box36647_11_gram133_run0Rows.map Grid.ofRows
private theorem box36647_11_gram133_run0_eq : (box36647_11_gram132_left.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021a4654265a165216595646154a4524251)) = box36647_11_gram133_run0 := by decide +kernel

private def box36647_11_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram133_run0.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021))).map Grid.toRows)
private def box36647_11_gram133_run8 : Option (Grid 11) := box36647_11_gram133_run8Rows.map Grid.ofRows
private theorem box36647_11_gram133_run8_eq : (box36647_11_gram133_run0.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021)) = box36647_11_gram133_run8 := by decide +kernel

private def box36647_11_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram133_run8.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a1))).map Grid.toRows)
private def box36647_11_gram133_run16 : Option (Grid 11) := box36647_11_gram133_run16Rows.map Grid.ofRows
private theorem box36647_11_gram133_run16_eq : (box36647_11_gram133_run8.bind (run row36647Orientation.signs 8 0x94659574745171207083874282a980a998647492a06290a160a1)) = box36647_11_gram133_run16 := by decide +kernel

private def box36647_11_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram133_run16.bind (run row36647Orientation.signs 5 0x94659574745171207083))).map Grid.toRows)
private def box36647_11_gram133_run24 : Option (Grid 11) := box36647_11_gram133_run24Rows.map Grid.ofRows
private theorem box36647_11_gram133_run24_eq : (box36647_11_gram133_run16.bind (run row36647Orientation.signs 5 0x94659574745171207083)) = box36647_11_gram133_run24 := by decide +kernel

private theorem box36647_11_gram133_run : box36647_11_gram132_left.bind (run row36647Orientation.signs 29 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021a4654265a165216595646154a4524251) = box36647_11_gram133_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021a4654265a165216595646154a4524251 box36647_11_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021 box36647_11_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x94659574745171207083874282a980a998647492a06290a160a1 box36647_11_gram133_run16_eq (box36647_11_gram133_run24_eq)))

def box36647_11_gram133 : Tree 11 := .close 29 0x94659574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260515021a4654265a165216595646154a4524251
private theorem box36647_11_gram133_checked : box36647_11_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram132_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram133_run (by decide +kernel)

private def box36647_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram132_right.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265a1652165a964956491546154a4524251))).map Grid.toRows)
private def box36647_11_gram134_run0 : Option (Grid 11) := box36647_11_gram134_run0Rows.map Grid.ofRows
private theorem box36647_11_gram134_run0_eq : (box36647_11_gram132_right.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265a1652165a964956491546154a4524251)) = box36647_11_gram134_run0 := by decide +kernel

private def box36647_11_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram134_run0.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265))).map Grid.toRows)
private def box36647_11_gram134_run8 : Option (Grid 11) := box36647_11_gram134_run8Rows.map Grid.ofRows
private theorem box36647_11_gram134_run8_eq : (box36647_11_gram134_run0.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265)) = box36647_11_gram134_run8 := by decide +kernel

private def box36647_11_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram134_run8.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154))).map Grid.toRows)
private def box36647_11_gram134_run16 : Option (Grid 11) := box36647_11_gram134_run16Rows.map Grid.ofRows
private theorem box36647_11_gram134_run16_eq : (box36647_11_gram134_run8.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154)) = box36647_11_gram134_run16 := by decide +kernel

private def box36647_11_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram134_run16.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062))).map Grid.toRows)
private def box36647_11_gram134_run24 : Option (Grid 11) := box36647_11_gram134_run24Rows.map Grid.ofRows
private theorem box36647_11_gram134_run24_eq : (box36647_11_gram134_run16.bind (run row36647Orientation.signs 8 0x9465957474517120708387427042405182a980a97492a062)) = box36647_11_gram134_run24 := by decide +kernel

private def box36647_11_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram134_run24.bind (run row36647Orientation.signs 4 0x9465957474517120))).map Grid.toRows)
private def box36647_11_gram134_run32 : Option (Grid 11) := box36647_11_gram134_run32Rows.map Grid.ofRows
private theorem box36647_11_gram134_run32_eq : (box36647_11_gram134_run24.bind (run row36647Orientation.signs 4 0x9465957474517120)) = box36647_11_gram134_run32 := by decide +kernel

private theorem box36647_11_gram134_run : box36647_11_gram132_right.bind (run row36647Orientation.signs 36 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265a1652165a964956491546154a4524251) = box36647_11_gram134_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265a1652165a964956491546154a4524251 box36647_11_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265 box36647_11_gram134_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154 box36647_11_gram134_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x9465957474517120708387427042405182a980a97492a062 box36647_11_gram134_run24_eq (box36647_11_gram134_run32_eq))))

def box36647_11_gram134 : Tree 11 := .close 36 0x9465957474517120708387427042405182a980a97492a062984290a160a1a96182a992a698a49154a06260525042a96140515021a4654265a1652165a964956491546154a4524251
private theorem box36647_11_gram134_checked : box36647_11_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram134_run (by decide +kernel)

def box36647_11_gram132 : Tree 11 := .split 4 0x82a6749586949564 4 5 (87089276379343) box36647_11_gram133 box36647_11_gram134
private theorem box36647_11_gram132_checked : box36647_11_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram131_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram132_run box36647_11_gram132_left_eq box36647_11_gram132_right_eq box36647_11_gram133_checked box36647_11_gram134_checked

private def box36647_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram131_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_11_gram135_run0 : Option (Grid 11) := box36647_11_gram135_run0Rows.map Grid.ofRows
private theorem box36647_11_gram135_run0_eq : (box36647_11_gram131_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_11_gram135_run0 := by decide +kernel

private theorem box36647_11_gram135_run : box36647_11_gram131_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_11_gram135_run0 :=
  box36647_11_gram135_run0_eq

def box36647_11_gram135 : Tree 11 := .close 1 0x6541
private theorem box36647_11_gram135_checked : box36647_11_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram135_run (by decide +kernel)

def box36647_11_gram131 : Tree 11 := .split 12 0x9062605250212165615421a66194915465a2a265956465a2 4 6 (-179943613251653) box36647_11_gram132 box36647_11_gram135
private theorem box36647_11_gram131_checked : box36647_11_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram121_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram131_run box36647_11_gram131_left_eq box36647_11_gram131_right_eq box36647_11_gram132_checked box36647_11_gram135_checked

def box36647_11_gram121 : Tree 11 := .split 9 0xa26565a2a26565a2a26565a261a5a2659564 4 5 (74612961007904) box36647_11_gram122 box36647_11_gram131
theorem box36647_11_gram121_checked : box36647_11_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram121_run box36647_11_gram121_left_eq box36647_11_gram121_right_eq box36647_11_gram122_checked box36647_11_gram131_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
