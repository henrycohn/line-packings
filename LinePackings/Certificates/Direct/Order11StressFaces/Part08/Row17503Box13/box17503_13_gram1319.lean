module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1285_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_13_gram1319_run0 : Option (Grid 11) := box17503_13_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1319_run0_eq : (box17503_13_gram1285_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_13_gram1319_run0 := by decide +kernel

private theorem box17503_13_gram1319_run : box17503_13_gram1285_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_13_gram1319_run0 :=
  box17503_13_gram1319_run0_eq

private def box17503_13_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1319_left : Option (Grid 11) := box17503_13_gram1319_leftRows.map Grid.ofRows
private theorem box17503_13_gram1319_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram1319_left := by decide +kernel

private def box17503_13_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1319_right : Option (Grid 11) := box17503_13_gram1319_rightRows.map Grid.ofRows
private theorem box17503_13_gram1319_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram1319_right := by decide +kernel

private theorem box17503_13_gram1320_run : box17503_13_gram1319_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1319_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1319_left

private def box17503_13_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1320_left : Option (Grid 11) := box17503_13_gram1320_leftRows.map Grid.ofRows
private theorem box17503_13_gram1320_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_left 0 0 1 8 (128102879811978) false = box17503_13_gram1320_left := by decide +kernel

private def box17503_13_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1320_right : Option (Grid 11) := box17503_13_gram1320_rightRows.map Grid.ofRows
private theorem box17503_13_gram1320_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_left 0 0 1 8 (128102879811978) true = box17503_13_gram1320_right := by decide +kernel

private def box17503_13_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1320_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031))).map Grid.toRows)
private def box17503_13_gram1321_run0 : Option (Grid 11) := box17503_13_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1321_run0_eq : (box17503_13_gram1320_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031)) = box17503_13_gram1321_run0 := by decide +kernel

private theorem box17503_13_gram1321_run : box17503_13_gram1320_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031) = box17503_13_gram1321_run0 :=
  box17503_13_gram1321_run0_eq

private def box17503_13_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1321_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1321_left : Option (Grid 11) := box17503_13_gram1321_leftRows.map Grid.ofRows
private theorem box17503_13_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1321_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1321_left := by decide +kernel

private def box17503_13_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1321_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1321_right : Option (Grid 11) := box17503_13_gram1321_rightRows.map Grid.ofRows
private theorem box17503_13_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1321_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1321_right := by decide +kernel

private def box17503_13_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1321_left.bind (run row17503Orientation.signs 6 0xa251904151a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1322_run0 : Option (Grid 11) := box17503_13_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1322_run0_eq : (box17503_13_gram1321_left.bind (run row17503Orientation.signs 6 0xa251904151a8918484a1a081)) = box17503_13_gram1322_run0 := by decide +kernel

private theorem box17503_13_gram1322_run : box17503_13_gram1321_left.bind (run row17503Orientation.signs 6 0xa251904151a8918484a1a081) = box17503_13_gram1322_run0 :=
  box17503_13_gram1322_run0_eq

private def box17503_13_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1322_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1322_left : Option (Grid 11) := box17503_13_gram1322_leftRows.map Grid.ofRows
private theorem box17503_13_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1322_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1322_left := by decide +kernel

private def box17503_13_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1322_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1322_right : Option (Grid 11) := box17503_13_gram1322_rightRows.map Grid.ofRows
private theorem box17503_13_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1322_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1322_right := by decide +kernel

private def box17503_13_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1322_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0a28582a082a54081a25184a051a850a8))).map Grid.toRows)
private def box17503_13_gram1323_run0 : Option (Grid 11) := box17503_13_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1323_run0_eq : (box17503_13_gram1322_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0a28582a082a54081a25184a051a850a8)) = box17503_13_gram1323_run0 := by decide +kernel

private def box17503_13_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1323_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0))).map Grid.toRows)
private def box17503_13_gram1323_run8 : Option (Grid 11) := box17503_13_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1323_run8_eq : (box17503_13_gram1323_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0)) = box17503_13_gram1323_run8 := by decide +kernel

private def box17503_13_gram1323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1323_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98184a0))).map Grid.toRows)
private def box17503_13_gram1323_run16 : Option (Grid 11) := box17503_13_gram1323_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1323_run16_eq : (box17503_13_gram1323_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98184a0)) = box17503_13_gram1323_run16 := by decide +kernel

private theorem box17503_13_gram1323_run : box17503_13_gram1322_left.bind (run row17503Orientation.signs 22 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0a28582a082a54081a25184a051a850a8) = box17503_13_gram1323_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0a28582a082a54081a25184a051a850a8 box17503_13_gram1323_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0 box17503_13_gram1323_run8_eq (box17503_13_gram1323_run16_eq))

def box17503_13_gram1323 : Tree 11 := .close 22 0x809490a2905292a1a98184a021a09580a28591849084408184a082a0a28582a082a54081a25184a051a850a8
private theorem box17503_13_gram1323_checked : box17503_13_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1322_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1323_run (by decide +kernel)

private def box17503_13_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1322_right.bind (run row17503Orientation.signs 8 0x431040988094905292a1a981438121a09580a2859184908484a082a0a285408184a082a050a8a0814081))).map Grid.toRows)
private def box17503_13_gram1324_run0 : Option (Grid 11) := box17503_13_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1324_run0_eq : (box17503_13_gram1322_right.bind (run row17503Orientation.signs 8 0x431040988094905292a1a981438121a09580a2859184908484a082a0a285408184a082a050a8a0814081)) = box17503_13_gram1324_run0 := by decide +kernel

private def box17503_13_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1324_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a1a981438121a09580a2859184908484a0))).map Grid.toRows)
private def box17503_13_gram1324_run8 : Option (Grid 11) := box17503_13_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1324_run8_eq : (box17503_13_gram1324_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a1a981438121a09580a2859184908484a0)) = box17503_13_gram1324_run8 := by decide +kernel

private def box17503_13_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1324_run8.bind (run row17503Orientation.signs 5 0x431040988094905292a1))).map Grid.toRows)
private def box17503_13_gram1324_run16 : Option (Grid 11) := box17503_13_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1324_run16_eq : (box17503_13_gram1324_run8.bind (run row17503Orientation.signs 5 0x431040988094905292a1)) = box17503_13_gram1324_run16 := by decide +kernel

private theorem box17503_13_gram1324_run : box17503_13_gram1322_right.bind (run row17503Orientation.signs 21 0x431040988094905292a1a981438121a09580a2859184908484a082a0a285408184a082a050a8a0814081) = box17503_13_gram1324_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x431040988094905292a1a981438121a09580a2859184908484a082a0a285408184a082a050a8a0814081 box17503_13_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x431040988094905292a1a981438121a09580a2859184908484a0 box17503_13_gram1324_run8_eq (box17503_13_gram1324_run16_eq))

def box17503_13_gram1324 : Tree 11 := .close 21 0x431040988094905292a1a981438121a09580a2859184908484a082a0a285408184a082a050a8a0814081
private theorem box17503_13_gram1324_checked : box17503_13_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1322_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1324_run (by decide +kernel)

def box17503_13_gram1322 : Tree 11 := .split 6 0xa251904151a8918484a1a081 8 10 (-88835589508002) box17503_13_gram1323 box17503_13_gram1324
private theorem box17503_13_gram1322_checked : box17503_13_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1321_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1322_run box17503_13_gram1322_left_eq box17503_13_gram1322_right_eq box17503_13_gram1323_checked box17503_13_gram1324_checked

private def box17503_13_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1321_right.bind (run row17503Orientation.signs 5 0x9041408184a091a4a041))).map Grid.toRows)
private def box17503_13_gram1325_run0 : Option (Grid 11) := box17503_13_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1325_run0_eq : (box17503_13_gram1321_right.bind (run row17503Orientation.signs 5 0x9041408184a091a4a041)) = box17503_13_gram1325_run0 := by decide +kernel

private theorem box17503_13_gram1325_run : box17503_13_gram1321_right.bind (run row17503Orientation.signs 5 0x9041408184a091a4a041) = box17503_13_gram1325_run0 :=
  box17503_13_gram1325_run0_eq

private def box17503_13_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1325_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1325_left : Option (Grid 11) := box17503_13_gram1325_leftRows.map Grid.ofRows
private theorem box17503_13_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1325_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1325_left := by decide +kernel

private def box17503_13_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1325_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1325_right : Option (Grid 11) := box17503_13_gram1325_rightRows.map Grid.ofRows
private theorem box17503_13_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1325_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1325_right := by decide +kernel

private def box17503_13_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1325_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a090814081a25151a850a882a59184908484a0))).map Grid.toRows)
private def box17503_13_gram1326_run0 : Option (Grid 11) := box17503_13_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1326_run0_eq : (box17503_13_gram1325_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a090814081a25151a850a882a59184908484a0)) = box17503_13_gram1326_run0 := by decide +kernel

private def box17503_13_gram1326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1326_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a09081))).map Grid.toRows)
private def box17503_13_gram1326_run8 : Option (Grid 11) := box17503_13_gram1326_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1326_run8_eq : (box17503_13_gram1326_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a09081)) = box17503_13_gram1326_run8 := by decide +kernel

private def box17503_13_gram1326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1326_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980))).map Grid.toRows)
private def box17503_13_gram1326_run16 : Option (Grid 11) := box17503_13_gram1326_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1326_run16_eq : (box17503_13_gram1326_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980)) = box17503_13_gram1326_run16 := by decide +kernel

private def box17503_13_gram1326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1326_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580))).map Grid.toRows)
private def box17503_13_gram1326_run24 : Option (Grid 11) := box17503_13_gram1326_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1326_run24_eq : (box17503_13_gram1326_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a940905292a121a09580)) = box17503_13_gram1326_run24 := by decide +kernel

private def box17503_13_gram1326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1326_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_13_gram1326_run32 : Option (Grid 11) := box17503_13_gram1326_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1326_run32_eq : (box17503_13_gram1326_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_13_gram1326_run32 := by decide +kernel

private theorem box17503_13_gram1326_run : box17503_13_gram1325_left.bind (run row17503Orientation.signs 34 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a090814081a25151a850a882a59184908484a0) = box17503_13_gram1326_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a090814081a25151a850a882a59184908484a0 box17503_13_gram1326_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a09081 box17503_13_gram1326_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980 box17503_13_gram1326_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a19180a940905292a121a09580 box17503_13_gram1326_run24_eq (box17503_13_gram1326_run32_eq))))

def box17503_13_gram1326 : Tree 11 := .close 34 0x809490a2905292a19180a940905292a121a09580a285918491a2408184a082a021a0a980a28582a090a8a285408184a082a090814081a25151a850a882a59184908484a0
private theorem box17503_13_gram1326_checked : box17503_13_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1325_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1326_run (by decide +kernel)

private def box17503_13_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1325_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a09580a2859184908482a0a28584a082a0a25151a850a8a081408184a0))).map Grid.toRows)
private def box17503_13_gram1327_run0 : Option (Grid 11) := box17503_13_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1327_run0_eq : (box17503_13_gram1325_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a09580a2859184908482a0a28584a082a0a25151a850a8a081408184a0)) = box17503_13_gram1327_run0 := by decide +kernel

private def box17503_13_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1327_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a09580a2859184908482a0a285))).map Grid.toRows)
private def box17503_13_gram1327_run8 : Option (Grid 11) := box17503_13_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1327_run8_eq : (box17503_13_gram1327_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a09580a2859184908482a0a285)) = box17503_13_gram1327_run8 := by decide +kernel

private def box17503_13_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1327_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_13_gram1327_run16 : Option (Grid 11) := box17503_13_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1327_run16_eq : (box17503_13_gram1327_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_13_gram1327_run16 := by decide +kernel

private theorem box17503_13_gram1327_run : box17503_13_gram1325_right.bind (run row17503Orientation.signs 21 0x809490a2905292a1a981408121a09580a2859184908482a0a28584a082a0a25151a850a8a081408184a0) = box17503_13_gram1327_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a981408121a09580a2859184908482a0a28584a082a0a25151a850a8a081408184a0 box17503_13_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a981408121a09580a2859184908482a0a285 box17503_13_gram1327_run8_eq (box17503_13_gram1327_run16_eq))

def box17503_13_gram1327 : Tree 11 := .close 21 0x809490a2905292a1a981408121a09580a2859184908482a0a28584a082a0a25151a850a8a081408184a0
private theorem box17503_13_gram1327_checked : box17503_13_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1325_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1327_run (by decide +kernel)

def box17503_13_gram1325 : Tree 11 := .split 5 0x9041408184a091a4a041 8 10 (-88835589508002) box17503_13_gram1326 box17503_13_gram1327
private theorem box17503_13_gram1325_checked : box17503_13_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1325_run box17503_13_gram1325_left_eq box17503_13_gram1325_right_eq box17503_13_gram1326_checked box17503_13_gram1327_checked

def box17503_13_gram1321 : Tree 11 := .split 5 0xa0814081a083a3818031 1 10 (138346814106349) box17503_13_gram1322 box17503_13_gram1325
private theorem box17503_13_gram1321_checked : box17503_13_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1320_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1321_run box17503_13_gram1321_left_eq box17503_13_gram1321_right_eq box17503_13_gram1322_checked box17503_13_gram1325_checked

private def box17503_13_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1320_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1328_run0 : Option (Grid 11) := box17503_13_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1328_run0_eq : (box17503_13_gram1320_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1328_run0 := by decide +kernel

private theorem box17503_13_gram1328_run : box17503_13_gram1320_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1328_run0 :=
  box17503_13_gram1328_run0_eq

private def box17503_13_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1328_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1328_left : Option (Grid 11) := box17503_13_gram1328_leftRows.map Grid.ofRows
private theorem box17503_13_gram1328_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1328_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1328_left := by decide +kernel

private def box17503_13_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1328_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1328_right : Option (Grid 11) := box17503_13_gram1328_rightRows.map Grid.ofRows
private theorem box17503_13_gram1328_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1328_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1328_right := by decide +kernel

private def box17503_13_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1328_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_13_gram1329_run0 : Option (Grid 11) := box17503_13_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1329_run0_eq : (box17503_13_gram1328_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_13_gram1329_run0 := by decide +kernel

private theorem box17503_13_gram1329_run : box17503_13_gram1328_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_13_gram1329_run0 :=
  box17503_13_gram1329_run0_eq

private def box17503_13_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1329_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1329_left : Option (Grid 11) := box17503_13_gram1329_leftRows.map Grid.ofRows
private theorem box17503_13_gram1329_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1329_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1329_left := by decide +kernel

private def box17503_13_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1329_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1329_right : Option (Grid 11) := box17503_13_gram1329_rightRows.map Grid.ofRows
private theorem box17503_13_gram1329_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1329_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1329_right := by decide +kernel

private def box17503_13_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1329_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285903182a082a554a19381a25153a891a851a884a1a081))).map Grid.toRows)
private def box17503_13_gram1330_run0 : Option (Grid 11) := box17503_13_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1330_run0_eq : (box17503_13_gram1329_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285903182a082a554a19381a25153a891a851a884a1a081)) = box17503_13_gram1330_run0 := by decide +kernel

private def box17503_13_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1330_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285903182a082a5))).map Grid.toRows)
private def box17503_13_gram1330_run8 : Option (Grid 11) := box17503_13_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1330_run8_eq : (box17503_13_gram1330_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285903182a082a5)) = box17503_13_gram1330_run8 := by decide +kernel

private def box17503_13_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1330_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram1330_run16 : Option (Grid 11) := box17503_13_gram1330_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1330_run16_eq : (box17503_13_gram1330_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram1330_run16 := by decide +kernel

private theorem box17503_13_gram1330_run : box17503_13_gram1329_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a285903182a082a554a19381a25153a891a851a884a1a081) = box17503_13_gram1330_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a285903182a082a554a19381a25153a891a851a884a1a081 box17503_13_gram1330_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a285903182a082a5 box17503_13_gram1330_run8_eq (box17503_13_gram1330_run16_eq))

private def box17503_13_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1330_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1330_left : Option (Grid 11) := box17503_13_gram1330_leftRows.map Grid.ofRows
private theorem box17503_13_gram1330_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1330_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1330_left := by decide +kernel

private def box17503_13_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1330_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1330_right : Option (Grid 11) := box17503_13_gram1330_rightRows.map Grid.ofRows
private theorem box17503_13_gram1330_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1330_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1330_right := by decide +kernel

private def box17503_13_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1330_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a891849084954384a14381a08140818031))).map Grid.toRows)
private def box17503_13_gram1331_run0 : Option (Grid 11) := box17503_13_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1331_run0_eq : (box17503_13_gram1330_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a891849084954384a14381a08140818031)) = box17503_13_gram1331_run0 := by decide +kernel

private def box17503_13_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1331_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a8))).map Grid.toRows)
private def box17503_13_gram1331_run8 : Option (Grid 11) := box17503_13_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1331_run8_eq : (box17503_13_gram1331_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a8)) = box17503_13_gram1331_run8 := by decide +kernel

private def box17503_13_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1331_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a28595439052))).map Grid.toRows)
private def box17503_13_gram1331_run16 : Option (Grid 11) := box17503_13_gram1331_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1331_run16_eq : (box17503_13_gram1331_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a28595439052)) = box17503_13_gram1331_run16 := by decide +kernel

private def box17503_13_gram1331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1331_run16.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_13_gram1331_run24 : Option (Grid 11) := box17503_13_gram1331_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1331_run24_eq : (box17503_13_gram1331_run16.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_13_gram1331_run24 := by decide +kernel

private theorem box17503_13_gram1331_run : box17503_13_gram1330_left.bind (run row17503Orientation.signs 27 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a891849084954384a14381a08140818031) = box17503_13_gram1331_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a891849084954384a14381a08140818031 box17503_13_gram1331_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a8 box17503_13_gram1331_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a19081a94121a09180a920a28595439052 box17503_13_gram1331_run16_eq (box17503_13_gram1331_run24_eq)))

def box17503_13_gram1331 : Tree 11 := .close 27 0xa092905292a19081a94121a09180a920a2859543905292a1a98193814381908182a021a050a891849084954384a14381a08140818031
private theorem box17503_13_gram1331_checked : box17503_13_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1330_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1331_run (by decide +kernel)

private def box17503_13_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1330_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a94395439381438182a091a850a8918484a1a981a381a08140818031))).map Grid.toRows)
private def box17503_13_gram1332_run0 : Option (Grid 11) := box17503_13_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1332_run0_eq : (box17503_13_gram1330_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a94395439381438182a091a850a8918484a1a981a381a08140818031)) = box17503_13_gram1332_run0 := by decide +kernel

private def box17503_13_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1332_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a94395439381438182a091a8))).map Grid.toRows)
private def box17503_13_gram1332_run8 : Option (Grid 11) := box17503_13_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1332_run8_eq : (box17503_13_gram1332_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a94395439381438182a091a8)) = box17503_13_gram1332_run8 := by decide +kernel

private def box17503_13_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1332_run8.bind (run row17503Orientation.signs 4 0x409890a2905292a1))).map Grid.toRows)
private def box17503_13_gram1332_run16 : Option (Grid 11) := box17503_13_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1332_run16_eq : (box17503_13_gram1332_run8.bind (run row17503Orientation.signs 4 0x409890a2905292a1)) = box17503_13_gram1332_run16 := by decide +kernel

private theorem box17503_13_gram1332_run : box17503_13_gram1330_right.bind (run row17503Orientation.signs 20 0x409890a2905292a121a0a285a94395439381438182a091a850a8918484a1a981a381a08140818031) = box17503_13_gram1332_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409890a2905292a121a0a285a94395439381438182a091a850a8918484a1a981a381a08140818031 box17503_13_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409890a2905292a121a0a285a94395439381438182a091a8 box17503_13_gram1332_run8_eq (box17503_13_gram1332_run16_eq))

def box17503_13_gram1332 : Tree 11 := .close 20 0x409890a2905292a121a0a285a94395439381438182a091a850a8918484a1a981a381a08140818031
private theorem box17503_13_gram1332_checked : box17503_13_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1330_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1332_run (by decide +kernel)

def box17503_13_gram1330 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a285903182a082a554a19381a25153a891a851a884a1a081 1 8 (140125040652363) box17503_13_gram1331 box17503_13_gram1332
private theorem box17503_13_gram1330_checked : box17503_13_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1329_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1330_run box17503_13_gram1330_left_eq box17503_13_gram1330_right_eq box17503_13_gram1331_checked box17503_13_gram1332_checked

private def box17503_13_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1329_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a25151a884a140a1a081))).map Grid.toRows)
private def box17503_13_gram1333_run0 : Option (Grid 11) := box17503_13_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1333_run0_eq : (box17503_13_gram1329_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a25151a884a140a1a081)) = box17503_13_gram1333_run0 := by decide +kernel

private def box17503_13_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1333_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1333_run8 : Option (Grid 11) := box17503_13_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1333_run8_eq : (box17503_13_gram1333_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_13_gram1333_run8 := by decide +kernel

private theorem box17503_13_gram1333_run : box17503_13_gram1329_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a285904182a0a25151a884a140a1a081) = box17503_13_gram1333_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a285904182a0a25151a884a140a1a081 box17503_13_gram1333_run0_eq (box17503_13_gram1333_run8_eq)

private def box17503_13_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1333_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1333_left : Option (Grid 11) := box17503_13_gram1333_leftRows.map Grid.ofRows
private theorem box17503_13_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1333_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1333_left := by decide +kernel

private def box17503_13_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1333_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1333_right : Option (Grid 11) := box17503_13_gram1333_rightRows.map Grid.ofRows
private theorem box17503_13_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1333_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1333_right := by decide +kernel

private def box17503_13_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1333_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram1334_run0 : Option (Grid 11) := box17503_13_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1334_run0_eq : (box17503_13_gram1333_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a89184908484a1a08140818031)) = box17503_13_gram1334_run0 := by decide +kernel

private def box17503_13_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1334_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_13_gram1334_run8 : Option (Grid 11) := box17503_13_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1334_run8_eq : (box17503_13_gram1334_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_13_gram1334_run8 := by decide +kernel

private theorem box17503_13_gram1334_run : box17503_13_gram1333_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a0958050a89184908484a1a08140818031) = box17503_13_gram1334_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a0958050a89184908484a1a08140818031 box17503_13_gram1334_run0_eq (box17503_13_gram1334_run8_eq)

def box17503_13_gram1334 : Tree 11 := .close 15 0x809490a2905292a1a981408121a0958050a89184908484a1a08140818031
private theorem box17503_13_gram1334_checked : box17503_13_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1333_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1334_run (by decide +kernel)

private def box17503_13_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1333_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a0958091a850a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram1335_run0 : Option (Grid 11) := box17503_13_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1335_run0_eq : (box17503_13_gram1333_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a0958091a850a89184908484a1a08140818031)) = box17503_13_gram1335_run0 := by decide +kernel

private def box17503_13_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1335_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a09580))).map Grid.toRows)
private def box17503_13_gram1335_run8 : Option (Grid 11) := box17503_13_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1335_run8_eq : (box17503_13_gram1335_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a09580)) = box17503_13_gram1335_run8 := by decide +kernel

private def box17503_13_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1335_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859084))).map Grid.toRows)
private def box17503_13_gram1335_run16 : Option (Grid 11) := box17503_13_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1335_run16_eq : (box17503_13_gram1335_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859084)) = box17503_13_gram1335_run16 := by decide +kernel

private def box17503_13_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1335_run16.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_13_gram1335_run24 : Option (Grid 11) := box17503_13_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1335_run24_eq : (box17503_13_gram1335_run16.bind (run row17503Orientation.signs 1 0xa092)) = box17503_13_gram1335_run24 := by decide +kernel

private theorem box17503_13_gram1335_run : box17503_13_gram1333_right.bind (run row17503Orientation.signs 25 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a0958091a850a89184908484a1a08140818031) = box17503_13_gram1335_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a0958091a850a89184908484a1a08140818031 box17503_13_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a09580 box17503_13_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a19081a9419180a920a2859084 box17503_13_gram1335_run16_eq (box17503_13_gram1335_run24_eq)))

def box17503_13_gram1335 : Tree 11 := .close 25 0xa092905292a19081a9419180a920a285908491a2905292a1a981408182a021a0958091a850a89184908484a1a08140818031
private theorem box17503_13_gram1335_checked : box17503_13_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1333_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1335_run (by decide +kernel)

def box17503_13_gram1333 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a285904182a0a25151a884a140a1a081 1 8 (140125040652363) box17503_13_gram1334 box17503_13_gram1335
private theorem box17503_13_gram1333_checked : box17503_13_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1329_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1333_run box17503_13_gram1333_left_eq box17503_13_gram1333_right_eq box17503_13_gram1334_checked box17503_13_gram1335_checked

def box17503_13_gram1329 : Tree 11 := .split 2 0xa083a381 8 10 (-88835589508002) box17503_13_gram1330 box17503_13_gram1333
private theorem box17503_13_gram1329_checked : box17503_13_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1328_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1329_run box17503_13_gram1329_left_eq box17503_13_gram1329_right_eq box17503_13_gram1330_checked box17503_13_gram1333_checked

private def box17503_13_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1328_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram1336_run0 : Option (Grid 11) := box17503_13_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1336_run0_eq : (box17503_13_gram1328_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram1336_run0 := by decide +kernel

private theorem box17503_13_gram1336_run : box17503_13_gram1328_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram1336_run0 :=
  box17503_13_gram1336_run0_eq

private def box17503_13_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1336_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1336_left : Option (Grid 11) := box17503_13_gram1336_leftRows.map Grid.ofRows
private theorem box17503_13_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1336_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1336_left := by decide +kernel

private def box17503_13_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1336_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1336_right : Option (Grid 11) := box17503_13_gram1336_rightRows.map Grid.ofRows
private theorem box17503_13_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1336_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1336_right := by decide +kernel

private def box17503_13_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1336_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_13_gram1337_run0 : Option (Grid 11) := box17503_13_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1337_run0_eq : (box17503_13_gram1336_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_13_gram1337_run0 := by decide +kernel

private theorem box17503_13_gram1337_run : box17503_13_gram1336_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_13_gram1337_run0 :=
  box17503_13_gram1337_run0_eq

private def box17503_13_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1337_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1337_left : Option (Grid 11) := box17503_13_gram1337_leftRows.map Grid.ofRows
private theorem box17503_13_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1337_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1337_left := by decide +kernel

private def box17503_13_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1337_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1337_right : Option (Grid 11) := box17503_13_gram1337_rightRows.map Grid.ofRows
private theorem box17503_13_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1337_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1337_right := by decide +kernel

private def box17503_13_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1337_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1438182a053a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1338_run0 : Option (Grid 11) := box17503_13_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1338_run0_eq : (box17503_13_gram1337_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1438182a053a850a884a140a1a981a381a0818031)) = box17503_13_gram1338_run0 := by decide +kernel

private def box17503_13_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1338_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_13_gram1338_run8 : Option (Grid 11) := box17503_13_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1338_run8_eq : (box17503_13_gram1338_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1438182a0)) = box17503_13_gram1338_run8 := by decide +kernel

private def box17503_13_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1338_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_13_gram1338_run16 : Option (Grid 11) := box17503_13_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1338_run16_eq : (box17503_13_gram1338_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_13_gram1338_run16 := by decide +kernel

private theorem box17503_13_gram1338_run : box17503_13_gram1337_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a28582a0a285a943954354a1438182a053a850a884a140a1a981a381a0818031) = box17503_13_gram1338_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a28582a0a285a943954354a1438182a053a850a884a140a1a981a381a0818031 box17503_13_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a28582a0a285a943954354a1438182a0 box17503_13_gram1338_run8_eq (box17503_13_gram1338_run16_eq))

def box17503_13_gram1338 : Tree 11 := .close 21 0x809490a2905292a121a0a28582a0a285a943954354a1438182a053a850a884a140a1a981a381a0818031
private theorem box17503_13_gram1338_checked : box17503_13_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1337_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1338_run (by decide +kernel)

private def box17503_13_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1337_right.bind (run row17503Orientation.signs 8 0xa285425182a0a285954354a19381438182a075a853a891a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1339_run0 : Option (Grid 11) := box17503_13_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1339_run0_eq : (box17503_13_gram1337_right.bind (run row17503Orientation.signs 8 0xa285425182a0a285954354a19381438182a075a853a891a884a1a981a381a0818031)) = box17503_13_gram1339_run0 := by decide +kernel

private def box17503_13_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1339_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a285954354a19381438182a0))).map Grid.toRows)
private def box17503_13_gram1339_run8 : Option (Grid 11) := box17503_13_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1339_run8_eq : (box17503_13_gram1339_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a285954354a19381438182a0)) = box17503_13_gram1339_run8 := by decide +kernel

private def box17503_13_gram1339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1339_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1339_run16 : Option (Grid 11) := box17503_13_gram1339_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1339_run16_eq : (box17503_13_gram1339_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1339_run16 := by decide +kernel

private theorem box17503_13_gram1339_run : box17503_13_gram1337_right.bind (run row17503Orientation.signs 17 0xa285425182a0a285954354a19381438182a075a853a891a884a1a981a381a0818031) = box17503_13_gram1339_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285425182a0a285954354a19381438182a075a853a891a884a1a981a381a0818031 box17503_13_gram1339_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285425182a0a285954354a19381438182a0 box17503_13_gram1339_run8_eq (box17503_13_gram1339_run16_eq))

private def box17503_13_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1339_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1339_left : Option (Grid 11) := box17503_13_gram1339_leftRows.map Grid.ofRows
private theorem box17503_13_gram1339_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1339_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1339_left := by decide +kernel

private def box17503_13_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1339_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1339_right : Option (Grid 11) := box17503_13_gram1339_rightRows.map Grid.ofRows
private theorem box17503_13_gram1339_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1339_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1339_right := by decide +kernel

private def box17503_13_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1339_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a050a8a94384a140a1a081))).map Grid.toRows)
private def box17503_13_gram1340_run0 : Option (Grid 11) := box17503_13_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1340_run0_eq : (box17503_13_gram1339_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a050a8a94384a140a1a081)) = box17503_13_gram1340_run0 := by decide +kernel

private def box17503_13_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1340_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_13_gram1340_run8 : Option (Grid 11) := box17503_13_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1340_run8_eq : (box17503_13_gram1340_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_13_gram1340_run8 := by decide +kernel

private theorem box17503_13_gram1340_run : box17503_13_gram1339_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1a28582a021a050a8a94384a140a1a081) = box17503_13_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a28582a021a050a8a94384a140a1a081 box17503_13_gram1340_run0_eq (box17503_13_gram1340_run8_eq)

def box17503_13_gram1340 : Tree 11 := .close 12 0x809490a2905292a1a28582a021a050a8a94384a140a1a081
private theorem box17503_13_gram1340_checked : box17503_13_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1339_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1340_run (by decide +kernel)

private def box17503_13_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1339_right.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a891a47183a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1341_run0 : Option (Grid 11) := box17503_13_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run0_eq : (box17503_13_gram1339_right.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a891a47183a94387a184a140a1a381a081)) = box17503_13_gram1341_run0 := by decide +kernel

private def box17503_13_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run0.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a8))).map Grid.toRows)
private def box17503_13_gram1341_run8 : Option (Grid 11) := box17503_13_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run8_eq : (box17503_13_gram1341_run0.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a8)) = box17503_13_gram1341_run8 := by decide +kernel

private def box17503_13_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run8.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a197819381))).map Grid.toRows)
private def box17503_13_gram1341_run16 : Option (Grid 11) := box17503_13_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run16_eq : (box17503_13_gram1341_run8.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a197819381)) = box17503_13_gram1341_run16 := by decide +kernel

private def box17503_13_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run16.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a943))).map Grid.toRows)
private def box17503_13_gram1341_run24 : Option (Grid 11) := box17503_13_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run24_eq : (box17503_13_gram1341_run16.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a943)) = box17503_13_gram1341_run24 := by decide +kernel

private def box17503_13_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run24.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0))).map Grid.toRows)
private def box17503_13_gram1341_run32 : Option (Grid 11) := box17503_13_gram1341_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run32_eq : (box17503_13_gram1341_run24.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0)) = box17503_13_gram1341_run32 := by decide +kernel

private def box17503_13_gram1341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run32.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a4619471835092))).map Grid.toRows)
private def box17503_13_gram1341_run40 : Option (Grid 11) := box17503_13_gram1341_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run40_eq : (box17503_13_gram1341_run32.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a4619471835092)) = box17503_13_gram1341_run40 := by decide +kernel

private def box17503_13_gram1341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run40.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a9))).map Grid.toRows)
private def box17503_13_gram1341_run48 : Option (Grid 11) := box17503_13_gram1341_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run48_eq : (box17503_13_gram1341_run40.bind (run row17503Orientation.signs 8 0x80648692609290526052504254a192a1a2717261824021306120321064a9)) = box17503_13_gram1341_run48 := by decide +kernel

private def box17503_13_gram1341_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1341_run48.bind (run row17503Orientation.signs 7 0x80648692609290526052504254a1))).map Grid.toRows)
private def box17503_13_gram1341_run56 : Option (Grid 11) := box17503_13_gram1341_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1341_run56_eq : (box17503_13_gram1341_run48.bind (run row17503Orientation.signs 7 0x80648692609290526052504254a1)) = box17503_13_gram1341_run56 := by decide +kernel

private theorem box17503_13_gram1341_run : box17503_13_gram1339_right.bind (run row17503Orientation.signs 63 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a891a47183a94387a184a140a1a381a081) = box17503_13_gram1341_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a891a47183a94387a184a140a1a381a081 box17503_13_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a8 box17503_13_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a197819381 box17503_13_gram1341_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a943 box17503_13_gram1341_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0 box17503_13_gram1341_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a4619471835092 box17503_13_gram1341_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x80648692609290526052504254a192a1a2717261824021306120321064a9 box17503_13_gram1341_run48_eq (box17503_13_gram1341_run56_eq)))))))

def box17503_13_gram1341 : Tree 11 := .close 63 0x80648692609290526052504254a192a1a2717261824021306120321064a932a951984276829591a461947183509287a192a142a1938190817251a94121a0918064a995a8729687a5a28591a4a94365929052605275a174a192a19781938143819081745182a021a091a851a850a891a47183a94387a184a140a1a381a081
private theorem box17503_13_gram1341_checked : box17503_13_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1339_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1341_run (by decide +kernel)

def box17503_13_gram1339 : Tree 11 := .split 17 0xa285425182a0a285954354a19381438182a075a853a891a884a1a981a381a0818031 1 10 (144535717181143) box17503_13_gram1340 box17503_13_gram1341
private theorem box17503_13_gram1339_checked : box17503_13_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1337_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1339_run box17503_13_gram1339_left_eq box17503_13_gram1339_right_eq box17503_13_gram1340_checked box17503_13_gram1341_checked

def box17503_13_gram1337 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (140125040652363) box17503_13_gram1338 box17503_13_gram1339
private theorem box17503_13_gram1337_checked : box17503_13_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1337_run box17503_13_gram1337_left_eq box17503_13_gram1337_right_eq box17503_13_gram1338_checked box17503_13_gram1339_checked

private def box17503_13_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1336_right.bind (run row17503Orientation.signs 4 0x90319381a25151a8))).map Grid.toRows)
private def box17503_13_gram1342_run0 : Option (Grid 11) := box17503_13_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1342_run0_eq : (box17503_13_gram1336_right.bind (run row17503Orientation.signs 4 0x90319381a25151a8)) = box17503_13_gram1342_run0 := by decide +kernel

private theorem box17503_13_gram1342_run : box17503_13_gram1336_right.bind (run row17503Orientation.signs 4 0x90319381a25151a8) = box17503_13_gram1342_run0 :=
  box17503_13_gram1342_run0_eq

private def box17503_13_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1342_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1342_left : Option (Grid 11) := box17503_13_gram1342_leftRows.map Grid.ofRows
private theorem box17503_13_gram1342_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1342_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1342_left := by decide +kernel

private def box17503_13_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1342_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1342_right : Option (Grid 11) := box17503_13_gram1342_rightRows.map Grid.ofRows
private theorem box17503_13_gram1342_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1342_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1342_right := by decide +kernel

private def box17503_13_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1342_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1343_run0 : Option (Grid 11) := box17503_13_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1343_run0_eq : (box17503_13_gram1342_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_13_gram1343_run0 := by decide +kernel

private def box17503_13_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1343_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_13_gram1343_run8 : Option (Grid 11) := box17503_13_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1343_run8_eq : (box17503_13_gram1343_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285954354a1a98193814381408182a0)) = box17503_13_gram1343_run8 := by decide +kernel

private def box17503_13_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1343_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0))).map Grid.toRows)
private def box17503_13_gram1343_run16 : Option (Grid 11) := box17503_13_gram1343_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1343_run16_eq : (box17503_13_gram1343_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0)) = box17503_13_gram1343_run16 := by decide +kernel

private theorem box17503_13_gram1343_run : box17503_13_gram1342_left.bind (run row17503Orientation.signs 22 0x809490a29052a285928582a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_13_gram1343_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a285928582a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_13_gram1343_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a285928582a0a285954354a1a98193814381408182a0 box17503_13_gram1343_run8_eq (box17503_13_gram1343_run16_eq))

def box17503_13_gram1343 : Tree 11 := .close 22 0x809490a29052a285928582a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1343_checked : box17503_13_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1342_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1343_run (by decide +kernel)

private def box17503_13_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1342_right.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1344_run0 : Option (Grid 11) := box17503_13_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1344_run0_eq : (box17503_13_gram1342_right.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031)) = box17503_13_gram1344_run0 := by decide +kernel

private def box17503_13_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1344_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a8))).map Grid.toRows)
private def box17503_13_gram1344_run8 : Option (Grid 11) := box17503_13_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1344_run8_eq : (box17503_13_gram1344_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a8)) = box17503_13_gram1344_run8 := by decide +kernel

private def box17503_13_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1344_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285))).map Grid.toRows)
private def box17503_13_gram1344_run16 : Option (Grid 11) := box17503_13_gram1344_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1344_run16_eq : (box17503_13_gram1344_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a285)) = box17503_13_gram1344_run16 := by decide +kernel

private def box17503_13_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1344_run16.bind (run row17503Orientation.signs 3 0x809490a24081))).map Grid.toRows)
private def box17503_13_gram1344_run24 : Option (Grid 11) := box17503_13_gram1344_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1344_run24_eq : (box17503_13_gram1344_run16.bind (run row17503Orientation.signs 3 0x809490a24081)) = box17503_13_gram1344_run24 := by decide +kernel

private theorem box17503_13_gram1344_run : box17503_13_gram1342_right.bind (run row17503Orientation.signs 27 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031) = box17503_13_gram1344_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031 box17503_13_gram1344_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a8 box17503_13_gram1344_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a24081a94191809052a285928582a095a8a285 box17503_13_gram1344_run16_eq (box17503_13_gram1344_run24_eq)))

def box17503_13_gram1344 : Tree 11 := .close 27 0x809490a24081a94191809052a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031
private theorem box17503_13_gram1344_checked : box17503_13_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1342_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1344_run (by decide +kernel)

def box17503_13_gram1342 : Tree 11 := .split 4 0x90319381a25151a8 1 8 (140125040652363) box17503_13_gram1343 box17503_13_gram1344
private theorem box17503_13_gram1342_checked : box17503_13_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1342_run box17503_13_gram1342_left_eq box17503_13_gram1342_right_eq box17503_13_gram1343_checked box17503_13_gram1344_checked

def box17503_13_gram1336 : Tree 11 := .split 2 0x91a451a4 8 10 (-88835589508002) box17503_13_gram1337 box17503_13_gram1342
private theorem box17503_13_gram1336_checked : box17503_13_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1328_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1336_run box17503_13_gram1336_left_eq box17503_13_gram1336_right_eq box17503_13_gram1337_checked box17503_13_gram1342_checked

def box17503_13_gram1328 : Tree 11 := .split 1 0x8031 1 10 (138346814106349) box17503_13_gram1329 box17503_13_gram1336
private theorem box17503_13_gram1328_checked : box17503_13_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1320_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1328_run box17503_13_gram1328_left_eq box17503_13_gram1328_right_eq box17503_13_gram1329_checked box17503_13_gram1336_checked

def box17503_13_gram1320 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1321 box17503_13_gram1328
private theorem box17503_13_gram1320_checked : box17503_13_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1319_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1320_run box17503_13_gram1320_left_eq box17503_13_gram1320_right_eq box17503_13_gram1321_checked box17503_13_gram1328_checked

private theorem box17503_13_gram1345_run : box17503_13_gram1319_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1319_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1319_right

private def box17503_13_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1345_left : Option (Grid 11) := box17503_13_gram1345_leftRows.map Grid.ofRows
private theorem box17503_13_gram1345_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_right 0 0 1 8 (128102879811978) false = box17503_13_gram1345_left := by decide +kernel

private def box17503_13_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1319_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1345_right : Option (Grid 11) := box17503_13_gram1345_rightRows.map Grid.ofRows
private theorem box17503_13_gram1345_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1319_right 0 0 1 8 (128102879811978) true = box17503_13_gram1345_right := by decide +kernel

private def box17503_13_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1345_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031))).map Grid.toRows)
private def box17503_13_gram1346_run0 : Option (Grid 11) := box17503_13_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1346_run0_eq : (box17503_13_gram1345_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031)) = box17503_13_gram1346_run0 := by decide +kernel

private theorem box17503_13_gram1346_run : box17503_13_gram1345_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031) = box17503_13_gram1346_run0 :=
  box17503_13_gram1346_run0_eq

private def box17503_13_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1346_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1346_left : Option (Grid 11) := box17503_13_gram1346_leftRows.map Grid.ofRows
private theorem box17503_13_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1346_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1346_left := by decide +kernel

private def box17503_13_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1346_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1346_right : Option (Grid 11) := box17503_13_gram1346_rightRows.map Grid.ofRows
private theorem box17503_13_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1346_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1346_right := by decide +kernel

private def box17503_13_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1346_left.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a2859184408184a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_13_gram1347_run0 : Option (Grid 11) := box17503_13_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run0_eq : (box17503_13_gram1346_left.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a2859184408184a082a04081a25184a051a850a8a081)) = box17503_13_gram1347_run0 := by decide +kernel

private def box17503_13_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1347_run0.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a28591844081))).map Grid.toRows)
private def box17503_13_gram1347_run8 : Option (Grid 11) := box17503_13_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run8_eq : (box17503_13_gram1347_run0.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a28591844081)) = box17503_13_gram1347_run8 := by decide +kernel

private def box17503_13_gram1347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1347_run8.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a28591849381))).map Grid.toRows)
private def box17503_13_gram1347_run16 : Option (Grid 11) := box17503_13_gram1347_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run16_eq : (box17503_13_gram1347_run8.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a28591849381)) = box17503_13_gram1347_run16 := by decide +kernel

private def box17503_13_gram1347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1347_run16.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1))).map Grid.toRows)
private def box17503_13_gram1347_run24 : Option (Grid 11) := box17503_13_gram1347_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run24_eq : (box17503_13_gram1347_run16.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1)) = box17503_13_gram1347_run24 := by decide +kernel

private def box17503_13_gram1347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1347_run24.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a0))).map Grid.toRows)
private def box17503_13_gram1347_run32 : Option (Grid 11) := box17503_13_gram1347_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run32_eq : (box17503_13_gram1347_run24.bind (run row17503Orientation.signs 8 0xa9219180a94021303210a28591a421a442939062603292a182a021a0)) = box17503_13_gram1347_run32 := by decide +kernel

private def box17503_13_gram1347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1347_run32.bind (run row17503Orientation.signs 6 0xa9219180a94021303210a285))).map Grid.toRows)
private def box17503_13_gram1347_run40 : Option (Grid 11) := box17503_13_gram1347_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1347_run40_eq : (box17503_13_gram1347_run32.bind (run row17503Orientation.signs 6 0xa9219180a94021303210a285)) = box17503_13_gram1347_run40 := by decide +kernel

private theorem box17503_13_gram1347_run : box17503_13_gram1346_left.bind (run row17503Orientation.signs 46 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a2859184408184a082a04081a25184a051a850a8a081) = box17503_13_gram1347_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a2859184408184a082a04081a25184a051a850a8a081 box17503_13_gram1347_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a28591844081 box17503_13_gram1347_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a28591849381 box17503_13_gram1347_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1 box17503_13_gram1347_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa9219180a94021303210a28591a421a442939062603292a182a021a0 box17503_13_gram1347_run32_eq (box17503_13_gram1347_run40_eq)))))

def box17503_13_gram1347 : Tree 11 := .close 46 0xa9219180a94021303210a28591a421a442939062603292a182a021a03240a92043104298a2859285905292a1a98182a042a021a09580a2859184938143819081408184a082a0a2859184408184a082a04081a25184a051a850a8a081
private theorem box17503_13_gram1347_checked : box17503_13_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1346_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1347_run (by decide +kernel)

private def box17503_13_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1346_right.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a28582a04081a25184a051a850a851a4a041))).map Grid.toRows)
private def box17503_13_gram1348_run0 : Option (Grid 11) := box17503_13_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1348_run0_eq : (box17503_13_gram1346_right.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a28582a04081a25184a051a850a851a4a041)) = box17503_13_gram1348_run0 := by decide +kernel

private def box17503_13_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1348_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a285))).map Grid.toRows)
private def box17503_13_gram1348_run8 : Option (Grid 11) := box17503_13_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1348_run8_eq : (box17503_13_gram1348_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a285)) = box17503_13_gram1348_run8 := by decide +kernel

private def box17503_13_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1348_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a285))).map Grid.toRows)
private def box17503_13_gram1348_run16 : Option (Grid 11) := box17503_13_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1348_run16_eq : (box17503_13_gram1348_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859582905292a1a98182a021a09580a285)) = box17503_13_gram1348_run16 := by decide +kernel

private def box17503_13_gram1348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1348_run16.bind (run row17503Orientation.signs 5 0x809490a29052a940a285))).map Grid.toRows)
private def box17503_13_gram1348_run24 : Option (Grid 11) := box17503_13_gram1348_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1348_run24_eq : (box17503_13_gram1348_run16.bind (run row17503Orientation.signs 5 0x809490a29052a940a285)) = box17503_13_gram1348_run24 := by decide +kernel

private theorem box17503_13_gram1348_run : box17503_13_gram1346_right.bind (run row17503Orientation.signs 29 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a28582a04081a25184a051a850a851a4a041) = box17503_13_gram1348_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a28582a04081a25184a051a850a851a4a041 box17503_13_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a285 box17503_13_gram1348_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a940a2859582905292a1a98182a021a09580a285 box17503_13_gram1348_run16_eq (box17503_13_gram1348_run24_eq)))

def box17503_13_gram1348 : Tree 11 := .close 29 0x809490a29052a940a2859582905292a1a98182a021a09580a2859081408182a0a285918484a082a0a28582a04081a25184a051a850a851a4a041
private theorem box17503_13_gram1348_checked : box17503_13_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1346_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1348_run (by decide +kernel)

def box17503_13_gram1346 : Tree 11 := .split 7 0x90419184408184a040a1a0818031 1 10 (138346814106349) box17503_13_gram1347 box17503_13_gram1348
private theorem box17503_13_gram1346_checked : box17503_13_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1345_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1346_run box17503_13_gram1346_left_eq box17503_13_gram1346_right_eq box17503_13_gram1347_checked box17503_13_gram1348_checked

private def box17503_13_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1345_right.bind (run row17503Orientation.signs 3 0xa081a0838031))).map Grid.toRows)
private def box17503_13_gram1349_run0 : Option (Grid 11) := box17503_13_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1349_run0_eq : (box17503_13_gram1345_right.bind (run row17503Orientation.signs 3 0xa081a0838031)) = box17503_13_gram1349_run0 := by decide +kernel

private theorem box17503_13_gram1349_run : box17503_13_gram1345_right.bind (run row17503Orientation.signs 3 0xa081a0838031) = box17503_13_gram1349_run0 :=
  box17503_13_gram1349_run0_eq

private def box17503_13_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1349_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1349_left : Option (Grid 11) := box17503_13_gram1349_leftRows.map Grid.ofRows
private theorem box17503_13_gram1349_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1349_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1349_left := by decide +kernel

private def box17503_13_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1349_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1349_right : Option (Grid 11) := box17503_13_gram1349_rightRows.map Grid.ofRows
private theorem box17503_13_gram1349_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1349_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1349_right := by decide +kernel

private def box17503_13_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1349_left.bind (run row17503Orientation.signs 2 0x84a1a081))).map Grid.toRows)
private def box17503_13_gram1350_run0 : Option (Grid 11) := box17503_13_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1350_run0_eq : (box17503_13_gram1349_left.bind (run row17503Orientation.signs 2 0x84a1a081)) = box17503_13_gram1350_run0 := by decide +kernel

private theorem box17503_13_gram1350_run : box17503_13_gram1349_left.bind (run row17503Orientation.signs 2 0x84a1a081) = box17503_13_gram1350_run0 :=
  box17503_13_gram1350_run0_eq

private def box17503_13_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1350_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1350_left : Option (Grid 11) := box17503_13_gram1350_leftRows.map Grid.ofRows
private theorem box17503_13_gram1350_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1350_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1350_left := by decide +kernel

private def box17503_13_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1350_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1350_right : Option (Grid 11) := box17503_13_gram1350_rightRows.map Grid.ofRows
private theorem box17503_13_gram1350_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1350_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1350_right := by decide +kernel

private def box17503_13_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1350_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a84081))).map Grid.toRows)
private def box17503_13_gram1351_run0 : Option (Grid 11) := box17503_13_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1351_run0_eq : (box17503_13_gram1350_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a84081)) = box17503_13_gram1351_run0 := by decide +kernel

private def box17503_13_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1351_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1351_run8 : Option (Grid 11) := box17503_13_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1351_run8_eq : (box17503_13_gram1351_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_13_gram1351_run8 := by decide +kernel

private theorem box17503_13_gram1351_run : box17503_13_gram1350_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a84081) = box17503_13_gram1351_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a84081 box17503_13_gram1351_run0_eq (box17503_13_gram1351_run8_eq)

private def box17503_13_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1351_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1351_left : Option (Grid 11) := box17503_13_gram1351_leftRows.map Grid.ofRows
private theorem box17503_13_gram1351_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1351_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1351_left := by decide +kernel

private def box17503_13_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1351_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1351_right : Option (Grid 11) := box17503_13_gram1351_rightRows.map Grid.ofRows
private theorem box17503_13_gram1351_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1351_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1351_right := by decide +kernel

private def box17503_13_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1351_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408184a021a0958050a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1352_run0 : Option (Grid 11) := box17503_13_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1352_run0_eq : (box17503_13_gram1351_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408184a021a0958050a8a2859184908484a1a0814081803182a0)) = box17503_13_gram1352_run0 := by decide +kernel

private def box17503_13_gram1352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1352_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408184a021a0958050a8))).map Grid.toRows)
private def box17503_13_gram1352_run8 : Option (Grid 11) := box17503_13_gram1352_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1352_run8_eq : (box17503_13_gram1352_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408184a021a0958050a8)) = box17503_13_gram1352_run8 := by decide +kernel

private def box17503_13_gram1352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1352_run8.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_13_gram1352_run16 : Option (Grid 11) := box17503_13_gram1352_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1352_run16_eq : (box17503_13_gram1352_run8.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_13_gram1352_run16 := by decide +kernel

private theorem box17503_13_gram1352_run : box17503_13_gram1351_left.bind (run row17503Orientation.signs 19 0x43104098905292a1a9814381408184a021a0958050a8a2859184908484a1a0814081803182a0) = box17503_13_gram1352_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x43104098905292a1a9814381408184a021a0958050a8a2859184908484a1a0814081803182a0 box17503_13_gram1352_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x43104098905292a1a9814381408184a021a0958050a8 box17503_13_gram1352_run8_eq (box17503_13_gram1352_run16_eq))

def box17503_13_gram1352 : Tree 11 := .close 19 0x43104098905292a1a9814381408184a021a0958050a8a2859184908484a1a0814081803182a0
private theorem box17503_13_gram1352_checked : box17503_13_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1351_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1352_run (by decide +kernel)

private def box17503_13_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1351_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram1353_run0 : Option (Grid 11) := box17503_13_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1353_run0_eq : (box17503_13_gram1351_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0958050a89184908484a1a08140818031)) = box17503_13_gram1353_run0 := by decide +kernel

private def box17503_13_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1353_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0))).map Grid.toRows)
private def box17503_13_gram1353_run8 : Option (Grid 11) := box17503_13_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1353_run8_eq : (box17503_13_gram1353_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0)) = box17503_13_gram1353_run8 := by decide +kernel

private def box17503_13_gram1353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1353_run8.bind (run row17503Orientation.signs 7 0xa092905292a190a1a041a940a920))).map Grid.toRows)
private def box17503_13_gram1353_run16 : Option (Grid 11) := box17503_13_gram1353_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1353_run16_eq : (box17503_13_gram1353_run8.bind (run row17503Orientation.signs 7 0xa092905292a190a1a041a940a920)) = box17503_13_gram1353_run16 := by decide +kernel

private theorem box17503_13_gram1353_run : box17503_13_gram1351_right.bind (run row17503Orientation.signs 23 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0958050a89184908484a1a08140818031) = box17503_13_gram1353_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0958050a89184908484a1a08140818031 box17503_13_gram1353_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0 box17503_13_gram1353_run8_eq (box17503_13_gram1353_run16_eq))

def box17503_13_gram1353 : Tree 11 := .close 23 0xa092905292a190a1a041a940a9204098a285905292a1a981408182a021a0958050a89184908484a1a08140818031
private theorem box17503_13_gram1353_checked : box17503_13_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1351_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1353_run (by decide +kernel)

def box17503_13_gram1351 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a84081 1 8 (140125040652363) box17503_13_gram1352 box17503_13_gram1353
private theorem box17503_13_gram1351_checked : box17503_13_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1350_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1351_run box17503_13_gram1351_left_eq box17503_13_gram1351_right_eq box17503_13_gram1352_checked box17503_13_gram1353_checked

private def box17503_13_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1350_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904184a051a840a1a081))).map Grid.toRows)
private def box17503_13_gram1354_run0 : Option (Grid 11) := box17503_13_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1354_run0_eq : (box17503_13_gram1350_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904184a051a840a1a081)) = box17503_13_gram1354_run0 := by decide +kernel

private def box17503_13_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1354_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram1354_run8 : Option (Grid 11) := box17503_13_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1354_run8_eq : (box17503_13_gram1354_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram1354_run8 := by decide +kernel

private theorem box17503_13_gram1354_run : box17503_13_gram1350_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a251904184a051a840a1a081) = box17503_13_gram1354_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a251904184a051a840a1a081 box17503_13_gram1354_run0_eq (box17503_13_gram1354_run8_eq)

private def box17503_13_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1354_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1354_left : Option (Grid 11) := box17503_13_gram1354_leftRows.map Grid.ofRows
private theorem box17503_13_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1354_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1354_left := by decide +kernel

private def box17503_13_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1354_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1354_right : Option (Grid 11) := box17503_13_gram1354_rightRows.map Grid.ofRows
private theorem box17503_13_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1354_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1354_right := by decide +kernel

private def box17503_13_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1354_left.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1355_run0 : Option (Grid 11) := box17503_13_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1355_run0_eq : (box17503_13_gram1354_left.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0)) = box17503_13_gram1355_run0 := by decide +kernel

private def box17503_13_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1355_run0.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a285))).map Grid.toRows)
private def box17503_13_gram1355_run8 : Option (Grid 11) := box17503_13_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1355_run8_eq : (box17503_13_gram1355_run0.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a285)) = box17503_13_gram1355_run8 := by decide +kernel

private def box17503_13_gram1355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1355_run8.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a0))).map Grid.toRows)
private def box17503_13_gram1355_run16 : Option (Grid 11) := box17503_13_gram1355_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1355_run16_eq : (box17503_13_gram1355_run8.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a0)) = box17503_13_gram1355_run16 := by decide +kernel

private def box17503_13_gram1355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1355_run16.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582))).map Grid.toRows)
private def box17503_13_gram1355_run24 : Option (Grid 11) := box17503_13_gram1355_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1355_run24_eq : (box17503_13_gram1355_run16.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28592859184908495439582)) = box17503_13_gram1355_run24 := by decide +kernel

private def box17503_13_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1355_run24.bind (run row17503Orientation.signs 4 0x9342938142a09180))).map Grid.toRows)
private def box17503_13_gram1355_run32 : Option (Grid 11) := box17503_13_gram1355_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1355_run32_eq : (box17503_13_gram1355_run24.bind (run row17503Orientation.signs 4 0x9342938142a09180)) = box17503_13_gram1355_run32 := by decide +kernel

private theorem box17503_13_gram1355_run : box17503_13_gram1354_left.bind (run row17503Orientation.signs 36 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0) = box17503_13_gram1355_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0 box17503_13_gram1355_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a285 box17503_13_gram1355_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a0 box17503_13_gram1355_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9342938142a0918032404298a28592859184908495439582 box17503_13_gram1355_run24_eq (box17503_13_gram1355_run32_eq))))

def box17503_13_gram1355 : Tree 11 := .close 36 0x9342938142a0918032404298a28592859184908495439582905254a192a1a98193814381408184a082a042a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0
private theorem box17503_13_gram1355_checked : box17503_13_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1354_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1355_run (by decide +kernel)

private def box17503_13_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1354_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1356_run0 : Option (Grid 11) := box17503_13_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1356_run0_eq : (box17503_13_gram1354_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8a285918484a1a381a0814081803182a0)) = box17503_13_gram1356_run0 := by decide +kernel

private def box17503_13_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1356_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8))).map Grid.toRows)
private def box17503_13_gram1356_run8 : Option (Grid 11) := box17503_13_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1356_run8_eq : (box17503_13_gram1356_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8)) = box17503_13_gram1356_run8 := by decide +kernel

private def box17503_13_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1356_run8.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a981))).map Grid.toRows)
private def box17503_13_gram1356_run16 : Option (Grid 11) := box17503_13_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1356_run16_eq : (box17503_13_gram1356_run8.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a981)) = box17503_13_gram1356_run16 := by decide +kernel

private theorem box17503_13_gram1356_run : box17503_13_gram1354_right.bind (run row17503Orientation.signs 24 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8a285918484a1a381a0814081803182a0) = box17503_13_gram1356_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8a285918484a1a381a0814081803182a0 box17503_13_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8 box17503_13_gram1356_run8_eq (box17503_13_gram1356_run16_eq))

def box17503_13_gram1356 : Tree 11 := .close 24 0x8094905292859543958254a192a1a98193814381408184a082a021a053a850a8a285918484a1a381a0814081803182a0
private theorem box17503_13_gram1356_checked : box17503_13_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1354_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1356_run (by decide +kernel)

def box17503_13_gram1354 : Tree 11 := .split 10 0xa28582a0a28582a0a251904184a051a840a1a081 1 8 (140125040652363) box17503_13_gram1355 box17503_13_gram1356
private theorem box17503_13_gram1354_checked : box17503_13_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1350_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1354_run box17503_13_gram1354_left_eq box17503_13_gram1354_right_eq box17503_13_gram1355_checked box17503_13_gram1356_checked

def box17503_13_gram1350 : Tree 11 := .split 2 0x84a1a081 8 10 (-64079977208828) box17503_13_gram1351 box17503_13_gram1354
private theorem box17503_13_gram1350_checked : box17503_13_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1349_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1350_run box17503_13_gram1350_left_eq box17503_13_gram1350_right_eq box17503_13_gram1351_checked box17503_13_gram1354_checked

private def box17503_13_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1349_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram1357_run0 : Option (Grid 11) := box17503_13_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1357_run0_eq : (box17503_13_gram1349_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram1357_run0 := by decide +kernel

private theorem box17503_13_gram1357_run : box17503_13_gram1349_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram1357_run0 :=
  box17503_13_gram1357_run0_eq

private def box17503_13_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1357_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1357_left : Option (Grid 11) := box17503_13_gram1357_leftRows.map Grid.ofRows
private theorem box17503_13_gram1357_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1357_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1357_left := by decide +kernel

private def box17503_13_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1357_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1357_right : Option (Grid 11) := box17503_13_gram1357_rightRows.map Grid.ofRows
private theorem box17503_13_gram1357_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1357_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1357_right := by decide +kernel

private def box17503_13_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1357_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram1358_run0 : Option (Grid 11) := box17503_13_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1358_run0_eq : (box17503_13_gram1357_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram1358_run0 := by decide +kernel

private theorem box17503_13_gram1358_run : box17503_13_gram1357_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8) = box17503_13_gram1358_run0 :=
  box17503_13_gram1358_run0_eq

private def box17503_13_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1358_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1358_left : Option (Grid 11) := box17503_13_gram1358_leftRows.map Grid.ofRows
private theorem box17503_13_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1358_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1358_left := by decide +kernel

private def box17503_13_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1358_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1358_right : Option (Grid 11) := box17503_13_gram1358_rightRows.map Grid.ofRows
private theorem box17503_13_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1358_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1358_right := by decide +kernel

private def box17503_13_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1358_left.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a14381408182a053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1359_run0 : Option (Grid 11) := box17503_13_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1359_run0_eq : (box17503_13_gram1358_left.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a14381408182a053a851a850a884a1a3819381a0818031)) = box17503_13_gram1359_run0 := by decide +kernel

private def box17503_13_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1359_run0.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a14381408182a0))).map Grid.toRows)
private def box17503_13_gram1359_run8 : Option (Grid 11) := box17503_13_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1359_run8_eq : (box17503_13_gram1359_run0.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a14381408182a0)) = box17503_13_gram1359_run8 := by decide +kernel

private def box17503_13_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1359_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_13_gram1359_run16 : Option (Grid 11) := box17503_13_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1359_run16_eq : (box17503_13_gram1359_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_13_gram1359_run16 := by decide +kernel

private theorem box17503_13_gram1359_run : box17503_13_gram1358_left.bind (run row17503Orientation.signs 18 0x80949052408184a09285954354a14381408182a053a851a850a884a1a3819381a0818031) = box17503_13_gram1359_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80949052408184a09285954354a14381408182a053a851a850a884a1a3819381a0818031 box17503_13_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80949052408184a09285954354a14381408182a0 box17503_13_gram1359_run8_eq (box17503_13_gram1359_run16_eq))

def box17503_13_gram1359 : Tree 11 := .close 18 0x80949052408184a09285954354a14381408182a053a851a850a884a1a3819381a0818031
private theorem box17503_13_gram1359_checked : box17503_13_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1359_run (by decide +kernel)

private def box17503_13_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1358_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1360_run0 : Option (Grid 11) := box17503_13_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1360_run0_eq : (box17503_13_gram1358_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_13_gram1360_run0 := by decide +kernel

private def box17503_13_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1360_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_13_gram1360_run8 : Option (Grid 11) := box17503_13_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1360_run8_eq : (box17503_13_gram1360_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a8)) = box17503_13_gram1360_run8 := by decide +kernel

private def box17503_13_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1360_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943))).map Grid.toRows)
private def box17503_13_gram1360_run16 : Option (Grid 11) := box17503_13_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1360_run16_eq : (box17503_13_gram1360_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943)) = box17503_13_gram1360_run16 := by decide +kernel

private theorem box17503_13_gram1360_run : box17503_13_gram1358_right.bind (run row17503Orientation.signs 22 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_13_gram1360_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_13_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a2859285a943954354a1a98193814381408182a053a8 box17503_13_gram1360_run8_eq (box17503_13_gram1360_run16_eq))

def box17503_13_gram1360 : Tree 11 := .close 22 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1360_checked : box17503_13_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1358_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1360_run (by decide +kernel)

def box17503_13_gram1358 : Tree 11 := .split 8 0xa28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram1359 box17503_13_gram1360
private theorem box17503_13_gram1358_checked : box17503_13_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1357_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1358_run box17503_13_gram1358_left_eq box17503_13_gram1358_right_eq box17503_13_gram1359_checked box17503_13_gram1360_checked

private def box17503_13_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1357_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a884a1a081))).map Grid.toRows)
private def box17503_13_gram1361_run0 : Option (Grid 11) := box17503_13_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1361_run0_eq : (box17503_13_gram1357_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a884a1a081)) = box17503_13_gram1361_run0 := by decide +kernel

private def box17503_13_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1361_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram1361_run8 : Option (Grid 11) := box17503_13_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1361_run8_eq : (box17503_13_gram1361_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram1361_run8 := by decide +kernel

private theorem box17503_13_gram1361_run : box17503_13_gram1357_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a25151a884a1a081) = box17503_13_gram1361_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a25151a884a1a081 box17503_13_gram1361_run0_eq (box17503_13_gram1361_run8_eq)

private def box17503_13_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1361_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1361_left : Option (Grid 11) := box17503_13_gram1361_leftRows.map Grid.ofRows
private theorem box17503_13_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1361_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1361_left := by decide +kernel

private def box17503_13_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1361_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1361_right : Option (Grid 11) := box17503_13_gram1361_rightRows.map Grid.ofRows
private theorem box17503_13_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1361_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1361_right := by decide +kernel

private def box17503_13_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1361_left.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1362_run0 : Option (Grid 11) := box17503_13_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1362_run0_eq : (box17503_13_gram1361_left.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0)) = box17503_13_gram1362_run0 := by decide +kernel

private def box17503_13_gram1362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1362_run0.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8))).map Grid.toRows)
private def box17503_13_gram1362_run8 : Option (Grid 11) := box17503_13_gram1362_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1362_run8_eq : (box17503_13_gram1362_run0.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8)) = box17503_13_gram1362_run8 := by decide +kernel

private def box17503_13_gram1362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1362_run8.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a1))).map Grid.toRows)
private def box17503_13_gram1362_run16 : Option (Grid 11) := box17503_13_gram1362_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1362_run16_eq : (box17503_13_gram1362_run8.bind (run row17503Orientation.signs 8 0x8143439293429381438184a042a032404298a28592859184954354a1)) = box17503_13_gram1362_run16 := by decide +kernel

private def box17503_13_gram1362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1362_run16.bind (run row17503Orientation.signs 6 0x8143439293429381438184a0))).map Grid.toRows)
private def box17503_13_gram1362_run24 : Option (Grid 11) := box17503_13_gram1362_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1362_run24_eq : (box17503_13_gram1362_run16.bind (run row17503Orientation.signs 6 0x8143439293429381438184a0)) = box17503_13_gram1362_run24 := by decide +kernel

private theorem box17503_13_gram1362_run : box17503_13_gram1361_left.bind (run row17503Orientation.signs 30 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0) = box17503_13_gram1362_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0 box17503_13_gram1362_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8 box17503_13_gram1362_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8143439293429381438184a042a032404298a28592859184954354a1 box17503_13_gram1362_run16_eq (box17503_13_gram1362_run24_eq)))

def box17503_13_gram1362 : Tree 11 := .close 30 0x8143439293429381438184a042a032404298a28592859184954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0
private theorem box17503_13_gram1362_checked : box17503_13_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1361_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1362_run (by decide +kernel)

private def box17503_13_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1361_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1363_run0 : Option (Grid 11) := box17503_13_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1363_run0_eq : (box17503_13_gram1361_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_13_gram1363_run0 := by decide +kernel

private def box17503_13_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1363_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_13_gram1363_run8 : Option (Grid 11) := box17503_13_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1363_run8_eq : (box17503_13_gram1363_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_13_gram1363_run8 := by decide +kernel

private def box17503_13_gram1363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1363_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1363_run16 : Option (Grid 11) := box17503_13_gram1363_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1363_run16_eq : (box17503_13_gram1363_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1363_run16 := by decide +kernel

private theorem box17503_13_gram1363_run : box17503_13_gram1361_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_13_gram1363_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_13_gram1363_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_13_gram1363_run8_eq (box17503_13_gram1363_run16_eq))

def box17503_13_gram1363 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1363_checked : box17503_13_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1361_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1363_run (by decide +kernel)

def box17503_13_gram1361 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a25151a884a1a081 1 8 (140125040652363) box17503_13_gram1362 box17503_13_gram1363
private theorem box17503_13_gram1361_checked : box17503_13_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1357_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1361_run box17503_13_gram1361_left_eq box17503_13_gram1361_right_eq box17503_13_gram1362_checked box17503_13_gram1363_checked

def box17503_13_gram1357 : Tree 11 := .split 1 0xa041 8 10 (-64079977208828) box17503_13_gram1358 box17503_13_gram1361
private theorem box17503_13_gram1357_checked : box17503_13_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1349_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1357_run box17503_13_gram1357_left_eq box17503_13_gram1357_right_eq box17503_13_gram1358_checked box17503_13_gram1361_checked

def box17503_13_gram1349 : Tree 11 := .split 3 0xa081a0838031 1 10 (138346814106349) box17503_13_gram1350 box17503_13_gram1357
private theorem box17503_13_gram1349_checked : box17503_13_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1345_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1349_run box17503_13_gram1349_left_eq box17503_13_gram1349_right_eq box17503_13_gram1350_checked box17503_13_gram1357_checked

def box17503_13_gram1345 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1346 box17503_13_gram1349
private theorem box17503_13_gram1345_checked : box17503_13_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1319_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1345_run box17503_13_gram1345_left_eq box17503_13_gram1345_right_eq box17503_13_gram1346_checked box17503_13_gram1349_checked

def box17503_13_gram1319 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-76457783358415) box17503_13_gram1320 box17503_13_gram1345
theorem box17503_13_gram1319_checked : box17503_13_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1285_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1319_run box17503_13_gram1319_left_eq box17503_13_gram1319_right_eq box17503_13_gram1320_checked box17503_13_gram1345_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
