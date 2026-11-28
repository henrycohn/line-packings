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
private theorem box36647_14_gram875_run : box36647_14_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1_right

private def box36647_14_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1_right 0 0 5 6 (102039267064658) false).map Grid.toRows)
private def box36647_14_gram875_left : Option (Grid 11) := box36647_14_gram875_leftRows.map Grid.ofRows
private theorem box36647_14_gram875_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1_right 0 0 5 6 (102039267064658) false = box36647_14_gram875_left := by decide +kernel

private def box36647_14_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1_right 0 0 5 6 (102039267064658) true).map Grid.toRows)
private def box36647_14_gram875_right : Option (Grid 11) := box36647_14_gram875_rightRows.map Grid.ofRows
private theorem box36647_14_gram875_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1_right 0 0 5 6 (102039267064658) true = box36647_14_gram875_right := by decide +kernel

private def box36647_14_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram875_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_14_gram876_run0 : Option (Grid 11) := box36647_14_gram876_run0Rows.map Grid.ofRows
private theorem box36647_14_gram876_run0_eq : (box36647_14_gram875_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_14_gram876_run0 := by decide +kernel

private theorem box36647_14_gram876_run : box36647_14_gram875_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_14_gram876_run0 :=
  box36647_14_gram876_run0_eq

private def box36647_14_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram876_run0 0 0 4 5 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram876_left : Option (Grid 11) := box36647_14_gram876_leftRows.map Grid.ofRows
private theorem box36647_14_gram876_left_eq : splitChild? row36647Orientation.signs box36647_14_gram876_run0 0 0 4 5 (52726045636846) false = box36647_14_gram876_left := by decide +kernel

private def box36647_14_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram876_run0 0 0 4 5 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram876_right : Option (Grid 11) := box36647_14_gram876_rightRows.map Grid.ofRows
private theorem box36647_14_gram876_right_eq : splitChild? row36647Orientation.signs box36647_14_gram876_run0 0 0 4 5 (52726045636846) true = box36647_14_gram876_right := by decide +kernel

private def box36647_14_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram876_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_14_gram877_run0 : Option (Grid 11) := box36647_14_gram877_run0Rows.map Grid.ofRows
private theorem box36647_14_gram877_run0_eq : (box36647_14_gram876_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_14_gram877_run0 := by decide +kernel

private theorem box36647_14_gram877_run : box36647_14_gram876_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_14_gram877_run0 :=
  box36647_14_gram877_run0_eq

private def box36647_14_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram877_run0 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram877_left : Option (Grid 11) := box36647_14_gram877_leftRows.map Grid.ofRows
private theorem box36647_14_gram877_left_eq : splitChild? row36647Orientation.signs box36647_14_gram877_run0 0 0 4 6 (-52726045636846) false = box36647_14_gram877_left := by decide +kernel

private def box36647_14_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram877_run0 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram877_right : Option (Grid 11) := box36647_14_gram877_rightRows.map Grid.ofRows
private theorem box36647_14_gram877_right_eq : splitChild? row36647Orientation.signs box36647_14_gram877_run0 0 0 4 6 (-52726045636846) true = box36647_14_gram877_right := by decide +kernel

private def box36647_14_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram877_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_14_gram878_run0 : Option (Grid 11) := box36647_14_gram878_run0Rows.map Grid.ofRows
private theorem box36647_14_gram878_run0_eq : (box36647_14_gram877_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_14_gram878_run0 := by decide +kernel

private theorem box36647_14_gram878_run : box36647_14_gram877_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_14_gram878_run0 :=
  box36647_14_gram878_run0_eq

private def box36647_14_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram878_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram878_left : Option (Grid 11) := box36647_14_gram878_leftRows.map Grid.ofRows
private theorem box36647_14_gram878_left_eq : splitChild? row36647Orientation.signs box36647_14_gram878_run0 0 0 5 6 (52726045636846) false = box36647_14_gram878_left := by decide +kernel

private def box36647_14_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram878_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram878_right : Option (Grid 11) := box36647_14_gram878_rightRows.map Grid.ofRows
private theorem box36647_14_gram878_right_eq : splitChild? row36647Orientation.signs box36647_14_gram878_run0 0 0 5 6 (52726045636846) true = box36647_14_gram878_right := by decide +kernel

private def box36647_14_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram878_left.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a26521656194915465a221a661a5a2659564))).map Grid.toRows)
private def box36647_14_gram879_run0 : Option (Grid 11) := box36647_14_gram879_run0Rows.map Grid.ofRows
private theorem box36647_14_gram879_run0_eq : (box36647_14_gram878_left.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a26521656194915465a221a661a5a2659564)) = box36647_14_gram879_run0 := by decide +kernel

private def box36647_14_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run0.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a265))).map Grid.toRows)
private def box36647_14_gram879_run8 : Option (Grid 11) := box36647_14_gram879_run8Rows.map Grid.ofRows
private theorem box36647_14_gram879_run8_eq : (box36647_14_gram879_run0.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a265)) = box36647_14_gram879_run8 := by decide +kernel

private def box36647_14_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run8.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4))).map Grid.toRows)
private def box36647_14_gram879_run16 : Option (Grid 11) := box36647_14_gram879_run16Rows.map Grid.ofRows
private theorem box36647_14_gram879_run16_eq : (box36647_14_gram879_run8.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4)) = box36647_14_gram879_run16 := by decide +kernel

private def box36647_14_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run16.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021))).map Grid.toRows)
private def box36647_14_gram879_run24 : Option (Grid 11) := box36647_14_gram879_run24Rows.map Grid.ofRows
private theorem box36647_14_gram879_run24_eq : (box36647_14_gram879_run16.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021)) = box36647_14_gram879_run24 := by decide +kernel

private def box36647_14_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run24.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194))).map Grid.toRows)
private def box36647_14_gram879_run32 : Option (Grid 11) := box36647_14_gram879_run32Rows.map Grid.ofRows
private theorem box36647_14_gram879_run32_eq : (box36647_14_gram879_run24.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194)) = box36647_14_gram879_run32 := by decide +kernel

private def box36647_14_gram879_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run32.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165))).map Grid.toRows)
private def box36647_14_gram879_run40 : Option (Grid 11) := box36647_14_gram879_run40Rows.map Grid.ofRows
private theorem box36647_14_gram879_run40_eq : (box36647_14_gram879_run32.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165)) = box36647_14_gram879_run40 := by decide +kernel

private def box36647_14_gram879_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run40.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a1))).map Grid.toRows)
private def box36647_14_gram879_run48 : Option (Grid 11) := box36647_14_gram879_run48Rows.map Grid.ofRows
private theorem box36647_14_gram879_run48_eq : (box36647_14_gram879_run40.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a1)) = box36647_14_gram879_run48 := by decide +kernel

private def box36647_14_gram879_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run48.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a265))).map Grid.toRows)
private def box36647_14_gram879_run56 : Option (Grid 11) := box36647_14_gram879_run56Rows.map Grid.ofRows
private theorem box36647_14_gram879_run56_eq : (box36647_14_gram879_run48.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a265)) = box36647_14_gram879_run56 := by decide +kernel

private def box36647_14_gram879_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run56.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461))).map Grid.toRows)
private def box36647_14_gram879_run64 : Option (Grid 11) := box36647_14_gram879_run64Rows.map Grid.ofRows
private theorem box36647_14_gram879_run64_eq : (box36647_14_gram879_run56.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461)) = box36647_14_gram879_run64 := by decide +kernel

private def box36647_14_gram879_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run64.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a265765460547083))).map Grid.toRows)
private def box36647_14_gram879_run72 : Option (Grid 11) := box36647_14_gram879_run72Rows.map Grid.ofRows
private theorem box36647_14_gram879_run72_eq : (box36647_14_gram879_run64.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a265765460547083)) = box36647_14_gram879_run72 := by decide +kernel

private def box36647_14_gram879_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run72.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1))).map Grid.toRows)
private def box36647_14_gram879_run80 : Option (Grid 11) := box36647_14_gram879_run80Rows.map Grid.ofRows
private theorem box36647_14_gram879_run80_eq : (box36647_14_gram879_run72.bind (run row36647Orientation.signs 8 0x7496a765a465a265a16521657654605470a365a2a06250a1)) = box36647_14_gram879_run80 := by decide +kernel

private def box36647_14_gram879_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_run80.bind (run row36647Orientation.signs 4 0x7496a765a465a265))).map Grid.toRows)
private def box36647_14_gram879_run88 : Option (Grid 11) := box36647_14_gram879_run88Rows.map Grid.ofRows
private theorem box36647_14_gram879_run88_eq : (box36647_14_gram879_run80.bind (run row36647Orientation.signs 4 0x7496a765a465a265)) = box36647_14_gram879_run88 := by decide +kernel

private theorem box36647_14_gram879_run : box36647_14_gram878_left.bind (run row36647Orientation.signs 92 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a26521656194915465a221a661a5a2659564) = box36647_14_gram879_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a26521656194915465a221a661a5a2659564 box36647_14_gram879_run0_eq (run_from_eq row36647Orientation.signs 8 76 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a265 box36647_14_gram879_run8_eq (run_from_eq row36647Orientation.signs 8 68 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4 box36647_14_gram879_run16_eq (run_from_eq row36647Orientation.signs 8 60 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021 box36647_14_gram879_run24_eq (run_from_eq row36647Orientation.signs 8 52 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194 box36647_14_gram879_run32_eq (run_from_eq row36647Orientation.signs 8 44 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165 box36647_14_gram879_run40_eq (run_from_eq row36647Orientation.signs 8 36 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a1 box36647_14_gram879_run48_eq (run_from_eq row36647Orientation.signs 8 28 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a265 box36647_14_gram879_run56_eq (run_from_eq row36647Orientation.signs 8 20 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461 box36647_14_gram879_run64_eq (run_from_eq row36647Orientation.signs 8 12 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a265765460547083 box36647_14_gram879_run72_eq (run_from_eq row36647Orientation.signs 8 4 0x7496a765a465a265a16521657654605470a365a2a06250a1 box36647_14_gram879_run80_eq (box36647_14_gram879_run88_eq)))))))))))

private def box36647_14_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram879_run88 0 0 4 6 (-77382656350752) false).map Grid.toRows)
private def box36647_14_gram879_left : Option (Grid 11) := box36647_14_gram879_leftRows.map Grid.ofRows
private theorem box36647_14_gram879_left_eq : splitChild? row36647Orientation.signs box36647_14_gram879_run88 0 0 4 6 (-77382656350752) false = box36647_14_gram879_left := by decide +kernel

private def box36647_14_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram879_run88 0 0 4 6 (-77382656350752) true).map Grid.toRows)
private def box36647_14_gram879_right : Option (Grid 11) := box36647_14_gram879_rightRows.map Grid.ofRows
private theorem box36647_14_gram879_right_eq : splitChild? row36647Orientation.signs box36647_14_gram879_run88 0 0 4 6 (-77382656350752) true = box36647_14_gram879_right := by decide +kernel

private def box36647_14_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_left.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a2609290724072a06250a1a3815461502131a0))).map Grid.toRows)
private def box36647_14_gram880_run0 : Option (Grid 11) := box36647_14_gram880_run0Rows.map Grid.ofRows
private theorem box36647_14_gram880_run0_eq : (box36647_14_gram879_left.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a2609290724072a06250a1a3815461502131a0)) = box36647_14_gram880_run0 := by decide +kernel

private def box36647_14_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run0.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a26092))).map Grid.toRows)
private def box36647_14_gram880_run8 : Option (Grid 11) := box36647_14_gram880_run8Rows.map Grid.ofRows
private theorem box36647_14_gram880_run8_eq : (box36647_14_gram880_run0.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a26092)) = box36647_14_gram880_run8 := by decide +kernel

private def box36647_14_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run8.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a165216540656194))).map Grid.toRows)
private def box36647_14_gram880_run16 : Option (Grid 11) := box36647_14_gram880_run16Rows.map Grid.ofRows
private theorem box36647_14_gram880_run16_eq : (box36647_14_gram880_run8.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a165216540656194)) = box36647_14_gram880_run16 := by decide +kernel

private def box36647_14_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run16.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210))).map Grid.toRows)
private def box36647_14_gram880_run24 : Option (Grid 11) := box36647_14_gram880_run24Rows.map Grid.ofRows
private theorem box36647_14_gram880_run24_eq : (box36647_14_gram880_run16.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210)) = box36647_14_gram880_run24 := by decide +kernel

private def box36647_14_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run24.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a381))).map Grid.toRows)
private def box36647_14_gram880_run32 : Option (Grid 11) := box36647_14_gram880_run32Rows.map Grid.ofRows
private theorem box36647_14_gram880_run32_eq : (box36647_14_gram880_run24.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a381)) = box36647_14_gram880_run32 := by decide +kernel

private def box36647_14_gram880_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run32.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072))).map Grid.toRows)
private def box36647_14_gram880_run40 : Option (Grid 11) := box36647_14_gram880_run40Rows.map Grid.ofRows
private theorem box36647_14_gram880_run40_eq : (box36647_14_gram880_run32.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072)) = box36647_14_gram880_run40 := by decide +kernel

private def box36647_14_gram880_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run40.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a521659864))).map Grid.toRows)
private def box36647_14_gram880_run48 : Option (Grid 11) := box36647_14_gram880_run48Rows.map Grid.ofRows
private theorem box36647_14_gram880_run48_eq : (box36647_14_gram880_run40.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a521659864)) = box36647_14_gram880_run48 := by decide +kernel

private def box36647_14_gram880_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run48.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a750))).map Grid.toRows)
private def box36647_14_gram880_run56 : Option (Grid 11) := box36647_14_gram880_run56Rows.map Grid.ofRows
private theorem box36647_14_gram880_run56_eq : (box36647_14_gram880_run48.bind (run row36647Orientation.signs 8 0xa0737092a0626052a732a3813251605131a0a790a750)) = box36647_14_gram880_run56 := by decide +kernel

private def box36647_14_gram880_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram880_run56.bind (run row36647Orientation.signs 3 0xa0737092a062))).map Grid.toRows)
private def box36647_14_gram880_run64 : Option (Grid 11) := box36647_14_gram880_run64Rows.map Grid.ofRows
private theorem box36647_14_gram880_run64_eq : (box36647_14_gram880_run56.bind (run row36647Orientation.signs 3 0xa0737092a062)) = box36647_14_gram880_run64 := by decide +kernel

private theorem box36647_14_gram880_run : box36647_14_gram879_left.bind (run row36647Orientation.signs 67 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a2609290724072a06250a1a3815461502131a0) = box36647_14_gram880_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a2609290724072a06250a1a3815461502131a0 box36647_14_gram880_run0_eq (run_from_eq row36647Orientation.signs 8 51 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a26092 box36647_14_gram880_run8_eq (run_from_eq row36647Orientation.signs 8 43 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a165216540656194 box36647_14_gram880_run16_eq (run_from_eq row36647Orientation.signs 8 35 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210 box36647_14_gram880_run24_eq (run_from_eq row36647Orientation.signs 8 27 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a381 box36647_14_gram880_run32_eq (run_from_eq row36647Orientation.signs 8 19 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072 box36647_14_gram880_run40_eq (run_from_eq row36647Orientation.signs 8 11 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a521659864 box36647_14_gram880_run48_eq (run_from_eq row36647Orientation.signs 8 3 0xa0737092a0626052a732a3813251605131a0a790a750 box36647_14_gram880_run56_eq (box36647_14_gram880_run64_eq))))))))

def box36647_14_gram880 : Tree 11 := .close 67 0xa0737092a0626052a732a3813251605131a0a790a7503210539750977296928682a52165986495647654708365a28792749280929072a9629362a0625062605286a163a1a38185615461506190416041803131a03210928682a5a2654265a1652165406561949864856491648164605470a365a2609290724072a06250a1a3815461502131a0
private theorem box36647_14_gram880_checked : box36647_14_gram880.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram879_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram880_run (by decide +kernel)

private def box36647_14_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram879_right.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062506254616041803131a0421092a682a540656194a9649864856460929072a962))).map Grid.toRows)
private def box36647_14_gram881_run0 : Option (Grid 11) := box36647_14_gram881_run0Rows.map Grid.ofRows
private theorem box36647_14_gram881_run0_eq : (box36647_14_gram879_right.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062506254616041803131a0421092a682a540656194a9649864856460929072a962)) = box36647_14_gram881_run0 := by decide +kernel

private def box36647_14_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram881_run0.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062506254616041803131a0421092a682a5))).map Grid.toRows)
private def box36647_14_gram881_run8 : Option (Grid 11) := box36647_14_gram881_run8Rows.map Grid.ofRows
private theorem box36647_14_gram881_run8_eq : (box36647_14_gram881_run0.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062506254616041803131a0421092a682a5)) = box36647_14_gram881_run8 := by decide +kernel

private def box36647_14_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram881_run8.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062))).map Grid.toRows)
private def box36647_14_gram881_run16 : Option (Grid 11) := box36647_14_gram881_run16Rows.map Grid.ofRows
private theorem box36647_14_gram881_run16_eq : (box36647_14_gram881_run8.bind (run row36647Orientation.signs 8 0x40757465765470838792769274928062)) = box36647_14_gram881_run16 := by decide +kernel

private theorem box36647_14_gram881_run : box36647_14_gram879_right.bind (run row36647Orientation.signs 24 0x40757465765470838792769274928062506254616041803131a0421092a682a540656194a9649864856460929072a962) = box36647_14_gram881_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40757465765470838792769274928062506254616041803131a0421092a682a540656194a9649864856460929072a962 box36647_14_gram881_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40757465765470838792769274928062506254616041803131a0421092a682a5 box36647_14_gram881_run8_eq (box36647_14_gram881_run16_eq))

def box36647_14_gram881 : Tree 11 := .close 24 0x40757465765470838792769274928062506254616041803131a0421092a682a540656194a9649864856460929072a962
private theorem box36647_14_gram881_checked : box36647_14_gram881.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram879_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram881_run (by decide +kernel)

def box36647_14_gram879 : Tree 11 := .split 92 0x7496a765a465a265a16521657654605470a365a2a06250a1a38131a07496a765a26576546054708365a2879276927492a06250a1a3815461a3614251502163814081928682a5a2654265a16521659864605465a2a06286a180a150a18561546140515021a265a165216561946384a06286a1438191866194986481649154605486a1816481545021312086a59564856454612165406586a4a4656194915465a2605254615021a26521656194915465a221a661a5a2659564 4 6 (-77382656350752) box36647_14_gram880 box36647_14_gram881
private theorem box36647_14_gram879_checked : box36647_14_gram879.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram878_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram879_run box36647_14_gram879_left_eq box36647_14_gram879_right_eq box36647_14_gram880_checked box36647_14_gram881_checked

private def box36647_14_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram878_right.bind (run row36647Orientation.signs 3 0x21a6a2654265))).map Grid.toRows)
private def box36647_14_gram882_run0 : Option (Grid 11) := box36647_14_gram882_run0Rows.map Grid.ofRows
private theorem box36647_14_gram882_run0_eq : (box36647_14_gram878_right.bind (run row36647Orientation.signs 3 0x21a6a2654265)) = box36647_14_gram882_run0 := by decide +kernel

private theorem box36647_14_gram882_run : box36647_14_gram878_right.bind (run row36647Orientation.signs 3 0x21a6a2654265) = box36647_14_gram882_run0 :=
  box36647_14_gram882_run0_eq

private def box36647_14_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram882_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram882_left : Option (Grid 11) := box36647_14_gram882_leftRows.map Grid.ofRows
private theorem box36647_14_gram882_left_eq : splitChild? row36647Orientation.signs box36647_14_gram882_run0 0 0 4 5 (28069434922940) false = box36647_14_gram882_left := by decide +kernel

private def box36647_14_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram882_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram882_right : Option (Grid 11) := box36647_14_gram882_rightRows.map Grid.ofRows
private theorem box36647_14_gram882_right_eq : splitChild? row36647Orientation.signs box36647_14_gram882_run0 0 0 4 5 (28069434922940) true = box36647_14_gram882_right := by decide +kernel

private def box36647_14_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram882_left.bind (run row36647Orientation.signs 7 0x9154615221a66194956491544251))).map Grid.toRows)
private def box36647_14_gram883_run0 : Option (Grid 11) := box36647_14_gram883_run0Rows.map Grid.ofRows
private theorem box36647_14_gram883_run0_eq : (box36647_14_gram882_left.bind (run row36647Orientation.signs 7 0x9154615221a66194956491544251)) = box36647_14_gram883_run0 := by decide +kernel

private theorem box36647_14_gram883_run : box36647_14_gram882_left.bind (run row36647Orientation.signs 7 0x9154615221a66194956491544251) = box36647_14_gram883_run0 :=
  box36647_14_gram883_run0_eq

private def box36647_14_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram883_run0 0 0 4 6 (-77382656350752) false).map Grid.toRows)
private def box36647_14_gram883_left : Option (Grid 11) := box36647_14_gram883_leftRows.map Grid.ofRows
private theorem box36647_14_gram883_left_eq : splitChild? row36647Orientation.signs box36647_14_gram883_run0 0 0 4 6 (-77382656350752) false = box36647_14_gram883_left := by decide +kernel

private def box36647_14_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram883_run0 0 0 4 6 (-77382656350752) true).map Grid.toRows)
private def box36647_14_gram883_right : Option (Grid 11) := box36647_14_gram883_rightRows.map Grid.ofRows
private theorem box36647_14_gram883_right_eq : splitChild? row36647Orientation.signs box36647_14_gram883_run0 0 0 4 6 (-77382656350752) true = box36647_14_gram883_right := by decide +kernel

private def box36647_14_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram883_left.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021312021a686a581946194986485649164))).map Grid.toRows)
private def box36647_14_gram884_run0 : Option (Grid 11) := box36647_14_gram884_run0Rows.map Grid.ofRows
private theorem box36647_14_gram884_run0_eq : (box36647_14_gram883_left.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021312021a686a581946194986485649164)) = box36647_14_gram884_run0 := by decide +kernel

private def box36647_14_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram884_run0.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021))).map Grid.toRows)
private def box36647_14_gram884_run8 : Option (Grid 11) := box36647_14_gram884_run8Rows.map Grid.ofRows
private theorem box36647_14_gram884_run8_eq : (box36647_14_gram884_run0.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021)) = box36647_14_gram884_run8 := by decide +kernel

private def box36647_14_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram884_run8.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a14051))).map Grid.toRows)
private def box36647_14_gram884_run16 : Option (Grid 11) := box36647_14_gram884_run16Rows.map Grid.ofRows
private theorem box36647_14_gram884_run16_eq : (box36647_14_gram884_run8.bind (run row36647Orientation.signs 8 0x405150626041421040515062638160416384986486a14051)) = box36647_14_gram884_run16 := by decide +kernel

private def box36647_14_gram884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram884_run16.bind (run row36647Orientation.signs 4 0x4051506260414210))).map Grid.toRows)
private def box36647_14_gram884_run24 : Option (Grid 11) := box36647_14_gram884_run24Rows.map Grid.ofRows
private theorem box36647_14_gram884_run24_eq : (box36647_14_gram884_run16.bind (run row36647Orientation.signs 4 0x4051506260414210)) = box36647_14_gram884_run24 := by decide +kernel

private theorem box36647_14_gram884_run : box36647_14_gram883_left.bind (run row36647Orientation.signs 28 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021312021a686a581946194986485649164) = box36647_14_gram884_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021312021a686a581946194986485649164 box36647_14_gram884_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021 box36647_14_gram884_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x405150626041421040515062638160416384986486a14051 box36647_14_gram884_run16_eq (box36647_14_gram884_run24_eq)))

private def box36647_14_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram884_run24 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram884_left : Option (Grid 11) := box36647_14_gram884_leftRows.map Grid.ofRows
private theorem box36647_14_gram884_left_eq : splitChild? row36647Orientation.signs box36647_14_gram884_run24 0 0 5 6 (77382656350752) false = box36647_14_gram884_left := by decide +kernel

private def box36647_14_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram884_run24 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram884_right : Option (Grid 11) := box36647_14_gram884_rightRows.map Grid.ofRows
private theorem box36647_14_gram884_right_eq : splitChild? row36647Orientation.signs box36647_14_gram884_run24 0 0 5 6 (77382656350752) true = box36647_14_gram884_right := by decide +kernel

private def box36647_14_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram884_left.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_14_gram885_run0 : Option (Grid 11) := box36647_14_gram885_run0Rows.map Grid.ofRows
private theorem box36647_14_gram885_run0_eq : (box36647_14_gram884_left.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5a2654265216595648564916481646152)) = box36647_14_gram885_run0 := by decide +kernel

private def box36647_14_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run0.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5))).map Grid.toRows)
private def box36647_14_gram885_run8 : Option (Grid 11) := box36647_14_gram885_run8Rows.map Grid.ofRows
private theorem box36647_14_gram885_run8_eq : (box36647_14_gram885_run0.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5)) = box36647_14_gram885_run8 := by decide +kernel

private def box36647_14_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run8.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361))).map Grid.toRows)
private def box36647_14_gram885_run16 : Option (Grid 11) := box36647_14_gram885_run16Rows.map Grid.ofRows
private theorem box36647_14_gram885_run16_eq : (box36647_14_gram885_run8.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361)) = box36647_14_gram885_run16 := by decide +kernel

private def box36647_14_gram885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run16.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a0421050978296928698646054))).map Grid.toRows)
private def box36647_14_gram885_run24 : Option (Grid 11) := box36647_14_gram885_run24Rows.map Grid.ofRows
private theorem box36647_14_gram885_run24_eq : (box36647_14_gram885_run16.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a0421050978296928698646054)) = box36647_14_gram885_run24 := by decide +kernel

private def box36647_14_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run24.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052))).map Grid.toRows)
private def box36647_14_gram885_run32 : Option (Grid 11) := box36647_14_gram885_run32Rows.map Grid.ofRows
private theorem box36647_14_gram885_run32_eq : (box36647_14_gram885_run24.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052)) = box36647_14_gram885_run32 := by decide +kernel

private def box36647_14_gram885_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run32.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a0829074504210509792864065507482647254605470838073))).map Grid.toRows)
private def box36647_14_gram885_run40 : Option (Grid 11) := box36647_14_gram885_run40Rows.map Grid.ofRows
private theorem box36647_14_gram885_run40_eq : (box36647_14_gram885_run32.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a0829074504210509792864065507482647254605470838073)) = box36647_14_gram885_run40 := by decide +kernel

private def box36647_14_gram885_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run40.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a08290745042105097))).map Grid.toRows)
private def box36647_14_gram885_run48 : Option (Grid 11) := box36647_14_gram885_run48Rows.map Grid.ofRows
private theorem box36647_14_gram885_run48_eq : (box36647_14_gram885_run40.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a08290745042105097)) = box36647_14_gram885_run48 := by decide +kernel

private def box36647_14_gram885_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run48.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092))).map Grid.toRows)
private def box36647_14_gram885_run56 : Option (Grid 11) := box36647_14_gram885_run56Rows.map Grid.ofRows
private theorem box36647_14_gram885_run56_eq : (box36647_14_gram885_run48.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092)) = box36647_14_gram885_run56 := by decide +kernel

private def box36647_14_gram885_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run56.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654))).map Grid.toRows)
private def box36647_14_gram885_run64 : Option (Grid 11) := box36647_14_gram885_run64Rows.map Grid.ofRows
private theorem box36647_14_gram885_run64_eq : (box36647_14_gram885_run56.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654)) = box36647_14_gram885_run64 := by decide +kernel

private def box36647_14_gram885_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run64.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1))).map Grid.toRows)
private def box36647_14_gram885_run72 : Option (Grid 11) := box36647_14_gram885_run72Rows.map Grid.ofRows
private theorem box36647_14_gram885_run72_eq : (box36647_14_gram885_run64.bind (run row36647Orientation.signs 8 0x20a6a296a965a0736073769270926092907295629062a95263a1)) = box36647_14_gram885_run72 := by decide +kernel

private def box36647_14_gram885_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram885_run72.bind (run row36647Orientation.signs 5 0x20a6a296a965a0736073))).map Grid.toRows)
private def box36647_14_gram885_run80 : Option (Grid 11) := box36647_14_gram885_run80Rows.map Grid.ofRows
private theorem box36647_14_gram885_run80_eq : (box36647_14_gram885_run72.bind (run row36647Orientation.signs 5 0x20a6a296a965a0736073)) = box36647_14_gram885_run80 := by decide +kernel

private theorem box36647_14_gram885_run : box36647_14_gram884_left.bind (run row36647Orientation.signs 85 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5a2654265216595648564916481646152) = box36647_14_gram885_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5a2654265216595648564916481646152 box36647_14_gram885_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5 box36647_14_gram885_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361 box36647_14_gram885_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a0421050978296928698646054 box36647_14_gram885_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052 box36647_14_gram885_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a0829074504210509792864065507482647254605470838073 box36647_14_gram885_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a08290745042105097 box36647_14_gram885_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092 box36647_14_gram885_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654 box36647_14_gram885_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x20a6a296a965a0736073769270926092907295629062a95263a1 box36647_14_gram885_run72_eq (box36647_14_gram885_run80_eq))))))))))

def box36647_14_gram885 : Tree 11 := .close 85 0x20a6a296a965a0736073769270926092907295629062a95263a1a38131a095709270a750928682647654725460547083a0738073879274928092a0625062a38131a082907450421050979286406550748264725460547083807387927492809260929072a06250626052a38131a04210509782969286986460547083879280925062a05286a1a381a361a06150619041604140213120928682a5a2654265216595648564916481646152
private theorem box36647_14_gram885_checked : box36647_14_gram885.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram884_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram885_run (by decide +kernel)

private def box36647_14_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram884_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a598648564826491646452654286a1421082a5a2654065816460545062615260525061))).map Grid.toRows)
private def box36647_14_gram886_run0 : Option (Grid 11) := box36647_14_gram886_run0Rows.map Grid.ofRows
private theorem box36647_14_gram886_run0_eq : (box36647_14_gram884_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a598648564826491646452654286a1421082a5a2654065816460545062615260525061)) = box36647_14_gram886_run0 := by decide +kernel

private def box36647_14_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram886_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a598648564826491646452654286a1421082a5))).map Grid.toRows)
private def box36647_14_gram886_run8 : Option (Grid 11) := box36647_14_gram886_run8Rows.map Grid.ofRows
private theorem box36647_14_gram886_run8_eq : (box36647_14_gram886_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a598648564826491646452654286a1421082a5)) = box36647_14_gram886_run8 := by decide +kernel

private def box36647_14_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram886_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a59864))).map Grid.toRows)
private def box36647_14_gram886_run16 : Option (Grid 11) := box36647_14_gram886_run16Rows.map Grid.ofRows
private theorem box36647_14_gram886_run16_eq : (box36647_14_gram886_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a59864)) = box36647_14_gram886_run16 := by decide +kernel

private theorem box36647_14_gram886_run : box36647_14_gram884_right.bind (run row36647Orientation.signs 24 0x80738792809270929041928682a598648564826491646452654286a1421082a5a2654065816460545062615260525061) = box36647_14_gram886_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x80738792809270929041928682a598648564826491646452654286a1421082a5a2654065816460545062615260525061 box36647_14_gram886_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x80738792809270929041928682a598648564826491646452654286a1421082a5 box36647_14_gram886_run8_eq (box36647_14_gram886_run16_eq))

def box36647_14_gram886 : Tree 11 := .close 24 0x80738792809270929041928682a598648564826491646452654286a1421082a5a2654065816460545062615260525061
private theorem box36647_14_gram886_checked : box36647_14_gram886.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram884_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram886_run (by decide +kernel)

def box36647_14_gram884 : Tree 11 := .split 28 0x405150626041421040515062638160416384986486a1405185648164506286a16041816440515021312021a686a581946194986485649164 5 6 (77382656350752) box36647_14_gram885 box36647_14_gram886
private theorem box36647_14_gram884_checked : box36647_14_gram884.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram883_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram884_run box36647_14_gram884_left_eq box36647_14_gram884_right_eq box36647_14_gram885_checked box36647_14_gram886_checked

private def box36647_14_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram883_right.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051502121a686a542656194986495648564))).map Grid.toRows)
private def box36647_14_gram887_run0 : Option (Grid 11) := box36647_14_gram887_run0Rows.map Grid.ofRows
private theorem box36647_14_gram887_run0_eq : (box36647_14_gram883_right.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051502121a686a542656194986495648564)) = box36647_14_gram887_run0 := by decide +kernel

private def box36647_14_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run0.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051))).map Grid.toRows)
private def box36647_14_gram887_run8 : Option (Grid 11) := box36647_14_gram887_run8Rows.map Grid.ofRows
private theorem box36647_14_gram887_run8_eq : (box36647_14_gram887_run0.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051)) = box36647_14_gram887_run8 := by decide +kernel

private def box36647_14_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run8.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a16041))).map Grid.toRows)
private def box36647_14_gram887_run16 : Option (Grid 11) := box36647_14_gram887_run16Rows.map Grid.ofRows
private theorem box36647_14_gram887_run16_eq : (box36647_14_gram887_run8.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a16041)) = box36647_14_gram887_run16 := by decide +kernel

private def box36647_14_gram887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run16.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a16041))).map Grid.toRows)
private def box36647_14_gram887_run24 : Option (Grid 11) := box36647_14_gram887_run24Rows.map Grid.ofRows
private theorem box36647_14_gram887_run24_eq : (box36647_14_gram887_run16.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a16041)) = box36647_14_gram887_run24 := by decide +kernel

private def box36647_14_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run24.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a150616041829692864065))).map Grid.toRows)
private def box36647_14_gram887_run32 : Option (Grid 11) := box36647_14_gram887_run32Rows.map Grid.ofRows
private theorem box36647_14_gram887_run32_eq : (box36647_14_gram887_run24.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a150616041829692864065)) = box36647_14_gram887_run32 := by decide +kernel

private def box36647_14_gram887_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run32.bind (run row36647Orientation.signs 8 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073879274926092907240725062615265426042638174203120421082964296928621864065986460547083879274928062))).map Grid.toRows)
private def box36647_14_gram887_run40 : Option (Grid 11) := box36647_14_gram887_run40Rows.map Grid.ofRows
private theorem box36647_14_gram887_run40_eq : (box36647_14_gram887_run32.bind (run row36647Orientation.signs 8 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073879274926092907240725062615265426042638174203120421082964296928621864065986460547083879274928062)) = box36647_14_gram887_run40 := by decide +kernel

private def box36647_14_gram887_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run40.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286))).map Grid.toRows)
private def box36647_14_gram887_run48 : Option (Grid 11) := box36647_14_gram887_run48Rows.map Grid.ofRows
private theorem box36647_14_gram887_run48_eq : (box36647_14_gram887_run40.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286)) = box36647_14_gram887_run48 := by decide +kernel

private def box36647_14_gram887_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run48.bind (run row36647Orientation.signs 8 0x4073749243927092438293729062604232813270316031402140742043104210429692864065507482648164725470547083807387927492609290724072506261526542))).map Grid.toRows)
private def box36647_14_gram887_run56 : Option (Grid 11) := box36647_14_gram887_run56Rows.map Grid.ofRows
private theorem box36647_14_gram887_run56_eq : (box36647_14_gram887_run48.bind (run row36647Orientation.signs 8 0x4073749243927092438293729062604232813270316031402140742043104210429692864065507482648164725470547083807387927492609290724072506261526542)) = box36647_14_gram887_run56 := by decide +kernel

private def box36647_14_gram887_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run56.bind (run row36647Orientation.signs 8 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073))).map Grid.toRows)
private def box36647_14_gram887_run64 : Option (Grid 11) := box36647_14_gram887_run64Rows.map Grid.ofRows
private theorem box36647_14_gram887_run64_eq : (box36647_14_gram887_run56.bind (run row36647Orientation.signs 8 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073)) = box36647_14_gram887_run64 := by decide +kernel

private def box36647_14_gram887_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run64.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286))).map Grid.toRows)
private def box36647_14_gram887_run72 : Option (Grid 11) := box36647_14_gram887_run72Rows.map Grid.ofRows
private theorem box36647_14_gram887_run72_eq : (box36647_14_gram887_run64.bind (run row36647Orientation.signs 8 0x407374924392709243829372906260423281327031603140214074204310421042969286)) = box36647_14_gram887_run72 := by decide +kernel

private def box36647_14_gram887_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run72.bind (run row36647Orientation.signs 8 0x4073749243927092438293729062604232813270))).map Grid.toRows)
private def box36647_14_gram887_run80 : Option (Grid 11) := box36647_14_gram887_run80Rows.map Grid.ofRows
private theorem box36647_14_gram887_run80_eq : (box36647_14_gram887_run72.bind (run row36647Orientation.signs 8 0x4073749243927092438293729062604232813270)) = box36647_14_gram887_run80 := by decide +kernel

private def box36647_14_gram887_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram887_run80.bind (run row36647Orientation.signs 2 0x40737492))).map Grid.toRows)
private def box36647_14_gram887_run88 : Option (Grid 11) := box36647_14_gram887_run88Rows.map Grid.ofRows
private theorem box36647_14_gram887_run88_eq : (box36647_14_gram887_run80.bind (run row36647Orientation.signs 2 0x40737492)) = box36647_14_gram887_run88 := by decide +kernel

private theorem box36647_14_gram887_run : box36647_14_gram883_right.bind (run row36647Orientation.signs 90 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051502121a686a542656194986495648564) = box36647_14_gram887_run88 :=
  run_from_eq row36647Orientation.signs 8 82 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051502121a686a542656194986495648564 box36647_14_gram887_run0_eq (run_from_eq row36647Orientation.signs 8 74 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051 box36647_14_gram887_run8_eq (run_from_eq row36647Orientation.signs 8 66 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a16041 box36647_14_gram887_run16_eq (run_from_eq row36647Orientation.signs 8 58 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a16041 box36647_14_gram887_run24_eq (run_from_eq row36647Orientation.signs 8 50 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a150616041829692864065 box36647_14_gram887_run32_eq (run_from_eq row36647Orientation.signs 8 42 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073879274926092907240725062615265426042638174203120421082964296928621864065986460547083879274928062 box36647_14_gram887_run40_eq (run_from_eq row36647Orientation.signs 8 34 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286 box36647_14_gram887_run48_eq (run_from_eq row36647Orientation.signs 8 26 0x4073749243927092438293729062604232813270316031402140742043104210429692864065507482648164725470547083807387927492609290724072506261526542 box36647_14_gram887_run56_eq (run_from_eq row36647Orientation.signs 8 18 0x40737492439270924382937290626042328132703160314021407420431042104296928640655074826481647254705470838073 box36647_14_gram887_run64_eq (run_from_eq row36647Orientation.signs 8 10 0x407374924392709243829372906260423281327031603140214074204310421042969286 box36647_14_gram887_run72_eq (run_from_eq row36647Orientation.signs 8 2 0x4073749243927092438293729062604232813270 box36647_14_gram887_run80_eq (box36647_14_gram887_run88_eq)))))))))))

def box36647_14_gram887 : Tree 11 := .close 90 0x407374924392709243829372906260423281327031603140214074204310421042969286406550748264816472547054708380738792749260929072407250626152654260426381742031204210829642969286218640659864605470838792749280625062605286a15061604182969286406563849864826481646054506286a1604182a54065856481646054506286a1604186a58194619485649164915460544051502121a686a542656194986495648564
private theorem box36647_14_gram887_checked : box36647_14_gram887.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram883_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram887_run (by decide +kernel)

def box36647_14_gram883 : Tree 11 := .split 7 0x9154615221a66194956491544251 4 6 (-77382656350752) box36647_14_gram884 box36647_14_gram887
private theorem box36647_14_gram883_checked : box36647_14_gram883.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram882_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram883_run box36647_14_gram883_left_eq box36647_14_gram883_right_eq box36647_14_gram884_checked box36647_14_gram887_checked

private def box36647_14_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram882_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram888_run0 : Option (Grid 11) := box36647_14_gram888_run0Rows.map Grid.ofRows
private theorem box36647_14_gram888_run0_eq : (box36647_14_gram882_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram888_run0 := by decide +kernel

private theorem box36647_14_gram888_run : box36647_14_gram882_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram888_run0 :=
  box36647_14_gram888_run0_eq

def box36647_14_gram888 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram888_checked : box36647_14_gram888.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram882_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram888_run (by decide +kernel)

def box36647_14_gram882 : Tree 11 := .split 3 0x21a6a2654265 4 5 (28069434922940) box36647_14_gram883 box36647_14_gram888
private theorem box36647_14_gram882_checked : box36647_14_gram882.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram878_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram882_run box36647_14_gram882_left_eq box36647_14_gram882_right_eq box36647_14_gram883_checked box36647_14_gram888_checked

def box36647_14_gram878 : Tree 11 := .split 2 0x42a66194 5 6 (52726045636846) box36647_14_gram879 box36647_14_gram882
private theorem box36647_14_gram878_checked : box36647_14_gram878.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram877_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram878_run box36647_14_gram878_left_eq box36647_14_gram878_right_eq box36647_14_gram879_checked box36647_14_gram882_checked

private def box36647_14_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram877_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_14_gram889_run0 : Option (Grid 11) := box36647_14_gram889_run0Rows.map Grid.ofRows
private theorem box36647_14_gram889_run0_eq : (box36647_14_gram877_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_14_gram889_run0 := by decide +kernel

private theorem box36647_14_gram889_run : box36647_14_gram877_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_14_gram889_run0 :=
  box36647_14_gram889_run0_eq

private def box36647_14_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram889_run0 0 0 5 6 (50202906224105) false).map Grid.toRows)
private def box36647_14_gram889_left : Option (Grid 11) := box36647_14_gram889_leftRows.map Grid.ofRows
private theorem box36647_14_gram889_left_eq : splitChild? row36647Orientation.signs box36647_14_gram889_run0 0 0 5 6 (50202906224105) false = box36647_14_gram889_left := by decide +kernel

private def box36647_14_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram889_run0 0 0 5 6 (50202906224105) true).map Grid.toRows)
private def box36647_14_gram889_right : Option (Grid 11) := box36647_14_gram889_rightRows.map Grid.ofRows
private theorem box36647_14_gram889_right_eq : splitChild? row36647Orientation.signs box36647_14_gram889_run0 0 0 5 6 (50202906224105) true = box36647_14_gram889_right := by decide +kernel

private def box36647_14_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram889_left.bind (run row36647Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box36647_14_gram890_run0 : Option (Grid 11) := box36647_14_gram890_run0Rows.map Grid.ofRows
private theorem box36647_14_gram890_run0_eq : (box36647_14_gram889_left.bind (run row36647Orientation.signs 4 0xa652a26565a2a265)) = box36647_14_gram890_run0 := by decide +kernel

private theorem box36647_14_gram890_run : box36647_14_gram889_left.bind (run row36647Orientation.signs 4 0xa652a26565a2a265) = box36647_14_gram890_run0 :=
  box36647_14_gram890_run0_eq

def box36647_14_gram890 : Tree 11 := .close 4 0xa652a26565a2a265
private theorem box36647_14_gram890_checked : box36647_14_gram890.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram889_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram890_run (by decide +kernel)

private def box36647_14_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram889_right.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452429692a6a964a4526152a265654221a64296618492a68194a964))).map Grid.toRows)
private def box36647_14_gram891_run0 : Option (Grid 11) := box36647_14_gram891_run0Rows.map Grid.ofRows
private theorem box36647_14_gram891_run0_eq : (box36647_14_gram889_right.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452429692a6a964a4526152a265654221a64296618492a68194a964)) = box36647_14_gram891_run0 := by decide +kernel

private def box36647_14_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram891_run0.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452429692a6a964a4526152))).map Grid.toRows)
private def box36647_14_gram891_run8 : Option (Grid 11) := box36647_14_gram891_run8Rows.map Grid.ofRows
private theorem box36647_14_gram891_run8_eq : (box36647_14_gram891_run0.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452429692a6a964a4526152)) = box36647_14_gram891_run8 := by decide +kernel

private def box36647_14_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram891_run8.bind (run row36647Orientation.signs 2 0x429692a6))).map Grid.toRows)
private def box36647_14_gram891_run16 : Option (Grid 11) := box36647_14_gram891_run16Rows.map Grid.ofRows
private theorem box36647_14_gram891_run16_eq : (box36647_14_gram891_run8.bind (run row36647Orientation.signs 2 0x429692a6)) = box36647_14_gram891_run16 := by decide +kernel

private theorem box36647_14_gram891_run : box36647_14_gram889_right.bind (run row36647Orientation.signs 18 0x429692a621a6a964a452429692a6a964a4526152a265654221a64296618492a68194a964) = box36647_14_gram891_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x429692a621a6a964a452429692a6a964a4526152a265654221a64296618492a68194a964 box36647_14_gram891_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x429692a621a6a964a452429692a6a964a4526152 box36647_14_gram891_run8_eq (box36647_14_gram891_run16_eq))

private def box36647_14_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram891_run16 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram891_left : Option (Grid 11) := box36647_14_gram891_leftRows.map Grid.ofRows
private theorem box36647_14_gram891_left_eq : splitChild? row36647Orientation.signs box36647_14_gram891_run16 0 0 4 5 (28069434922940) false = box36647_14_gram891_left := by decide +kernel

private def box36647_14_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram891_run16 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram891_right : Option (Grid 11) := box36647_14_gram891_rightRows.map Grid.ofRows
private theorem box36647_14_gram891_right_eq : splitChild? row36647Orientation.signs box36647_14_gram891_run16 0 0 4 5 (28069434922940) true = box36647_14_gram891_right := by decide +kernel

private def box36647_14_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram891_left.bind (run row36647Orientation.signs 8 0x421040656054504250214296219492a691a64296a96292a6a265a964a45265424251))).map Grid.toRows)
private def box36647_14_gram892_run0 : Option (Grid 11) := box36647_14_gram892_run0Rows.map Grid.ofRows
private theorem box36647_14_gram892_run0_eq : (box36647_14_gram891_left.bind (run row36647Orientation.signs 8 0x421040656054504250214296219492a691a64296a96292a6a265a964a45265424251)) = box36647_14_gram892_run0 := by decide +kernel

private def box36647_14_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram892_run0.bind (run row36647Orientation.signs 8 0x421040656054504250214296219492a691a6))).map Grid.toRows)
private def box36647_14_gram892_run8 : Option (Grid 11) := box36647_14_gram892_run8Rows.map Grid.ofRows
private theorem box36647_14_gram892_run8_eq : (box36647_14_gram892_run0.bind (run row36647Orientation.signs 8 0x421040656054504250214296219492a691a6)) = box36647_14_gram892_run8 := by decide +kernel

private def box36647_14_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram892_run8.bind (run row36647Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36647_14_gram892_run16 : Option (Grid 11) := box36647_14_gram892_run16Rows.map Grid.ofRows
private theorem box36647_14_gram892_run16_eq : (box36647_14_gram892_run8.bind (run row36647Orientation.signs 1 0x4210)) = box36647_14_gram892_run16 := by decide +kernel

private theorem box36647_14_gram892_run : box36647_14_gram891_left.bind (run row36647Orientation.signs 17 0x421040656054504250214296219492a691a64296a96292a6a265a964a45265424251) = box36647_14_gram892_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x421040656054504250214296219492a691a64296a96292a6a265a964a45265424251 box36647_14_gram892_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x421040656054504250214296219492a691a6 box36647_14_gram892_run8_eq (box36647_14_gram892_run16_eq))

def box36647_14_gram892 : Tree 11 := .close 17 0x421040656054504250214296219492a691a64296a96292a6a265a964a45265424251
private theorem box36647_14_gram892_checked : box36647_14_gram892.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram891_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram892_run (by decide +kernel)

private def box36647_14_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram891_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram893_run0 : Option (Grid 11) := box36647_14_gram893_run0Rows.map Grid.ofRows
private theorem box36647_14_gram893_run0_eq : (box36647_14_gram891_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram893_run0 := by decide +kernel

private theorem box36647_14_gram893_run : box36647_14_gram891_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram893_run0 :=
  box36647_14_gram893_run0_eq

def box36647_14_gram893 : Tree 11 := .close 1 0x4251
private theorem box36647_14_gram893_checked : box36647_14_gram893.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram891_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram893_run (by decide +kernel)

def box36647_14_gram891 : Tree 11 := .split 18 0x429692a621a6a964a452429692a6a964a4526152a265654221a64296618492a68194a964 4 5 (28069434922940) box36647_14_gram892 box36647_14_gram893
private theorem box36647_14_gram891_checked : box36647_14_gram891.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram889_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram891_run box36647_14_gram891_left_eq box36647_14_gram891_right_eq box36647_14_gram892_checked box36647_14_gram893_checked

def box36647_14_gram889 : Tree 11 := .split 1 0x9864 5 6 (50202906224105) box36647_14_gram890 box36647_14_gram891
private theorem box36647_14_gram889_checked : box36647_14_gram889.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram877_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram889_run box36647_14_gram889_left_eq box36647_14_gram889_right_eq box36647_14_gram890_checked box36647_14_gram891_checked

def box36647_14_gram877 : Tree 11 := .split 2 0x91544251 4 6 (-52726045636846) box36647_14_gram878 box36647_14_gram889
private theorem box36647_14_gram877_checked : box36647_14_gram877.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram876_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram877_run box36647_14_gram877_left_eq box36647_14_gram877_right_eq box36647_14_gram878_checked box36647_14_gram889_checked

private def box36647_14_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram876_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram894_run0 : Option (Grid 11) := box36647_14_gram894_run0Rows.map Grid.ofRows
private theorem box36647_14_gram894_run0_eq : (box36647_14_gram876_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram894_run0 := by decide +kernel

private theorem box36647_14_gram894_run : box36647_14_gram876_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram894_run0 :=
  box36647_14_gram894_run0_eq

private def box36647_14_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram894_run0 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram894_left : Option (Grid 11) := box36647_14_gram894_leftRows.map Grid.ofRows
private theorem box36647_14_gram894_left_eq : splitChild? row36647Orientation.signs box36647_14_gram894_run0 0 0 4 6 (-52726045636846) false = box36647_14_gram894_left := by decide +kernel

private def box36647_14_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram894_run0 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram894_right : Option (Grid 11) := box36647_14_gram894_rightRows.map Grid.ofRows
private theorem box36647_14_gram894_right_eq : splitChild? row36647Orientation.signs box36647_14_gram894_run0 0 0 4 6 (-52726045636846) true = box36647_14_gram894_right := by decide +kernel

private theorem box36647_14_gram895_run : box36647_14_gram894_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram894_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram894_left

private def box36647_14_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram894_left 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram895_left : Option (Grid 11) := box36647_14_gram895_leftRows.map Grid.ofRows
private theorem box36647_14_gram895_left_eq : splitChild? row36647Orientation.signs box36647_14_gram894_left 0 0 5 6 (52726045636846) false = box36647_14_gram895_left := by decide +kernel

private def box36647_14_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram894_left 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram895_right : Option (Grid 11) := box36647_14_gram895_rightRows.map Grid.ofRows
private theorem box36647_14_gram895_right_eq : splitChild? row36647Orientation.signs box36647_14_gram894_left 0 0 5 6 (52726045636846) true = box36647_14_gram895_right := by decide +kernel

private def box36647_14_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram895_left.bind (run row36647Orientation.signs 8 0x425121a64265216561949154615465a242a661a5a465a2659564))).map Grid.toRows)
private def box36647_14_gram896_run0 : Option (Grid 11) := box36647_14_gram896_run0Rows.map Grid.ofRows
private theorem box36647_14_gram896_run0_eq : (box36647_14_gram895_left.bind (run row36647Orientation.signs 8 0x425121a64265216561949154615465a242a661a5a465a2659564)) = box36647_14_gram896_run0 := by decide +kernel

private def box36647_14_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram896_run0.bind (run row36647Orientation.signs 5 0x425121a6426521656194))).map Grid.toRows)
private def box36647_14_gram896_run8 : Option (Grid 11) := box36647_14_gram896_run8Rows.map Grid.ofRows
private theorem box36647_14_gram896_run8_eq : (box36647_14_gram896_run0.bind (run row36647Orientation.signs 5 0x425121a6426521656194)) = box36647_14_gram896_run8 := by decide +kernel

private theorem box36647_14_gram896_run : box36647_14_gram895_left.bind (run row36647Orientation.signs 13 0x425121a64265216561949154615465a242a661a5a465a2659564) = box36647_14_gram896_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425121a64265216561949154615465a242a661a5a465a2659564 box36647_14_gram896_run0_eq (box36647_14_gram896_run8_eq)

def box36647_14_gram896 : Tree 11 := .close 13 0x425121a64265216561949154615465a242a661a5a465a2659564
private theorem box36647_14_gram896_checked : box36647_14_gram896.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram895_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram896_run (by decide +kernel)

private def box36647_14_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram895_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_14_gram897_run0 : Option (Grid 11) := box36647_14_gram897_run0Rows.map Grid.ofRows
private theorem box36647_14_gram897_run0_eq : (box36647_14_gram895_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_14_gram897_run0 := by decide +kernel

private theorem box36647_14_gram897_run : box36647_14_gram895_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_14_gram897_run0 :=
  box36647_14_gram897_run0_eq

private def box36647_14_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram897_run0 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram897_left : Option (Grid 11) := box36647_14_gram897_leftRows.map Grid.ofRows
private theorem box36647_14_gram897_left_eq : splitChild? row36647Orientation.signs box36647_14_gram897_run0 0 0 4 5 (77382656350752) false = box36647_14_gram897_left := by decide +kernel

private def box36647_14_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram897_run0 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram897_right : Option (Grid 11) := box36647_14_gram897_rightRows.map Grid.ofRows
private theorem box36647_14_gram897_right_eq : splitChild? row36647Orientation.signs box36647_14_gram897_run0 0 0 4 5 (77382656350752) true = box36647_14_gram897_right := by decide +kernel

private def box36647_14_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram897_left.bind (run row36647Orientation.signs 6 0x54626452425121a661949154))).map Grid.toRows)
private def box36647_14_gram898_run0 : Option (Grid 11) := box36647_14_gram898_run0Rows.map Grid.ofRows
private theorem box36647_14_gram898_run0_eq : (box36647_14_gram897_left.bind (run row36647Orientation.signs 6 0x54626452425121a661949154)) = box36647_14_gram898_run0 := by decide +kernel

private theorem box36647_14_gram898_run : box36647_14_gram897_left.bind (run row36647Orientation.signs 6 0x54626452425121a661949154) = box36647_14_gram898_run0 :=
  box36647_14_gram898_run0_eq

def box36647_14_gram898 : Tree 11 := .close 6 0x54626452425121a661949154
private theorem box36647_14_gram898_checked : box36647_14_gram898.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram897_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram898_run (by decide +kernel)

private def box36647_14_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram897_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491549564))).map Grid.toRows)
private def box36647_14_gram899_run0 : Option (Grid 11) := box36647_14_gram899_run0Rows.map Grid.ofRows
private theorem box36647_14_gram899_run0_eq : (box36647_14_gram897_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491549564)) = box36647_14_gram899_run0 := by decide +kernel

private theorem box36647_14_gram899_run : box36647_14_gram897_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491549564) = box36647_14_gram899_run0 :=
  box36647_14_gram899_run0_eq

def box36647_14_gram899 : Tree 11 := .close 7 0x64526542425121a6619491549564
private theorem box36647_14_gram899_checked : box36647_14_gram899.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram897_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram899_run (by decide +kernel)

def box36647_14_gram897 : Tree 11 := .split 2 0x42a69564 4 5 (77382656350752) box36647_14_gram898 box36647_14_gram899
private theorem box36647_14_gram897_checked : box36647_14_gram897.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram895_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram897_run box36647_14_gram897_left_eq box36647_14_gram897_right_eq box36647_14_gram898_checked box36647_14_gram899_checked

def box36647_14_gram895 : Tree 11 := .split 0 0x0 5 6 (52726045636846) box36647_14_gram896 box36647_14_gram897
private theorem box36647_14_gram895_checked : box36647_14_gram895.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram894_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram895_run box36647_14_gram895_left_eq box36647_14_gram895_right_eq box36647_14_gram896_checked box36647_14_gram897_checked

private def box36647_14_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram894_right.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465a265a964a4626542429692a66184a964))).map Grid.toRows)
private def box36647_14_gram900_run0 : Option (Grid 11) := box36647_14_gram900_run0Rows.map Grid.ofRows
private theorem box36647_14_gram900_run0_eq : (box36647_14_gram894_right.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465a265a964a4626542429692a66184a964)) = box36647_14_gram900_run0 := by decide +kernel

private def box36647_14_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram900_run0.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465))).map Grid.toRows)
private def box36647_14_gram900_run8 : Option (Grid 11) := box36647_14_gram900_run8Rows.map Grid.ofRows
private theorem box36647_14_gram900_run8_eq : (box36647_14_gram900_run0.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465)) = box36647_14_gram900_run8 := by decide +kernel

private def box36647_14_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram900_run8.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962))).map Grid.toRows)
private def box36647_14_gram900_run16 : Option (Grid 11) := box36647_14_gram900_run16Rows.map Grid.ofRows
private theorem box36647_14_gram900_run16_eq : (box36647_14_gram900_run8.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962)) = box36647_14_gram900_run16 := by decide +kernel

private def box36647_14_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram900_run16.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a64296))).map Grid.toRows)
private def box36647_14_gram900_run24 : Option (Grid 11) := box36647_14_gram900_run24Rows.map Grid.ofRows
private theorem box36647_14_gram900_run24_eq : (box36647_14_gram900_run16.bind (run row36647Orientation.signs 8 0x61747164765471546154769274926542425121a792a64296)) = box36647_14_gram900_run24 := by decide +kernel

private def box36647_14_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram900_run24.bind (run row36647Orientation.signs 4 0x6174716476547154))).map Grid.toRows)
private def box36647_14_gram900_run32 : Option (Grid 11) := box36647_14_gram900_run32Rows.map Grid.ofRows
private theorem box36647_14_gram900_run32_eq : (box36647_14_gram900_run24.bind (run row36647Orientation.signs 4 0x6174716476547154)) = box36647_14_gram900_run32 := by decide +kernel

private theorem box36647_14_gram900_run : box36647_14_gram894_right.bind (run row36647Orientation.signs 36 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465a265a964a4626542429692a66184a964) = box36647_14_gram900_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465a265a964a4626542429692a66184a964 box36647_14_gram900_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465 box36647_14_gram900_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962 box36647_14_gram900_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x61747164765471546154769274926542425121a792a64296 box36647_14_gram900_run24_eq (box36647_14_gram900_run32_eq))))

def box36647_14_gram900 : Tree 11 := .close 36 0x61747164765471546154769274926542425121a792a6429671a561a5a964a764765471547492a962a462654292a64296a964a96292a6a465a265a964a4626542429692a66184a964
private theorem box36647_14_gram900_checked : box36647_14_gram900.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram894_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram900_run (by decide +kernel)

def box36647_14_gram894 : Tree 11 := .split 1 0x4251 4 6 (-52726045636846) box36647_14_gram895 box36647_14_gram900
private theorem box36647_14_gram894_checked : box36647_14_gram894.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram876_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram894_run box36647_14_gram894_left_eq box36647_14_gram894_right_eq box36647_14_gram895_checked box36647_14_gram900_checked

def box36647_14_gram876 : Tree 11 := .split 2 0x61a5a265 4 5 (52726045636846) box36647_14_gram877 box36647_14_gram894
private theorem box36647_14_gram876_checked : box36647_14_gram876.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram875_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram876_run box36647_14_gram876_left_eq box36647_14_gram876_right_eq box36647_14_gram877_checked box36647_14_gram894_checked

private def box36647_14_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram875_right.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_14_gram901_run0 : Option (Grid 11) := box36647_14_gram901_run0Rows.map Grid.ofRows
private theorem box36647_14_gram901_run0_eq : (box36647_14_gram875_right.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_14_gram901_run0 := by decide +kernel

private theorem box36647_14_gram901_run : box36647_14_gram875_right.bind (run row36647Orientation.signs 2 0x42969276) = box36647_14_gram901_run0 :=
  box36647_14_gram901_run0_eq

private def box36647_14_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram901_run0 0 0 4 5 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram901_left : Option (Grid 11) := box36647_14_gram901_leftRows.map Grid.ofRows
private theorem box36647_14_gram901_left_eq : splitChild? row36647Orientation.signs box36647_14_gram901_run0 0 0 4 5 (52726045636846) false = box36647_14_gram901_left := by decide +kernel

private def box36647_14_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram901_run0 0 0 4 5 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram901_right : Option (Grid 11) := box36647_14_gram901_rightRows.map Grid.ofRows
private theorem box36647_14_gram901_right_eq : splitChild? row36647Orientation.signs box36647_14_gram901_run0 0 0 4 5 (52726045636846) true = box36647_14_gram901_right := by decide +kernel

private def box36647_14_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram901_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram902_run0 : Option (Grid 11) := box36647_14_gram902_run0Rows.map Grid.ofRows
private theorem box36647_14_gram902_run0_eq : (box36647_14_gram901_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram902_run0 := by decide +kernel

private theorem box36647_14_gram902_run : box36647_14_gram901_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram902_run0 :=
  box36647_14_gram902_run0_eq

private def box36647_14_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram902_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram902_left : Option (Grid 11) := box36647_14_gram902_leftRows.map Grid.ofRows
private theorem box36647_14_gram902_left_eq : splitChild? row36647Orientation.signs box36647_14_gram902_run0 0 0 5 6 (151352488492470) false = box36647_14_gram902_left := by decide +kernel

private def box36647_14_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram902_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram902_right : Option (Grid 11) := box36647_14_gram902_rightRows.map Grid.ofRows
private theorem box36647_14_gram902_right_eq : splitChild? row36647Orientation.signs box36647_14_gram902_run0 0 0 5 6 (151352488492470) true = box36647_14_gram902_right := by decide +kernel

private def box36647_14_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram902_left.bind (run row36647Orientation.signs 5 0x215442a6a465a2656452))).map Grid.toRows)
private def box36647_14_gram903_run0 : Option (Grid 11) := box36647_14_gram903_run0Rows.map Grid.ofRows
private theorem box36647_14_gram903_run0_eq : (box36647_14_gram902_left.bind (run row36647Orientation.signs 5 0x215442a6a465a2656452)) = box36647_14_gram903_run0 := by decide +kernel

private theorem box36647_14_gram903_run : box36647_14_gram902_left.bind (run row36647Orientation.signs 5 0x215442a6a465a2656452) = box36647_14_gram903_run0 :=
  box36647_14_gram903_run0_eq

private def box36647_14_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram903_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram903_left : Option (Grid 11) := box36647_14_gram903_leftRows.map Grid.ofRows
private theorem box36647_14_gram903_left_eq : splitChild? row36647Orientation.signs box36647_14_gram903_run0 0 0 4 5 (28069434922940) false = box36647_14_gram903_left := by decide +kernel

private def box36647_14_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram903_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram903_right : Option (Grid 11) := box36647_14_gram903_rightRows.map Grid.ofRows
private theorem box36647_14_gram903_right_eq : splitChild? row36647Orientation.signs box36647_14_gram903_run0 0 0 4 5 (28069434922940) true = box36647_14_gram903_right := by decide +kernel

private def box36647_14_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram903_left.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6a2654265619491546452615265424251))).map Grid.toRows)
private def box36647_14_gram904_run0 : Option (Grid 11) := box36647_14_gram904_run0Rows.map Grid.ofRows
private theorem box36647_14_gram904_run0_eq : (box36647_14_gram903_left.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6a2654265619491546452615265424251)) = box36647_14_gram904_run0 := by decide +kernel

private def box36647_14_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram904_run0.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6))).map Grid.toRows)
private def box36647_14_gram904_run8 : Option (Grid 11) := box36647_14_gram904_run8Rows.map Grid.ofRows
private theorem box36647_14_gram904_run8_eq : (box36647_14_gram904_run0.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6)) = box36647_14_gram904_run8 := by decide +kernel

private def box36647_14_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram904_run8.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052))).map Grid.toRows)
private def box36647_14_gram904_run16 : Option (Grid 11) := box36647_14_gram904_run16Rows.map Grid.ofRows
private theorem box36647_14_gram904_run16_eq : (box36647_14_gram904_run8.bind (run row36647Orientation.signs 8 0x6051654160415460615065106410406550646054506260525061604140656052)) = box36647_14_gram904_run16 := by decide +kernel

private def box36647_14_gram904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram904_run16.bind (run row36647Orientation.signs 8 0x60516541604154606150651064104065))).map Grid.toRows)
private def box36647_14_gram904_run24 : Option (Grid 11) := box36647_14_gram904_run24Rows.map Grid.ofRows
private theorem box36647_14_gram904_run24_eq : (box36647_14_gram904_run16.bind (run row36647Orientation.signs 8 0x60516541604154606150651064104065)) = box36647_14_gram904_run24 := by decide +kernel

private theorem box36647_14_gram904_run : box36647_14_gram903_left.bind (run row36647Orientation.signs 32 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6a2654265619491546452615265424251) = box36647_14_gram904_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6a2654265619491546452615265424251 box36647_14_gram904_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6 box36647_14_gram904_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x6051654160415460615065106410406550646054506260525061604140656052 box36647_14_gram904_run16_eq (box36647_14_gram904_run24_eq)))

def box36647_14_gram904 : Tree 11 := .close 32 0x6051654160415460615065106410406550646054506260525061604140656052506150212165619491646152654221a6a2654265619491546452615265424251
private theorem box36647_14_gram904_checked : box36647_14_gram904.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram903_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram904_run (by decide +kernel)

private def box36647_14_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram903_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram905_run0 : Option (Grid 11) := box36647_14_gram905_run0Rows.map Grid.ofRows
private theorem box36647_14_gram905_run0_eq : (box36647_14_gram903_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram905_run0 := by decide +kernel

private theorem box36647_14_gram905_run : box36647_14_gram903_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram905_run0 :=
  box36647_14_gram905_run0_eq

def box36647_14_gram905 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram905_checked : box36647_14_gram905.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram903_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram905_run (by decide +kernel)

def box36647_14_gram903 : Tree 11 := .split 5 0x215442a6a465a2656452 4 5 (28069434922940) box36647_14_gram904 box36647_14_gram905
private theorem box36647_14_gram903_checked : box36647_14_gram903.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram902_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram903_run box36647_14_gram903_left_eq box36647_14_gram903_right_eq box36647_14_gram904_checked box36647_14_gram905_checked

private def box36647_14_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram902_right.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_14_gram906_run0 : Option (Grid 11) := box36647_14_gram906_run0Rows.map Grid.ofRows
private theorem box36647_14_gram906_run0_eq : (box36647_14_gram902_right.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_14_gram906_run0 := by decide +kernel

private theorem box36647_14_gram906_run : box36647_14_gram902_right.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_14_gram906_run0 :=
  box36647_14_gram906_run0_eq

private def box36647_14_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram906_run0 0 0 4 6 (-64188927351458) false).map Grid.toRows)
private def box36647_14_gram906_left : Option (Grid 11) := box36647_14_gram906_leftRows.map Grid.ofRows
private theorem box36647_14_gram906_left_eq : splitChild? row36647Orientation.signs box36647_14_gram906_run0 0 0 4 6 (-64188927351458) false = box36647_14_gram906_left := by decide +kernel

private def box36647_14_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram906_run0 0 0 4 6 (-64188927351458) true).map Grid.toRows)
private def box36647_14_gram906_right : Option (Grid 11) := box36647_14_gram906_rightRows.map Grid.ofRows
private theorem box36647_14_gram906_right_eq : splitChild? row36647Orientation.signs box36647_14_gram906_run0 0 0 4 6 (-64188927351458) true = box36647_14_gram906_right := by decide +kernel

private def box36647_14_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram906_left.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_14_gram907_run0 : Option (Grid 11) := box36647_14_gram907_run0Rows.map Grid.ofRows
private theorem box36647_14_gram907_run0_eq : (box36647_14_gram906_left.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_14_gram907_run0 := by decide +kernel

private theorem box36647_14_gram907_run : box36647_14_gram906_left.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_14_gram907_run0 :=
  box36647_14_gram907_run0_eq

private def box36647_14_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram907_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram907_left : Option (Grid 11) := box36647_14_gram907_leftRows.map Grid.ofRows
private theorem box36647_14_gram907_left_eq : splitChild? row36647Orientation.signs box36647_14_gram907_run0 0 0 4 5 (28069434922940) false = box36647_14_gram907_left := by decide +kernel

private def box36647_14_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram907_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram907_right : Option (Grid 11) := box36647_14_gram907_rightRows.map Grid.ofRows
private theorem box36647_14_gram907_right_eq : splitChild? row36647Orientation.signs box36647_14_gram907_run0 0 0 4 5 (28069434922940) true = box36647_14_gram907_right := by decide +kernel

private def box36647_14_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram907_left.bind (run row36647Orientation.signs 6 0x425142655462654242654251))).map Grid.toRows)
private def box36647_14_gram908_run0 : Option (Grid 11) := box36647_14_gram908_run0Rows.map Grid.ofRows
private theorem box36647_14_gram908_run0_eq : (box36647_14_gram907_left.bind (run row36647Orientation.signs 6 0x425142655462654242654251)) = box36647_14_gram908_run0 := by decide +kernel

private theorem box36647_14_gram908_run : box36647_14_gram907_left.bind (run row36647Orientation.signs 6 0x425142655462654242654251) = box36647_14_gram908_run0 :=
  box36647_14_gram908_run0_eq

def box36647_14_gram908 : Tree 11 := .close 6 0x425142655462654242654251
private theorem box36647_14_gram908_checked : box36647_14_gram908.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram907_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram908_run (by decide +kernel)

private def box36647_14_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram907_right.bind (run row36647Orientation.signs 4 0x6542426565424251))).map Grid.toRows)
private def box36647_14_gram909_run0 : Option (Grid 11) := box36647_14_gram909_run0Rows.map Grid.ofRows
private theorem box36647_14_gram909_run0_eq : (box36647_14_gram907_right.bind (run row36647Orientation.signs 4 0x6542426565424251)) = box36647_14_gram909_run0 := by decide +kernel

private theorem box36647_14_gram909_run : box36647_14_gram907_right.bind (run row36647Orientation.signs 4 0x6542426565424251) = box36647_14_gram909_run0 :=
  box36647_14_gram909_run0_eq

def box36647_14_gram909 : Tree 11 := .close 4 0x6542426565424251
private theorem box36647_14_gram909_checked : box36647_14_gram909.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram907_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram909_run (by decide +kernel)

def box36647_14_gram907 : Tree 11 := .split 2 0x42a6a465 4 5 (28069434922940) box36647_14_gram908 box36647_14_gram909
private theorem box36647_14_gram907_checked : box36647_14_gram907.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram906_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram907_run box36647_14_gram907_left_eq box36647_14_gram907_right_eq box36647_14_gram908_checked box36647_14_gram909_checked

private def box36647_14_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram906_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265546265424296))).map Grid.toRows)
private def box36647_14_gram910_run0 : Option (Grid 11) := box36647_14_gram910_run0Rows.map Grid.ofRows
private theorem box36647_14_gram910_run0_eq : (box36647_14_gram906_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265546265424296)) = box36647_14_gram910_run0 := by decide +kernel

private theorem box36647_14_gram910_run : box36647_14_gram906_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265546265424296) = box36647_14_gram910_run0 :=
  box36647_14_gram910_run0_eq

def box36647_14_gram910 : Tree 11 := .close 7 0x425121a5a2654265546265424296
private theorem box36647_14_gram910_checked : box36647_14_gram910.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram906_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram910_run (by decide +kernel)

def box36647_14_gram906 : Tree 11 := .split 2 0x21a5a265 4 6 (-64188927351458) box36647_14_gram907 box36647_14_gram910
private theorem box36647_14_gram906_checked : box36647_14_gram906.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram902_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram906_run box36647_14_gram906_left_eq box36647_14_gram906_right_eq box36647_14_gram907_checked box36647_14_gram910_checked

def box36647_14_gram902 : Tree 11 := .split 1 0x4251 5 6 (151352488492470) box36647_14_gram903 box36647_14_gram906
private theorem box36647_14_gram902_checked : box36647_14_gram902.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram901_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram902_run box36647_14_gram902_left_eq box36647_14_gram902_right_eq box36647_14_gram903_checked box36647_14_gram906_checked

private def box36647_14_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram901_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram911_run0 : Option (Grid 11) := box36647_14_gram911_run0Rows.map Grid.ofRows
private theorem box36647_14_gram911_run0_eq : (box36647_14_gram901_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram911_run0 := by decide +kernel

private theorem box36647_14_gram911_run : box36647_14_gram901_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram911_run0 :=
  box36647_14_gram911_run0_eq

private def box36647_14_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram911_run0 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram911_left : Option (Grid 11) := box36647_14_gram911_leftRows.map Grid.ofRows
private theorem box36647_14_gram911_left_eq : splitChild? row36647Orientation.signs box36647_14_gram911_run0 0 0 4 6 (-52726045636846) false = box36647_14_gram911_left := by decide +kernel

private def box36647_14_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram911_run0 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram911_right : Option (Grid 11) := box36647_14_gram911_rightRows.map Grid.ofRows
private theorem box36647_14_gram911_right_eq : splitChild? row36647Orientation.signs box36647_14_gram911_run0 0 0 4 6 (-52726045636846) true = box36647_14_gram911_right := by decide +kernel

private theorem box36647_14_gram912_run : box36647_14_gram911_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram911_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram911_left

private def box36647_14_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram911_left 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram912_left : Option (Grid 11) := box36647_14_gram912_leftRows.map Grid.ofRows
private theorem box36647_14_gram912_left_eq : splitChild? row36647Orientation.signs box36647_14_gram911_left 0 0 5 6 (151352488492470) false = box36647_14_gram912_left := by decide +kernel

private def box36647_14_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram911_left 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram912_right : Option (Grid 11) := box36647_14_gram912_rightRows.map Grid.ofRows
private theorem box36647_14_gram912_right_eq : splitChild? row36647Orientation.signs box36647_14_gram911_left 0 0 5 6 (151352488492470) true = box36647_14_gram912_right := by decide +kernel

private def box36647_14_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram912_left.bind (run row36647Orientation.signs 4 0x426542a6a465a265))).map Grid.toRows)
private def box36647_14_gram913_run0 : Option (Grid 11) := box36647_14_gram913_run0Rows.map Grid.ofRows
private theorem box36647_14_gram913_run0_eq : (box36647_14_gram912_left.bind (run row36647Orientation.signs 4 0x426542a6a465a265)) = box36647_14_gram913_run0 := by decide +kernel

private theorem box36647_14_gram913_run : box36647_14_gram912_left.bind (run row36647Orientation.signs 4 0x426542a6a465a265) = box36647_14_gram913_run0 :=
  box36647_14_gram913_run0_eq

private def box36647_14_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram913_run0 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram913_left : Option (Grid 11) := box36647_14_gram913_leftRows.map Grid.ofRows
private theorem box36647_14_gram913_left_eq : splitChild? row36647Orientation.signs box36647_14_gram913_run0 0 0 4 5 (77382656350752) false = box36647_14_gram913_left := by decide +kernel

private def box36647_14_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram913_run0 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram913_right : Option (Grid 11) := box36647_14_gram913_rightRows.map Grid.ofRows
private theorem box36647_14_gram913_right_eq : splitChild? row36647Orientation.signs box36647_14_gram913_run0 0 0 4 5 (77382656350752) true = box36647_14_gram913_right := by decide +kernel

private def box36647_14_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram913_left.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram914_run0 : Option (Grid 11) := box36647_14_gram914_run0Rows.map Grid.ofRows
private theorem box36647_14_gram914_run0_eq : (box36647_14_gram913_left.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram914_run0 := by decide +kernel

private theorem box36647_14_gram914_run : box36647_14_gram913_left.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram914_run0 :=
  box36647_14_gram914_run0_eq

def box36647_14_gram914 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram914_checked : box36647_14_gram914.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram913_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram914_run (by decide +kernel)

private def box36647_14_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram913_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251))).map Grid.toRows)
private def box36647_14_gram915_run0 : Option (Grid 11) := box36647_14_gram915_run0Rows.map Grid.ofRows
private theorem box36647_14_gram915_run0_eq : (box36647_14_gram913_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251)) = box36647_14_gram915_run0 := by decide +kernel

private theorem box36647_14_gram915_run : box36647_14_gram913_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251) = box36647_14_gram915_run0 :=
  box36647_14_gram915_run0_eq

def box36647_14_gram915 : Tree 11 := .close 6 0x425121a5a265426565424251
private theorem box36647_14_gram915_checked : box36647_14_gram915.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram913_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram915_run (by decide +kernel)

def box36647_14_gram913 : Tree 11 := .split 4 0x426542a6a465a265 4 5 (77382656350752) box36647_14_gram914 box36647_14_gram915
private theorem box36647_14_gram913_checked : box36647_14_gram913.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram912_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram913_run box36647_14_gram913_left_eq box36647_14_gram913_right_eq box36647_14_gram914_checked box36647_14_gram915_checked

private def box36647_14_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram912_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276506276526052))).map Grid.toRows)
private def box36647_14_gram916_run0 : Option (Grid 11) := box36647_14_gram916_run0Rows.map Grid.ofRows
private theorem box36647_14_gram916_run0_eq : (box36647_14_gram912_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276506276526052)) = box36647_14_gram916_run0 := by decide +kernel

private def box36647_14_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram916_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_14_gram916_run8 : Option (Grid 11) := box36647_14_gram916_run8Rows.map Grid.ofRows
private theorem box36647_14_gram916_run8_eq : (box36647_14_gram916_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_14_gram916_run8 := by decide +kernel

private theorem box36647_14_gram916_run : box36647_14_gram912_right.bind (run row36647Orientation.signs 10 0x2150506260525062605242969276506276526052) = box36647_14_gram916_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2150506260525062605242969276506276526052 box36647_14_gram916_run0_eq (box36647_14_gram916_run8_eq)

private def box36647_14_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram916_run8 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram916_left : Option (Grid 11) := box36647_14_gram916_leftRows.map Grid.ofRows
private theorem box36647_14_gram916_left_eq : splitChild? row36647Orientation.signs box36647_14_gram916_run8 0 0 4 5 (77382656350752) false = box36647_14_gram916_left := by decide +kernel

private def box36647_14_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram916_run8 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram916_right : Option (Grid 11) := box36647_14_gram916_rightRows.map Grid.ofRows
private theorem box36647_14_gram916_right_eq : splitChild? row36647Orientation.signs box36647_14_gram916_run8 0 0 4 5 (77382656350752) true = box36647_14_gram916_right := by decide +kernel

private def box36647_14_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram916_left.bind (run row36647Orientation.signs 8 0x764242514296927621a5a2657694726492546472746276526542429795647462765265424251))).map Grid.toRows)
private def box36647_14_gram917_run0 : Option (Grid 11) := box36647_14_gram917_run0Rows.map Grid.ofRows
private theorem box36647_14_gram917_run0_eq : (box36647_14_gram916_left.bind (run row36647Orientation.signs 8 0x764242514296927621a5a2657694726492546472746276526542429795647462765265424251)) = box36647_14_gram917_run0 := by decide +kernel

private def box36647_14_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram917_run0.bind (run row36647Orientation.signs 8 0x764242514296927621a5a26576947264925464727462))).map Grid.toRows)
private def box36647_14_gram917_run8 : Option (Grid 11) := box36647_14_gram917_run8Rows.map Grid.ofRows
private theorem box36647_14_gram917_run8_eq : (box36647_14_gram917_run0.bind (run row36647Orientation.signs 8 0x764242514296927621a5a26576947264925464727462)) = box36647_14_gram917_run8 := by decide +kernel

private def box36647_14_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram917_run8.bind (run row36647Orientation.signs 3 0x764242514296))).map Grid.toRows)
private def box36647_14_gram917_run16 : Option (Grid 11) := box36647_14_gram917_run16Rows.map Grid.ofRows
private theorem box36647_14_gram917_run16_eq : (box36647_14_gram917_run8.bind (run row36647Orientation.signs 3 0x764242514296)) = box36647_14_gram917_run16 := by decide +kernel

private theorem box36647_14_gram917_run : box36647_14_gram916_left.bind (run row36647Orientation.signs 19 0x764242514296927621a5a2657694726492546472746276526542429795647462765265424251) = box36647_14_gram917_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x764242514296927621a5a2657694726492546472746276526542429795647462765265424251 box36647_14_gram917_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x764242514296927621a5a26576947264925464727462 box36647_14_gram917_run8_eq (box36647_14_gram917_run16_eq))

def box36647_14_gram917 : Tree 11 := .close 19 0x764242514296927621a5a2657694726492546472746276526542429795647462765265424251
private theorem box36647_14_gram917_checked : box36647_14_gram917.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram916_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram917_run (by decide +kernel)

private def box36647_14_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram916_right.bind (run row36647Orientation.signs 3 0x429774624251))).map Grid.toRows)
private def box36647_14_gram918_run0 : Option (Grid 11) := box36647_14_gram918_run0Rows.map Grid.ofRows
private theorem box36647_14_gram918_run0_eq : (box36647_14_gram916_right.bind (run row36647Orientation.signs 3 0x429774624251)) = box36647_14_gram918_run0 := by decide +kernel

private theorem box36647_14_gram918_run : box36647_14_gram916_right.bind (run row36647Orientation.signs 3 0x429774624251) = box36647_14_gram918_run0 :=
  box36647_14_gram918_run0_eq

private def box36647_14_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram918_run0 0 0 4 6 (-77382656350752) false).map Grid.toRows)
private def box36647_14_gram918_left : Option (Grid 11) := box36647_14_gram918_leftRows.map Grid.ofRows
private theorem box36647_14_gram918_left_eq : splitChild? row36647Orientation.signs box36647_14_gram918_run0 0 0 4 6 (-77382656350752) false = box36647_14_gram918_left := by decide +kernel

private def box36647_14_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram918_run0 0 0 4 6 (-77382656350752) true).map Grid.toRows)
private def box36647_14_gram918_right : Option (Grid 11) := box36647_14_gram918_rightRows.map Grid.ofRows
private theorem box36647_14_gram918_right_eq : splitChild? row36647Orientation.signs box36647_14_gram918_run0 0 0 4 6 (-77382656350752) true = box36647_14_gram918_right := by decide +kernel

private def box36647_14_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram918_left.bind (run row36647Orientation.signs 3 0x764242767694))).map Grid.toRows)
private def box36647_14_gram919_run0 : Option (Grid 11) := box36647_14_gram919_run0Rows.map Grid.ofRows
private theorem box36647_14_gram919_run0_eq : (box36647_14_gram918_left.bind (run row36647Orientation.signs 3 0x764242767694)) = box36647_14_gram919_run0 := by decide +kernel

private theorem box36647_14_gram919_run : box36647_14_gram918_left.bind (run row36647Orientation.signs 3 0x764242767694) = box36647_14_gram919_run0 :=
  box36647_14_gram919_run0_eq

def box36647_14_gram919 : Tree 11 := .close 3 0x764242767694
private theorem box36647_14_gram919_checked : box36647_14_gram919.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram918_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram919_run (by decide +kernel)

private def box36647_14_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram918_right.bind (run row36647Orientation.signs 4 0x6472765276426542))).map Grid.toRows)
private def box36647_14_gram920_run0 : Option (Grid 11) := box36647_14_gram920_run0Rows.map Grid.ofRows
private theorem box36647_14_gram920_run0_eq : (box36647_14_gram918_right.bind (run row36647Orientation.signs 4 0x6472765276426542)) = box36647_14_gram920_run0 := by decide +kernel

private theorem box36647_14_gram920_run : box36647_14_gram918_right.bind (run row36647Orientation.signs 4 0x6472765276426542) = box36647_14_gram920_run0 :=
  box36647_14_gram920_run0_eq

def box36647_14_gram920 : Tree 11 := .close 4 0x6472765276426542
private theorem box36647_14_gram920_checked : box36647_14_gram920.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram918_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram920_run (by decide +kernel)

def box36647_14_gram918 : Tree 11 := .split 3 0x429774624251 4 6 (-77382656350752) box36647_14_gram919 box36647_14_gram920
private theorem box36647_14_gram918_checked : box36647_14_gram918.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram916_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram918_run box36647_14_gram918_left_eq box36647_14_gram918_right_eq box36647_14_gram919_checked box36647_14_gram920_checked

def box36647_14_gram916 : Tree 11 := .split 10 0x2150506260525062605242969276506276526052 4 5 (77382656350752) box36647_14_gram917 box36647_14_gram918
private theorem box36647_14_gram916_checked : box36647_14_gram916.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram912_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram916_run box36647_14_gram916_left_eq box36647_14_gram916_right_eq box36647_14_gram917_checked box36647_14_gram918_checked

def box36647_14_gram912 : Tree 11 := .split 0 0x0 5 6 (151352488492470) box36647_14_gram913 box36647_14_gram916
private theorem box36647_14_gram912_checked : box36647_14_gram912.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram911_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram912_run box36647_14_gram912_left_eq box36647_14_gram912_right_eq box36647_14_gram913_checked box36647_14_gram916_checked

private def box36647_14_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram911_right.bind (run row36647Orientation.signs 8 0x765276426542425121a5a26565424296))).map Grid.toRows)
private def box36647_14_gram921_run0 : Option (Grid 11) := box36647_14_gram921_run0Rows.map Grid.ofRows
private theorem box36647_14_gram921_run0_eq : (box36647_14_gram911_right.bind (run row36647Orientation.signs 8 0x765276426542425121a5a26565424296)) = box36647_14_gram921_run0 := by decide +kernel

private theorem box36647_14_gram921_run : box36647_14_gram911_right.bind (run row36647Orientation.signs 8 0x765276426542425121a5a26565424296) = box36647_14_gram921_run0 :=
  box36647_14_gram921_run0_eq

def box36647_14_gram921 : Tree 11 := .close 8 0x765276426542425121a5a26565424296
private theorem box36647_14_gram921_checked : box36647_14_gram921.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram911_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram921_run (by decide +kernel)

def box36647_14_gram911 : Tree 11 := .split 1 0x4251 4 6 (-52726045636846) box36647_14_gram912 box36647_14_gram921
private theorem box36647_14_gram911_checked : box36647_14_gram911.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram901_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram911_run box36647_14_gram911_left_eq box36647_14_gram911_right_eq box36647_14_gram912_checked box36647_14_gram921_checked

def box36647_14_gram901 : Tree 11 := .split 2 0x42969276 4 5 (52726045636846) box36647_14_gram902 box36647_14_gram911
private theorem box36647_14_gram901_checked : box36647_14_gram901.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram875_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram901_run box36647_14_gram901_left_eq box36647_14_gram901_right_eq box36647_14_gram902_checked box36647_14_gram911_checked

def box36647_14_gram875 : Tree 11 := .split 0 0x0 5 6 (102039267064658) box36647_14_gram876 box36647_14_gram901
theorem box36647_14_gram875_checked : box36647_14_gram875.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram875_run box36647_14_gram875_left_eq box36647_14_gram875_right_eq box36647_14_gram876_checked box36647_14_gram901_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
