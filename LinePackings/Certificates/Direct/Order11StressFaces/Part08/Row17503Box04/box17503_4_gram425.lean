module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram424_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a285a385))).map Grid.toRows)
private def box17503_4_gram425_run0 : Option (Grid 11) := box17503_4_gram425_run0Rows.map Grid.ofRows
private theorem box17503_4_gram425_run0_eq : (box17503_4_gram424_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a285a385)) = box17503_4_gram425_run0 := by decide +kernel

private theorem box17503_4_gram425_run : box17503_4_gram424_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a285a385) = box17503_4_gram425_run0 :=
  box17503_4_gram425_run0_eq

private def box17503_4_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram425_run0 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram425_left : Option (Grid 11) := box17503_4_gram425_leftRows.map Grid.ofRows
private theorem box17503_4_gram425_left_eq : splitChild? row17503Orientation.signs box17503_4_gram425_run0 0 0 1 8 (146745554032128) false = box17503_4_gram425_left := by decide +kernel

private def box17503_4_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram425_run0 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram425_right : Option (Grid 11) := box17503_4_gram425_rightRows.map Grid.ofRows
private theorem box17503_4_gram425_right_eq : splitChild? row17503Orientation.signs box17503_4_gram425_run0 0 0 1 8 (146745554032128) true = box17503_4_gram425_right := by decide +kernel

private theorem box17503_4_gram426_run : box17503_4_gram425_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram425_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram425_left

private def box17503_4_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram425_left 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram426_left : Option (Grid 11) := box17503_4_gram426_leftRows.map Grid.ofRows
private theorem box17503_4_gram426_left_eq : splitChild? row17503Orientation.signs box17503_4_gram425_left 0 0 1 10 (119471492268051) false = box17503_4_gram426_left := by decide +kernel

private def box17503_4_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram425_left 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram426_right : Option (Grid 11) := box17503_4_gram426_rightRows.map Grid.ofRows
private theorem box17503_4_gram426_right_eq : splitChild? row17503Orientation.signs box17503_4_gram425_left 0 0 1 10 (119471492268051) true = box17503_4_gram426_right := by decide +kernel

private theorem box17503_4_gram427_run : box17503_4_gram426_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram426_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram426_left

private def box17503_4_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram426_left 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram427_left : Option (Grid 11) := box17503_4_gram427_leftRows.map Grid.ofRows
private theorem box17503_4_gram427_left_eq : splitChild? row17503Orientation.signs box17503_4_gram426_left 0 0 8 10 (-170735203596236) false = box17503_4_gram427_left := by decide +kernel

private def box17503_4_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram426_left 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram427_right : Option (Grid 11) := box17503_4_gram427_rightRows.map Grid.ofRows
private theorem box17503_4_gram427_right_eq : splitChild? row17503Orientation.signs box17503_4_gram426_left 0 0 8 10 (-170735203596236) true = box17503_4_gram427_right := by decide +kernel

private def box17503_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram427_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1))).map Grid.toRows)
private def box17503_4_gram428_run0 : Option (Grid 11) := box17503_4_gram428_run0Rows.map Grid.ofRows
private theorem box17503_4_gram428_run0_eq : (box17503_4_gram427_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1)) = box17503_4_gram428_run0 := by decide +kernel

private theorem box17503_4_gram428_run : box17503_4_gram427_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1) = box17503_4_gram428_run0 :=
  box17503_4_gram428_run0_eq

private def box17503_4_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram428_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram428_left : Option (Grid 11) := box17503_4_gram428_leftRows.map Grid.ofRows
private theorem box17503_4_gram428_left_eq : splitChild? row17503Orientation.signs box17503_4_gram428_run0 0 0 1 8 (121934801418028) false = box17503_4_gram428_left := by decide +kernel

private def box17503_4_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram428_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram428_right : Option (Grid 11) := box17503_4_gram428_rightRows.map Grid.ofRows
private theorem box17503_4_gram428_right_eq : splitChild? row17503Orientation.signs box17503_4_gram428_run0 0 0 1 8 (121934801418028) true = box17503_4_gram428_right := by decide +kernel

private def box17503_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram428_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481a0412180908384a19381a08140818031))).map Grid.toRows)
private def box17503_4_gram429_run0 : Option (Grid 11) := box17503_4_gram429_run0Rows.map Grid.ofRows
private theorem box17503_4_gram429_run0_eq : (box17503_4_gram428_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481a0412180908384a19381a08140818031)) = box17503_4_gram429_run0 := by decide +kernel

private def box17503_4_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram429_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481))).map Grid.toRows)
private def box17503_4_gram429_run8 : Option (Grid 11) := box17503_4_gram429_run8Rows.map Grid.ofRows
private theorem box17503_4_gram429_run8_eq : (box17503_4_gram429_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481)) = box17503_4_gram429_run8 := by decide +kernel

private def box17503_4_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram429_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a1))).map Grid.toRows)
private def box17503_4_gram429_run16 : Option (Grid 11) := box17503_4_gram429_run16Rows.map Grid.ofRows
private theorem box17503_4_gram429_run16_eq : (box17503_4_gram429_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a1)) = box17503_4_gram429_run16 := by decide +kernel

private def box17503_4_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram429_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a1))).map Grid.toRows)
private def box17503_4_gram429_run24 : Option (Grid 11) := box17503_4_gram429_run24Rows.map Grid.ofRows
private theorem box17503_4_gram429_run24_eq : (box17503_4_gram429_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285718391a2976292a172a1)) = box17503_4_gram429_run24 := by decide +kernel

private def box17503_4_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram429_run24.bind (run row17503Orientation.signs 4 0x219882a721a77296))).map Grid.toRows)
private def box17503_4_gram429_run32 : Option (Grid 11) := box17503_4_gram429_run32Rows.map Grid.ofRows
private theorem box17503_4_gram429_run32_eq : (box17503_4_gram429_run24.bind (run row17503Orientation.signs 4 0x219882a721a77296)) = box17503_4_gram429_run32 := by decide +kernel

private theorem box17503_4_gram429_run : box17503_4_gram428_left.bind (run row17503Orientation.signs 36 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481a0412180908384a19381a08140818031) = box17503_4_gram429_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481a0412180908384a19381a08140818031 box17503_4_gram429_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481 box17503_4_gram429_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a1 box17503_4_gram429_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a721a77296927682a5a285718391a2976292a172a1 box17503_4_gram429_run24_eq (box17503_4_gram429_run32_eq))))

def box17503_4_gram429 : Tree 11 := .close 36 0x219882a721a77296927682a5a285718391a2976292a172a182318721a9802180729682a5a28592a190818231a980321071a474a190a17481a0412180908384a19381a08140818031
private theorem box17503_4_gram429_checked : box17503_4_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram428_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram429_run (by decide +kernel)

private def box17503_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram428_right.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a47483718387a184a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram430_run0 : Option (Grid 11) := box17503_4_gram430_run0Rows.map Grid.ofRows
private theorem box17503_4_gram430_run0_eq : (box17503_4_gram428_right.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a47483718387a184a193814381a0818031)) = box17503_4_gram430_run0 := by decide +kernel

private def box17503_4_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_run0.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a4))).map Grid.toRows)
private def box17503_4_gram430_run8 : Option (Grid 11) := box17503_4_gram430_run8Rows.map Grid.ofRows
private theorem box17503_4_gram430_run8_eq : (box17503_4_gram430_run0.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a4)) = box17503_4_gram430_run8 := by decide +kernel

private def box17503_4_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_run8.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a193814381))).map Grid.toRows)
private def box17503_4_gram430_run16 : Option (Grid 11) := box17503_4_gram430_run16Rows.map Grid.ofRows
private theorem box17503_4_gram430_run16_eq : (box17503_4_gram430_run8.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a193814381)) = box17503_4_gram430_run16 := by decide +kernel

private def box17503_4_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_run16.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a9))).map Grid.toRows)
private def box17503_4_gram430_run24 : Option (Grid 11) := box17503_4_gram430_run24Rows.map Grid.ofRows
private theorem box17503_4_gram430_run24_eq : (box17503_4_gram430_run16.bind (run row17503Orientation.signs 8 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a9)) = box17503_4_gram430_run24 := by decide +kernel

private def box17503_4_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_run24.bind (run row17503Orientation.signs 7 0x75a15198a38595a353a8a3856194))).map Grid.toRows)
private def box17503_4_gram430_run32 : Option (Grid 11) := box17503_4_gram430_run32Rows.map Grid.ofRows
private theorem box17503_4_gram430_run32_eq : (box17503_4_gram430_run24.bind (run row17503Orientation.signs 7 0x75a15198a38595a353a8a3856194)) = box17503_4_gram430_run32 := by decide +kernel

private theorem box17503_4_gram430_run : box17503_4_gram428_right.bind (run row17503Orientation.signs 39 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a47483718387a184a193814381a0818031) = box17503_4_gram430_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a47483718387a184a193814381a0818031 box17503_4_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a4 box17503_4_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a193814381 box17503_4_gram430_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a9 box17503_4_gram430_run24_eq (box17503_4_gram430_run32_eq))))

private def box17503_4_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram430_run32 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram430_left : Option (Grid 11) := box17503_4_gram430_leftRows.map Grid.ofRows
private theorem box17503_4_gram430_left_eq : splitChild? row17503Orientation.signs box17503_4_gram430_run32 0 0 1 10 (106655564436005) false = box17503_4_gram430_left := by decide +kernel

private def box17503_4_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram430_run32 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram430_right : Option (Grid 11) := box17503_4_gram430_rightRows.map Grid.ofRows
private theorem box17503_4_gram430_right_eq : splitChild? row17503Orientation.signs box17503_4_gram430_run32 0 0 1 10 (106655564436005) true = box17503_4_gram430_right := by decide +kernel

private def box17503_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_left.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a154a192a172a140a1a671a371a941a041))).map Grid.toRows)
private def box17503_4_gram431_run0 : Option (Grid 11) := box17503_4_gram431_run0Rows.map Grid.ofRows
private theorem box17503_4_gram431_run0_eq : (box17503_4_gram430_left.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a154a192a172a140a1a671a371a941a041)) = box17503_4_gram431_run0 := by decide +kernel

private def box17503_4_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram431_run0.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a1))).map Grid.toRows)
private def box17503_4_gram431_run8 : Option (Grid 11) := box17503_4_gram431_run8Rows.map Grid.ofRows
private theorem box17503_4_gram431_run8_eq : (box17503_4_gram431_run0.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a1)) = box17503_4_gram431_run8 := by decide +kernel

private def box17503_4_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram431_run8.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a3))).map Grid.toRows)
private def box17503_4_gram431_run16 : Option (Grid 11) := box17503_4_gram431_run16Rows.map Grid.ofRows
private theorem box17503_4_gram431_run16_eq : (box17503_4_gram431_run8.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a3)) = box17503_4_gram431_run16 := by decide +kernel

private def box17503_4_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram431_run16.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8))).map Grid.toRows)
private def box17503_4_gram431_run24 : Option (Grid 11) := box17503_4_gram431_run24Rows.map Grid.ofRows
private theorem box17503_4_gram431_run24_eq : (box17503_4_gram431_run16.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8)) = box17503_4_gram431_run24 := by decide +kernel

private def box17503_4_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram431_run24.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a671))).map Grid.toRows)
private def box17503_4_gram431_run32 : Option (Grid 11) := box17503_4_gram431_run32Rows.map Grid.ofRows
private theorem box17503_4_gram431_run32_eq : (box17503_4_gram431_run24.bind (run row17503Orientation.signs 8 0x907670a5a0856094508454a390625062605297a175a192a160a1a671)) = box17503_4_gram431_run32 := by decide +kernel

private def box17503_4_gram431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram431_run32.bind (run row17503Orientation.signs 6 0x907670a5a0856094508454a3))).map Grid.toRows)
private def box17503_4_gram431_run40 : Option (Grid 11) := box17503_4_gram431_run40Rows.map Grid.ofRows
private theorem box17503_4_gram431_run40_eq : (box17503_4_gram431_run32.bind (run row17503Orientation.signs 6 0x907670a5a0856094508454a3)) = box17503_4_gram431_run40 := by decide +kernel

private theorem box17503_4_gram431_run : box17503_4_gram430_left.bind (run row17503Orientation.signs 46 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a154a192a172a140a1a671a371a941a041) = box17503_4_gram431_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a154a192a172a140a1a671a371a941a041 box17503_4_gram431_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a1 box17503_4_gram431_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a3 box17503_4_gram431_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8 box17503_4_gram431_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x907670a5a0856094508454a390625062605297a175a192a160a1a671 box17503_4_gram431_run32_eq (box17503_4_gram431_run40_eq)))))

def box17503_4_gram431 : Tree 11 := .close 46 0x907670a5a0856094508454a390625062605297a175a192a160a1a6716571a3714371a271703161a953a851a8519864a797a67296927671a4508495a354a37183504397a187a175a184a174a154a192a172a140a1a671a371a941a041
private theorem box17503_4_gram431_checked : box17503_4_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram430_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram431_run (by decide +kernel)

private def box17503_4_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram430_right.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3718397a187a184a174a154a1a371a941))).map Grid.toRows)
private def box17503_4_gram432_run0 : Option (Grid 11) := box17503_4_gram432_run0Rows.map Grid.ofRows
private theorem box17503_4_gram432_run0_eq : (box17503_4_gram430_right.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3718397a187a184a174a154a1a371a941)) = box17503_4_gram432_run0 := by decide +kernel

private def box17503_4_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram432_run0.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3))).map Grid.toRows)
private def box17503_4_gram432_run8 : Option (Grid 11) := box17503_4_gram432_run8Rows.map Grid.ofRows
private theorem box17503_4_gram432_run8_eq : (box17503_4_gram432_run0.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3)) = box17503_4_gram432_run8 := by decide +kernel

private def box17503_4_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram432_run8.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a9417031))).map Grid.toRows)
private def box17503_4_gram432_run16 : Option (Grid 11) := box17503_4_gram432_run16Rows.map Grid.ofRows
private theorem box17503_4_gram432_run16_eq : (box17503_4_gram432_run8.bind (run row17503Orientation.signs 8 0xa097a096709690766084605297a19081a67186716571a9417031)) = box17503_4_gram432_run16 := by decide +kernel

private def box17503_4_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram432_run16.bind (run row17503Orientation.signs 5 0xa097a096709690766084))).map Grid.toRows)
private def box17503_4_gram432_run24 : Option (Grid 11) := box17503_4_gram432_run24Rows.map Grid.ofRows
private theorem box17503_4_gram432_run24_eq : (box17503_4_gram432_run16.bind (run row17503Orientation.signs 5 0xa097a096709690766084)) = box17503_4_gram432_run24 := by decide +kernel

private theorem box17503_4_gram432_run : box17503_4_gram430_right.bind (run row17503Orientation.signs 29 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3718397a187a184a174a154a1a371a941) = box17503_4_gram432_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3718397a187a184a174a154a1a371a941 box17503_4_gram432_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3 box17503_4_gram432_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa097a096709690766084605297a19081a67186716571a9417031 box17503_4_gram432_run16_eq (box17503_4_gram432_run24_eq)))

def box17503_4_gram432 : Tree 11 := .close 29 0xa097a096709690766084605297a19081a67186716571a941703161a991a851a8a69797a491a4508454a3718397a187a184a174a154a1a371a941
private theorem box17503_4_gram432_checked : box17503_4_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram430_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram432_run (by decide +kernel)

def box17503_4_gram430 : Tree 11 := .split 39 0x75a15198a38595a353a8a385619453a864a7a697a38574a1a371403161a975a853a8a385718397a187a1938143819081a371a941903153a891a851a871a47483718387a184a193814381a0818031 1 10 (106655564436005) box17503_4_gram431 box17503_4_gram432
private theorem box17503_4_gram430_checked : box17503_4_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram428_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram430_run box17503_4_gram430_left_eq box17503_4_gram430_right_eq box17503_4_gram431_checked box17503_4_gram432_checked

def box17503_4_gram428 : Tree 11 := .split 4 0x97a1a94191a884a1 1 8 (121934801418028) box17503_4_gram429 box17503_4_gram430
private theorem box17503_4_gram428_checked : box17503_4_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram427_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram428_run box17503_4_gram428_left_eq box17503_4_gram428_right_eq box17503_4_gram429_checked box17503_4_gram430_checked

private theorem box17503_4_gram433_run : box17503_4_gram427_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram427_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram427_right

private def box17503_4_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram427_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram433_left : Option (Grid 11) := box17503_4_gram433_leftRows.map Grid.ofRows
private theorem box17503_4_gram433_left_eq : splitChild? row17503Orientation.signs box17503_4_gram427_right 0 0 1 8 (121934801418028) false = box17503_4_gram433_left := by decide +kernel

private def box17503_4_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram427_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram433_right : Option (Grid 11) := box17503_4_gram433_rightRows.map Grid.ofRows
private theorem box17503_4_gram433_right_eq : splitChild? row17503Orientation.signs box17503_4_gram427_right 0 0 1 8 (121934801418028) true = box17503_4_gram433_right := by decide +kernel

private def box17503_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram433_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231218082a5a285823132102180a9818031))).map Grid.toRows)
private def box17503_4_gram434_run0 : Option (Grid 11) := box17503_4_gram434_run0Rows.map Grid.ofRows
private theorem box17503_4_gram434_run0_eq : (box17503_4_gram433_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231218082a5a285823132102180a9818031)) = box17503_4_gram434_run0 := by decide +kernel

private def box17503_4_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram434_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231))).map Grid.toRows)
private def box17503_4_gram434_run8 : Option (Grid 11) := box17503_4_gram434_run8Rows.map Grid.ofRows
private theorem box17503_4_gram434_run8_eq : (box17503_4_gram434_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231)) = box17503_4_gram434_run8 := by decide +kernel

private def box17503_4_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram434_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a941))).map Grid.toRows)
private def box17503_4_gram434_run16 : Option (Grid 11) := box17503_4_gram434_run16Rows.map Grid.ofRows
private theorem box17503_4_gram434_run16_eq : (box17503_4_gram434_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28591a2976297a192a172a1a941)) = box17503_4_gram434_run16 := by decide +kernel

private def box17503_4_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram434_run16.bind (run row17503Orientation.signs 4 0x219821a772969276))).map Grid.toRows)
private def box17503_4_gram434_run24 : Option (Grid 11) := box17503_4_gram434_run24Rows.map Grid.ofRows
private theorem box17503_4_gram434_run24_eq : (box17503_4_gram434_run16.bind (run row17503Orientation.signs 4 0x219821a772969276)) = box17503_4_gram434_run24 := by decide +kernel

private theorem box17503_4_gram434_run : box17503_4_gram433_left.bind (run row17503Orientation.signs 28 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231218082a5a285823132102180a9818031) = box17503_4_gram434_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231218082a5a285823132102180a9818031 box17503_4_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231 box17503_4_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219821a77296927682a5a28591a2976297a192a172a1a941 box17503_4_gram434_run16_eq (box17503_4_gram434_run24_eq)))

def box17503_4_gram434 : Tree 11 := .close 28 0x219821a77296927682a5a28591a2976297a192a172a1a9418231218032109276a28591a272a18231218082a5a285823132102180a9818031
private theorem box17503_4_gram434_checked : box17503_4_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram433_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram434_run (by decide +kernel)

private def box17503_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram433_right.bind (run row17503Orientation.signs 5 0x4381903191a884a19381))).map Grid.toRows)
private def box17503_4_gram435_run0 : Option (Grid 11) := box17503_4_gram435_run0Rows.map Grid.ofRows
private theorem box17503_4_gram435_run0_eq : (box17503_4_gram433_right.bind (run row17503Orientation.signs 5 0x4381903191a884a19381)) = box17503_4_gram435_run0 := by decide +kernel

private theorem box17503_4_gram435_run : box17503_4_gram433_right.bind (run row17503Orientation.signs 5 0x4381903191a884a19381) = box17503_4_gram435_run0 :=
  box17503_4_gram435_run0_eq

private def box17503_4_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram435_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram435_left : Option (Grid 11) := box17503_4_gram435_leftRows.map Grid.ofRows
private theorem box17503_4_gram435_left_eq : splitChild? row17503Orientation.signs box17503_4_gram435_run0 0 0 1 10 (106655564436005) false = box17503_4_gram435_left := by decide +kernel

private def box17503_4_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram435_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram435_right : Option (Grid 11) := box17503_4_gram435_rightRows.map Grid.ofRows
private theorem box17503_4_gram435_right_eq : splitChild? row17503Orientation.signs box17503_4_gram435_run0 0 0 1 10 (106655564436005) true = box17503_4_gram435_right := by decide +kernel

private def box17503_4_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram435_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram436_run0 : Option (Grid 11) := box17503_4_gram436_run0Rows.map Grid.ofRows
private theorem box17503_4_gram436_run0_eq : (box17503_4_gram435_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram436_run0 := by decide +kernel

private theorem box17503_4_gram436_run : box17503_4_gram435_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram436_run0 :=
  box17503_4_gram436_run0_eq

private def box17503_4_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram436_run0 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram436_left : Option (Grid 11) := box17503_4_gram436_leftRows.map Grid.ofRows
private theorem box17503_4_gram436_left_eq : splitChild? row17503Orientation.signs box17503_4_gram436_run0 0 0 8 10 (-157919275764190) false = box17503_4_gram436_left := by decide +kernel

private def box17503_4_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram436_run0 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram436_right : Option (Grid 11) := box17503_4_gram436_rightRows.map Grid.ofRows
private theorem box17503_4_gram436_right_eq : splitChild? row17503Orientation.signs box17503_4_gram436_run0 0 0 8 10 (-157919275764190) true = box17503_4_gram436_right := by decide +kernel

private def box17503_4_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram436_left.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a94175a853a891a87483718387a184a1a081))).map Grid.toRows)
private def box17503_4_gram437_run0 : Option (Grid 11) := box17503_4_gram437_run0Rows.map Grid.ofRows
private theorem box17503_4_gram437_run0_eq : (box17503_4_gram436_left.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a94175a853a891a87483718387a184a1a081)) = box17503_4_gram437_run0 := by decide +kernel

private def box17503_4_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram437_run0.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a941))).map Grid.toRows)
private def box17503_4_gram437_run8 : Option (Grid 11) := box17503_4_gram437_run8Rows.map Grid.ofRows
private theorem box17503_4_gram437_run8_eq : (box17503_4_gram437_run0.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a941)) = box17503_4_gram437_run8 := by decide +kernel

private def box17503_4_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram437_run8.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1))).map Grid.toRows)
private def box17503_4_gram437_run16 : Option (Grid 11) := box17503_4_gram437_run16Rows.map Grid.ofRows
private theorem box17503_4_gram437_run16_eq : (box17503_4_gram437_run8.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a77296a38597a174a1)) = box17503_4_gram437_run16 := by decide +kernel

private def box17503_4_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram437_run16.bind (run row17503Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box17503_4_gram437_run24 : Option (Grid 11) := box17503_4_gram437_run24Rows.map Grid.ofRows
private theorem box17503_4_gram437_run24_eq : (box17503_4_gram437_run16.bind (run row17503Orientation.signs 2 0x75a154a1)) = box17503_4_gram437_run24 := by decide +kernel

private theorem box17503_4_gram437_run : box17503_4_gram436_left.bind (run row17503Orientation.signs 26 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a94175a853a891a87483718387a184a1a081) = box17503_4_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a94175a853a891a87483718387a184a1a081 box17503_4_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a941 box17503_4_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x75a154a1a674518353a864a77296a38597a174a1 box17503_4_gram437_run16_eq (box17503_4_gram437_run24_eq)))

private def box17503_4_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram437_run24 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram437_left : Option (Grid 11) := box17503_4_gram437_leftRows.map Grid.ofRows
private theorem box17503_4_gram437_left_eq : splitChild? row17503Orientation.signs box17503_4_gram437_run24 0 0 1 8 (134340177725078) false = box17503_4_gram437_left := by decide +kernel

private def box17503_4_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram437_run24 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram437_right : Option (Grid 11) := box17503_4_gram437_rightRows.map Grid.ofRows
private theorem box17503_4_gram437_right_eq : splitChild? row17503Orientation.signs box17503_4_gram437_run24 0 0 1 8 (134340177725078) true = box17503_4_gram437_right := by decide +kernel

private def box17503_4_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram437_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a2718231a980218090818031))).map Grid.toRows)
private def box17503_4_gram438_run0 : Option (Grid 11) := box17503_4_gram438_run0Rows.map Grid.ofRows
private theorem box17503_4_gram438_run0_eq : (box17503_4_gram437_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a2718231a980218090818031)) = box17503_4_gram438_run0 := by decide +kernel

private def box17503_4_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram438_run0.bind (run row17503Orientation.signs 4 0x21a72187729682a5))).map Grid.toRows)
private def box17503_4_gram438_run8 : Option (Grid 11) := box17503_4_gram438_run8Rows.map Grid.ofRows
private theorem box17503_4_gram438_run8_eq : (box17503_4_gram438_run0.bind (run row17503Orientation.signs 4 0x21a72187729682a5)) = box17503_4_gram438_run8 := by decide +kernel

private theorem box17503_4_gram438_run : box17503_4_gram437_left.bind (run row17503Orientation.signs 12 0x21a72187729682a5a28592a1a2718231a980218090818031) = box17503_4_gram438_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a72187729682a5a28592a1a2718231a980218090818031 box17503_4_gram438_run0_eq (box17503_4_gram438_run8_eq)

def box17503_4_gram438 : Tree 11 := .close 12 0x21a72187729682a5a28592a1a2718231a980218090818031
private theorem box17503_4_gram438_checked : box17503_4_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram437_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram438_run (by decide +kernel)

private def box17503_4_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram437_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a09861947183504387a1a081908140818031))).map Grid.toRows)
private def box17503_4_gram439_run0 : Option (Grid 11) := box17503_4_gram439_run0Rows.map Grid.ofRows
private theorem box17503_4_gram439_run0_eq : (box17503_4_gram437_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a09861947183504387a1a081908140818031)) = box17503_4_gram439_run0 := by decide +kernel

private def box17503_4_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram439_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a098))).map Grid.toRows)
private def box17503_4_gram439_run8 : Option (Grid 11) := box17503_4_gram439_run8Rows.map Grid.ofRows
private theorem box17503_4_gram439_run8_eq : (box17503_4_gram439_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a098)) = box17503_4_gram439_run8 := by decide +kernel

private def box17503_4_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram439_run8.bind (run row17503Orientation.signs 7 0x10a7a09670969076605297a19781))).map Grid.toRows)
private def box17503_4_gram439_run16 : Option (Grid 11) := box17503_4_gram439_run16Rows.map Grid.ofRows
private theorem box17503_4_gram439_run16_eq : (box17503_4_gram439_run8.bind (run row17503Orientation.signs 7 0x10a7a09670969076605297a19781)) = box17503_4_gram439_run16 := by decide +kernel

private theorem box17503_4_gram439_run : box17503_4_gram437_right.bind (run row17503Orientation.signs 23 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a09861947183504387a1a081908140818031) = box17503_4_gram439_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a09861947183504387a1a081908140818031 box17503_4_gram439_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a098 box17503_4_gram439_run8_eq (box17503_4_gram439_run16_eq))

def box17503_4_gram439 : Tree 11 := .close 23 0x10a7a09670969076605297a19781a6716571a941703191a851a850a8a09861947183504387a1a081908140818031
private theorem box17503_4_gram439_checked : box17503_4_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram437_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram439_run (by decide +kernel)

def box17503_4_gram437 : Tree 11 := .split 26 0x75a154a1a674518353a864a77296a38597a174a1718387a1a37171a474a192a190a1a94175a853a891a87483718387a184a1a081 1 8 (134340177725078) box17503_4_gram438 box17503_4_gram439
private theorem box17503_4_gram437_checked : box17503_4_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram436_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram437_run box17503_4_gram437_left_eq box17503_4_gram437_right_eq box17503_4_gram438_checked box17503_4_gram439_checked

private def box17503_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram436_right.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_4_gram440_run0 : Option (Grid 11) := box17503_4_gram440_run0Rows.map Grid.ofRows
private theorem box17503_4_gram440_run0_eq : (box17503_4_gram436_right.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_4_gram440_run0 := by decide +kernel

private theorem box17503_4_gram440_run : box17503_4_gram436_right.bind (run row17503Orientation.signs 2 0xa38553a8) = box17503_4_gram440_run0 :=
  box17503_4_gram440_run0_eq

private def box17503_4_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram440_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram440_left : Option (Grid 11) := box17503_4_gram440_leftRows.map Grid.ofRows
private theorem box17503_4_gram440_left_eq : splitChild? row17503Orientation.signs box17503_4_gram440_run0 0 0 1 8 (134340177725078) false = box17503_4_gram440_left := by decide +kernel

private def box17503_4_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram440_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram440_right : Option (Grid 11) := box17503_4_gram440_rightRows.map Grid.ofRows
private theorem box17503_4_gram440_right_eq : splitChild? row17503Orientation.signs box17503_4_gram440_run0 0 0 1 8 (134340177725078) true = box17503_4_gram440_right := by decide +kernel

private def box17503_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram440_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218051a85183a9818031))).map Grid.toRows)
private def box17503_4_gram441_run0 : Option (Grid 11) := box17503_4_gram441_run0Rows.map Grid.ofRows
private theorem box17503_4_gram441_run0_eq : (box17503_4_gram440_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218051a85183a9818031)) = box17503_4_gram441_run0 := by decide +kernel

private def box17503_4_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram441_run0.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_4_gram441_run8 : Option (Grid 11) := box17503_4_gram441_run8Rows.map Grid.ofRows
private theorem box17503_4_gram441_run8_eq : (box17503_4_gram441_run0.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_4_gram441_run8 := by decide +kernel

private theorem box17503_4_gram441_run : box17503_4_gram440_left.bind (run row17503Orientation.signs 12 0x21a77296a28597a192a182a1a251218051a85183a9818031) = box17503_4_gram441_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a182a1a251218051a85183a9818031 box17503_4_gram441_run0_eq (box17503_4_gram441_run8_eq)

def box17503_4_gram441 : Tree 11 := .close 12 0x21a77296a28597a192a182a1a251218051a85183a9818031
private theorem box17503_4_gram441_checked : box17503_4_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram441_run (by decide +kernel)

private def box17503_4_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram440_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03153a891a851a8a3818031))).map Grid.toRows)
private def box17503_4_gram442_run0 : Option (Grid 11) := box17503_4_gram442_run0Rows.map Grid.ofRows
private theorem box17503_4_gram442_run0_eq : (box17503_4_gram440_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03153a891a851a8a3818031)) = box17503_4_gram442_run0 := by decide +kernel

private def box17503_4_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram442_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381))).map Grid.toRows)
private def box17503_4_gram442_run8 : Option (Grid 11) := box17503_4_gram442_run8Rows.map Grid.ofRows
private theorem box17503_4_gram442_run8_eq : (box17503_4_gram442_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381)) = box17503_4_gram442_run8 := by decide +kernel

private def box17503_4_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram442_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a8))).map Grid.toRows)
private def box17503_4_gram442_run16 : Option (Grid 11) := box17503_4_gram442_run16Rows.map Grid.ofRows
private theorem box17503_4_gram442_run16_eq : (box17503_4_gram442_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a8)) = box17503_4_gram442_run16 := by decide +kernel

private theorem box17503_4_gram442_run : box17503_4_gram440_right.bind (run row17503Orientation.signs 24 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03153a891a851a8a3818031) = box17503_4_gram442_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03153a891a851a8a3818031 box17503_4_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381 box17503_4_gram442_run8_eq (box17503_4_gram442_run16_eq))

def box17503_4_gram442 : Tree 11 := .close 24 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03153a891a851a8a3818031
private theorem box17503_4_gram442_checked : box17503_4_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram440_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram442_run (by decide +kernel)

def box17503_4_gram440 : Tree 11 := .split 2 0xa38553a8 1 8 (134340177725078) box17503_4_gram441 box17503_4_gram442
private theorem box17503_4_gram440_checked : box17503_4_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram436_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram440_run box17503_4_gram440_left_eq box17503_4_gram440_right_eq box17503_4_gram441_checked box17503_4_gram442_checked

def box17503_4_gram436 : Tree 11 := .split 1 0xa371 8 10 (-157919275764190) box17503_4_gram437 box17503_4_gram440
private theorem box17503_4_gram436_checked : box17503_4_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram435_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram436_run box17503_4_gram436_left_eq box17503_4_gram436_right_eq box17503_4_gram437_checked box17503_4_gram440_checked

private def box17503_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram435_right.bind (run row17503Orientation.signs 8 0xa371718387a171a474a14381903175a891a891a451a47483718387a184a1))).map Grid.toRows)
private def box17503_4_gram443_run0 : Option (Grid 11) := box17503_4_gram443_run0Rows.map Grid.ofRows
private theorem box17503_4_gram443_run0_eq : (box17503_4_gram435_right.bind (run row17503Orientation.signs 8 0xa371718387a171a474a14381903175a891a891a451a47483718387a184a1)) = box17503_4_gram443_run0 := by decide +kernel

private def box17503_4_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram443_run0.bind (run row17503Orientation.signs 7 0xa371718387a171a474a143819031))).map Grid.toRows)
private def box17503_4_gram443_run8 : Option (Grid 11) := box17503_4_gram443_run8Rows.map Grid.ofRows
private theorem box17503_4_gram443_run8_eq : (box17503_4_gram443_run0.bind (run row17503Orientation.signs 7 0xa371718387a171a474a143819031)) = box17503_4_gram443_run8 := by decide +kernel

private theorem box17503_4_gram443_run : box17503_4_gram435_right.bind (run row17503Orientation.signs 15 0xa371718387a171a474a14381903175a891a891a451a47483718387a184a1) = box17503_4_gram443_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa371718387a171a474a14381903175a891a891a451a47483718387a184a1 box17503_4_gram443_run0_eq (box17503_4_gram443_run8_eq)

private def box17503_4_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram443_run8 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram443_left : Option (Grid 11) := box17503_4_gram443_leftRows.map Grid.ofRows
private theorem box17503_4_gram443_left_eq : splitChild? row17503Orientation.signs box17503_4_gram443_run8 0 0 8 10 (-157919275764190) false = box17503_4_gram443_left := by decide +kernel

private def box17503_4_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram443_run8 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram443_right : Option (Grid 11) := box17503_4_gram443_rightRows.map Grid.ofRows
private theorem box17503_4_gram443_right_eq : splitChild? row17503Orientation.signs box17503_4_gram443_run8 0 0 8 10 (-157919275764190) true = box17503_4_gram443_right := by decide +kernel

private def box17503_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram443_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a8718387a1))).map Grid.toRows)
private def box17503_4_gram444_run0 : Option (Grid 11) := box17503_4_gram444_run0Rows.map Grid.ofRows
private theorem box17503_4_gram444_run0_eq : (box17503_4_gram443_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a8718387a1)) = box17503_4_gram444_run0 := by decide +kernel

private def box17503_4_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram444_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271725151987296a38595a397a175a192a1))).map Grid.toRows)
private def box17503_4_gram444_run8 : Option (Grid 11) := box17503_4_gram444_run8Rows.map Grid.ofRows
private theorem box17503_4_gram444_run8_eq : (box17503_4_gram444_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271725151987296a38595a397a175a192a1)) = box17503_4_gram444_run8 := by decide +kernel

private def box17503_4_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram444_run8.bind (run row17503Orientation.signs 6 0x321021a932a8927682a5a271))).map Grid.toRows)
private def box17503_4_gram444_run16 : Option (Grid 11) := box17503_4_gram444_run16Rows.map Grid.ofRows
private theorem box17503_4_gram444_run16_eq : (box17503_4_gram444_run8.bind (run row17503Orientation.signs 6 0x321021a932a8927682a5a271)) = box17503_4_gram444_run16 := by decide +kernel

private theorem box17503_4_gram444_run : box17503_4_gram443_left.bind (run row17503Orientation.signs 22 0x321021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a8718387a1) = box17503_4_gram444_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a8718387a1 box17503_4_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a932a8927682a5a271725151987296a38595a397a175a192a1 box17503_4_gram444_run8_eq (box17503_4_gram444_run16_eq))

def box17503_4_gram444 : Tree 11 := .close 22 0x321021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a8718387a1
private theorem box17503_4_gram444_checked : box17503_4_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram443_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram444_run (by decide +kernel)

private def box17503_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram443_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a8a385938153a891a851a8))).map Grid.toRows)
private def box17503_4_gram445_run0 : Option (Grid 11) := box17503_4_gram445_run0Rows.map Grid.ofRows
private theorem box17503_4_gram445_run0_eq : (box17503_4_gram443_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a8a385938153a891a851a8)) = box17503_4_gram445_run0 := by decide +kernel

private def box17503_4_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_4_gram445_run8 : Option (Grid 11) := box17503_4_gram445_run8Rows.map Grid.ofRows
private theorem box17503_4_gram445_run8_eq : (box17503_4_gram445_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198)) = box17503_4_gram445_run8 := by decide +kernel

private def box17503_4_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_4_gram445_run16 : Option (Grid 11) := box17503_4_gram445_run16Rows.map Grid.ofRows
private theorem box17503_4_gram445_run16_eq : (box17503_4_gram445_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543)) = box17503_4_gram445_run16 := by decide +kernel

private def box17503_4_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_4_gram445_run24 : Option (Grid 11) := box17503_4_gram445_run24Rows.map Grid.ofRows
private theorem box17503_4_gram445_run24_eq : (box17503_4_gram445_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1)) = box17503_4_gram445_run24 := by decide +kernel

private def box17503_4_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198))).map Grid.toRows)
private def box17503_4_gram445_run32 : Option (Grid 11) := box17503_4_gram445_run32Rows.map Grid.ofRows
private theorem box17503_4_gram445_run32_eq : (box17503_4_gram445_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198)) = box17503_4_gram445_run32 := by decide +kernel

private theorem box17503_4_gram445_run : box17503_4_gram443_right.bind (run row17503Orientation.signs 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a8a385938153a891a851a8) = box17503_4_gram445_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a8a385938153a891a851a8 box17503_4_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198 box17503_4_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543 box17503_4_gram445_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5198954354a15198954354a15198954354a15198954354a1 box17503_4_gram445_run24_eq (box17503_4_gram445_run32_eq))))

private def box17503_4_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram445_run32 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram445_left : Option (Grid 11) := box17503_4_gram445_leftRows.map Grid.ofRows
private theorem box17503_4_gram445_left_eq : splitChild? row17503Orientation.signs box17503_4_gram445_run32 0 0 1 8 (134340177725078) false = box17503_4_gram445_left := by decide +kernel

private def box17503_4_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram445_run32 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram445_right : Option (Grid 11) := box17503_4_gram445_rightRows.map Grid.ofRows
private theorem box17503_4_gram445_right_eq : splitChild? row17503Orientation.signs box17503_4_gram445_run32 0 0 1 8 (134340177725078) true = box17503_4_gram445_right := by decide +kernel

private def box17503_4_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980218051a85198a08190818031))).map Grid.toRows)
private def box17503_4_gram446_run0 : Option (Grid 11) := box17503_4_gram446_run0Rows.map Grid.ofRows
private theorem box17503_4_gram446_run0_eq : (box17503_4_gram445_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980218051a85198a08190818031)) = box17503_4_gram446_run0 := by decide +kernel

private def box17503_4_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram446_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_4_gram446_run8 : Option (Grid 11) := box17503_4_gram446_run8Rows.map Grid.ofRows
private theorem box17503_4_gram446_run8_eq : (box17503_4_gram446_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_4_gram446_run8 := by decide +kernel

private theorem box17503_4_gram446_run : box17503_4_gram445_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a251a980218051a85198a08190818031) = box17503_4_gram446_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a251a980218051a85198a08190818031 box17503_4_gram446_run0_eq (box17503_4_gram446_run8_eq)

def box17503_4_gram446 : Tree 11 := .close 12 0x927697a192a172a1a251a980218051a85198a08190818031
private theorem box17503_4_gram446_checked : box17503_4_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram446_run (by decide +kernel)

private def box17503_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram445_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a851987183954387a175a154a193814381))).map Grid.toRows)
private def box17503_4_gram447_run0 : Option (Grid 11) := box17503_4_gram447_run0Rows.map Grid.ofRows
private theorem box17503_4_gram447_run0_eq : (box17503_4_gram445_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a851987183954387a175a154a193814381)) = box17503_4_gram447_run0 := by decide +kernel

private def box17503_4_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram447_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a8))).map Grid.toRows)
private def box17503_4_gram447_run8 : Option (Grid 11) := box17503_4_gram447_run8Rows.map Grid.ofRows
private theorem box17503_4_gram447_run8_eq : (box17503_4_gram447_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a8)) = box17503_4_gram447_run8 := by decide +kernel

private def box17503_4_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram447_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_4_gram447_run16 : Option (Grid 11) := box17503_4_gram447_run16Rows.map Grid.ofRows
private theorem box17503_4_gram447_run16_eq : (box17503_4_gram447_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_4_gram447_run16 := by decide +kernel

private theorem box17503_4_gram447_run : box17503_4_gram445_right.bind (run row17503Orientation.signs 19 0x312032a921a9927697a19381a3717251a94191a851a851987183954387a175a154a193814381) = box17503_4_gram447_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a9927697a19381a3717251a94191a851a851987183954387a175a154a193814381 box17503_4_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a9927697a19381a3717251a94191a851a8 box17503_4_gram447_run8_eq (box17503_4_gram447_run16_eq))

def box17503_4_gram447 : Tree 11 := .close 19 0x312032a921a9927697a19381a3717251a94191a851a851987183954387a175a154a193814381
private theorem box17503_4_gram447_checked : box17503_4_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram447_run (by decide +kernel)

def box17503_4_gram445 : Tree 11 := .split 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a8a385938153a891a851a8 1 8 (134340177725078) box17503_4_gram446 box17503_4_gram447
private theorem box17503_4_gram445_checked : box17503_4_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram443_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram445_run box17503_4_gram445_left_eq box17503_4_gram445_right_eq box17503_4_gram446_checked box17503_4_gram447_checked

def box17503_4_gram443 : Tree 11 := .split 15 0xa371718387a171a474a14381903175a891a891a451a47483718387a184a1 8 10 (-157919275764190) box17503_4_gram444 box17503_4_gram445
private theorem box17503_4_gram443_checked : box17503_4_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram435_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram443_run box17503_4_gram443_left_eq box17503_4_gram443_right_eq box17503_4_gram444_checked box17503_4_gram445_checked

def box17503_4_gram435 : Tree 11 := .split 5 0x4381903191a884a19381 1 10 (106655564436005) box17503_4_gram436 box17503_4_gram443
private theorem box17503_4_gram435_checked : box17503_4_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram433_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram435_run box17503_4_gram435_left_eq box17503_4_gram435_right_eq box17503_4_gram436_checked box17503_4_gram443_checked

def box17503_4_gram433 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram434 box17503_4_gram435
private theorem box17503_4_gram433_checked : box17503_4_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram427_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram433_run box17503_4_gram433_left_eq box17503_4_gram433_right_eq box17503_4_gram434_checked box17503_4_gram435_checked

def box17503_4_gram427 : Tree 11 := .split 0 0x0 8 10 (-170735203596236) box17503_4_gram428 box17503_4_gram433
private theorem box17503_4_gram427_checked : box17503_4_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram426_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram427_run box17503_4_gram427_left_eq box17503_4_gram427_right_eq box17503_4_gram428_checked box17503_4_gram433_checked

private def box17503_4_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram426_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_4_gram448_run0 : Option (Grid 11) := box17503_4_gram448_run0Rows.map Grid.ofRows
private theorem box17503_4_gram448_run0_eq : (box17503_4_gram426_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_4_gram448_run0 := by decide +kernel

private theorem box17503_4_gram448_run : box17503_4_gram426_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_4_gram448_run0 :=
  box17503_4_gram448_run0_eq

private def box17503_4_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram448_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram448_left : Option (Grid 11) := box17503_4_gram448_leftRows.map Grid.ofRows
private theorem box17503_4_gram448_left_eq : splitChild? row17503Orientation.signs box17503_4_gram448_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram448_left := by decide +kernel

private def box17503_4_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram448_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram448_right : Option (Grid 11) := box17503_4_gram448_rightRows.map Grid.ofRows
private theorem box17503_4_gram448_right_eq : splitChild? row17503Orientation.signs box17503_4_gram448_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram448_right := by decide +kernel

private def box17503_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram448_left.bind (run row17503Orientation.signs 8 0x6194903184a964a961a9a94191a8718387a1))).map Grid.toRows)
private def box17503_4_gram449_run0 : Option (Grid 11) := box17503_4_gram449_run0Rows.map Grid.ofRows
private theorem box17503_4_gram449_run0_eq : (box17503_4_gram448_left.bind (run row17503Orientation.signs 8 0x6194903184a964a961a9a94191a8718387a1)) = box17503_4_gram449_run0 := by decide +kernel

private def box17503_4_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram449_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_4_gram449_run8 : Option (Grid 11) := box17503_4_gram449_run8Rows.map Grid.ofRows
private theorem box17503_4_gram449_run8_eq : (box17503_4_gram449_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_4_gram449_run8 := by decide +kernel

private theorem box17503_4_gram449_run : box17503_4_gram448_left.bind (run row17503Orientation.signs 9 0x6194903184a964a961a9a94191a8718387a1) = box17503_4_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6194903184a964a961a9a94191a8718387a1 box17503_4_gram449_run0_eq (box17503_4_gram449_run8_eq)

private def box17503_4_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram449_run8 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram449_left : Option (Grid 11) := box17503_4_gram449_leftRows.map Grid.ofRows
private theorem box17503_4_gram449_left_eq : splitChild? row17503Orientation.signs box17503_4_gram449_run8 0 0 1 8 (121934801418028) false = box17503_4_gram449_left := by decide +kernel

private def box17503_4_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram449_run8 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram449_right : Option (Grid 11) := box17503_4_gram449_rightRows.map Grid.ofRows
private theorem box17503_4_gram449_right_eq : splitChild? row17503Orientation.signs box17503_4_gram449_run8 0 0 1 8 (121934801418028) true = box17503_4_gram449_right := by decide +kernel

private def box17503_4_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram449_left.bind (run row17503Orientation.signs 8 0x829192414280218082408420429692a1428142a064802180a09884a1a0819081408186718031))).map Grid.toRows)
private def box17503_4_gram450_run0 : Option (Grid 11) := box17503_4_gram450_run0Rows.map Grid.ofRows
private theorem box17503_4_gram450_run0_eq : (box17503_4_gram449_left.bind (run row17503Orientation.signs 8 0x829192414280218082408420429692a1428142a064802180a09884a1a0819081408186718031)) = box17503_4_gram450_run0 := by decide +kernel

private def box17503_4_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram450_run0.bind (run row17503Orientation.signs 8 0x829192414280218082408420429692a1428142a06480))).map Grid.toRows)
private def box17503_4_gram450_run8 : Option (Grid 11) := box17503_4_gram450_run8Rows.map Grid.ofRows
private theorem box17503_4_gram450_run8_eq : (box17503_4_gram450_run0.bind (run row17503Orientation.signs 8 0x829192414280218082408420429692a1428142a06480)) = box17503_4_gram450_run8 := by decide +kernel

private def box17503_4_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram450_run8.bind (run row17503Orientation.signs 3 0x829192414280))).map Grid.toRows)
private def box17503_4_gram450_run16 : Option (Grid 11) := box17503_4_gram450_run16Rows.map Grid.ofRows
private theorem box17503_4_gram450_run16_eq : (box17503_4_gram450_run8.bind (run row17503Orientation.signs 3 0x829192414280)) = box17503_4_gram450_run16 := by decide +kernel

private theorem box17503_4_gram450_run : box17503_4_gram449_left.bind (run row17503Orientation.signs 19 0x829192414280218082408420429692a1428142a064802180a09884a1a0819081408186718031) = box17503_4_gram450_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x829192414280218082408420429692a1428142a064802180a09884a1a0819081408186718031 box17503_4_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x829192414280218082408420429692a1428142a06480 box17503_4_gram450_run8_eq (box17503_4_gram450_run16_eq))

def box17503_4_gram450 : Tree 11 := .close 19 0x829192414280218082408420429692a1428142a064802180a09884a1a0819081408186718031
private theorem box17503_4_gram450_checked : box17503_4_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram449_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram450_run (by decide +kernel)

private def box17503_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram449_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_4_gram451_run0 : Option (Grid 11) := box17503_4_gram451_run0Rows.map Grid.ofRows
private theorem box17503_4_gram451_run0_eq : (box17503_4_gram449_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_4_gram451_run0 := by decide +kernel

private theorem box17503_4_gram451_run : box17503_4_gram449_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_4_gram451_run0 :=
  box17503_4_gram451_run0_eq

def box17503_4_gram451 : Tree 11 := .close 1 0x91a8
private theorem box17503_4_gram451_checked : box17503_4_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram451_run (by decide +kernel)

def box17503_4_gram449 : Tree 11 := .split 9 0x6194903184a964a961a9a94191a8718387a1 1 8 (121934801418028) box17503_4_gram450 box17503_4_gram451
private theorem box17503_4_gram449_checked : box17503_4_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram448_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram449_run box17503_4_gram449_left_eq box17503_4_gram449_right_eq box17503_4_gram450_checked box17503_4_gram451_checked

private def box17503_4_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram448_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_4_gram452_run0 : Option (Grid 11) := box17503_4_gram452_run0Rows.map Grid.ofRows
private theorem box17503_4_gram452_run0_eq : (box17503_4_gram448_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_4_gram452_run0 := by decide +kernel

private theorem box17503_4_gram452_run : box17503_4_gram448_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_4_gram452_run0 :=
  box17503_4_gram452_run0_eq

private def box17503_4_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram452_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram452_left : Option (Grid 11) := box17503_4_gram452_leftRows.map Grid.ofRows
private theorem box17503_4_gram452_left_eq : splitChild? row17503Orientation.signs box17503_4_gram452_run0 0 0 1 8 (121934801418028) false = box17503_4_gram452_left := by decide +kernel

private def box17503_4_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram452_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram452_right : Option (Grid 11) := box17503_4_gram452_rightRows.map Grid.ofRows
private theorem box17503_4_gram452_right_eq : splitChild? row17503Orientation.signs box17503_4_gram452_run0 0 0 1 8 (121934801418028) true = box17503_4_gram452_right := by decide +kernel

private def box17503_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram452_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806120a285869292a18231218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_4_gram453_run0 : Option (Grid 11) := box17503_4_gram453_run0Rows.map Grid.ofRows
private theorem box17503_4_gram453_run0_eq : (box17503_4_gram452_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806120a285869292a18231218082a5a28582313210218084a1a98140818031)) = box17503_4_gram453_run0 := by decide +kernel

private def box17503_4_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram453_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806120a285869292a18231218082a5))).map Grid.toRows)
private def box17503_4_gram453_run8 : Option (Grid 11) := box17503_4_gram453_run8Rows.map Grid.ofRows
private theorem box17503_4_gram453_run8_eq : (box17503_4_gram453_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806120a285869292a18231218082a5)) = box17503_4_gram453_run8 := by decide +kernel

private def box17503_4_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram453_run8.bind (run row17503Orientation.signs 4 0x2176619491a272a1))).map Grid.toRows)
private def box17503_4_gram453_run16 : Option (Grid 11) := box17503_4_gram453_run16Rows.map Grid.ofRows
private theorem box17503_4_gram453_run16_eq : (box17503_4_gram453_run8.bind (run row17503Orientation.signs 4 0x2176619491a272a1)) = box17503_4_gram453_run16 := by decide +kernel

private theorem box17503_4_gram453_run : box17503_4_gram452_left.bind (run row17503Orientation.signs 20 0x2176619491a272a164806120a285869292a18231218082a5a28582313210218084a1a98140818031) = box17503_4_gram453_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x2176619491a272a164806120a285869292a18231218082a5a28582313210218084a1a98140818031 box17503_4_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a272a164806120a285869292a18231218082a5 box17503_4_gram453_run8_eq (box17503_4_gram453_run16_eq))

def box17503_4_gram453 : Tree 11 := .close 20 0x2176619491a272a164806120a285869292a18231218082a5a28582313210218084a1a98140818031
private theorem box17503_4_gram453_checked : box17503_4_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram453_run (by decide +kernel)

private def box17503_4_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram452_right.bind (run row17503Orientation.signs 8 0x519895a353a89381a371a94175a891a8718387a1))).map Grid.toRows)
private def box17503_4_gram454_run0 : Option (Grid 11) := box17503_4_gram454_run0Rows.map Grid.ofRows
private theorem box17503_4_gram454_run0_eq : (box17503_4_gram452_right.bind (run row17503Orientation.signs 8 0x519895a353a89381a371a94175a891a8718387a1)) = box17503_4_gram454_run0 := by decide +kernel

private def box17503_4_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram454_run0.bind (run row17503Orientation.signs 2 0x519895a3))).map Grid.toRows)
private def box17503_4_gram454_run8 : Option (Grid 11) := box17503_4_gram454_run8Rows.map Grid.ofRows
private theorem box17503_4_gram454_run8_eq : (box17503_4_gram454_run0.bind (run row17503Orientation.signs 2 0x519895a3)) = box17503_4_gram454_run8 := by decide +kernel

private theorem box17503_4_gram454_run : box17503_4_gram452_right.bind (run row17503Orientation.signs 10 0x519895a353a89381a371a94175a891a8718387a1) = box17503_4_gram454_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x519895a353a89381a371a94175a891a8718387a1 box17503_4_gram454_run0_eq (box17503_4_gram454_run8_eq)

private def box17503_4_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram454_run8 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram454_left : Option (Grid 11) := box17503_4_gram454_leftRows.map Grid.ofRows
private theorem box17503_4_gram454_left_eq : splitChild? row17503Orientation.signs box17503_4_gram454_run8 0 0 1 10 (132287420100097) false = box17503_4_gram454_left := by decide +kernel

private def box17503_4_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram454_run8 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram454_right : Option (Grid 11) := box17503_4_gram454_rightRows.map Grid.ofRows
private theorem box17503_4_gram454_right_eq : splitChild? row17503Orientation.signs box17503_4_gram454_run8 0 0 1 10 (132287420100097) true = box17503_4_gram454_right := by decide +kernel

private def box17503_4_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram454_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a27172515198729695a397a175a192a1a941))).map Grid.toRows)
private def box17503_4_gram455_run0 : Option (Grid 11) := box17503_4_gram455_run0Rows.map Grid.ofRows
private theorem box17503_4_gram455_run0_eq : (box17503_4_gram454_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a27172515198729695a397a175a192a1a941)) = box17503_4_gram455_run0 := by decide +kernel

private def box17503_4_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram455_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a271))).map Grid.toRows)
private def box17503_4_gram455_run8 : Option (Grid 11) := box17503_4_gram455_run8Rows.map Grid.ofRows
private theorem box17503_4_gram455_run8_eq : (box17503_4_gram455_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a271)) = box17503_4_gram455_run8 := by decide +kernel

private theorem box17503_4_gram455_run : box17503_4_gram454_left.bind (run row17503Orientation.signs 13 0x312032a921a99276a27172515198729695a397a175a192a1a941) = box17503_4_gram455_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a27172515198729695a397a175a192a1a941 box17503_4_gram455_run0_eq (box17503_4_gram455_run8_eq)

def box17503_4_gram455 : Tree 11 := .close 13 0x312032a921a99276a27172515198729695a397a175a192a1a941
private theorem box17503_4_gram455_checked : box17503_4_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram455_run (by decide +kernel)

private def box17503_4_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram454_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371a941))).map Grid.toRows)
private def box17503_4_gram456_run0 : Option (Grid 11) := box17503_4_gram456_run0Rows.map Grid.ofRows
private theorem box17503_4_gram456_run0_eq : (box17503_4_gram454_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371a941)) = box17503_4_gram456_run0 := by decide +kernel

private def box17503_4_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram456_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8))).map Grid.toRows)
private def box17503_4_gram456_run8 : Option (Grid 11) := box17503_4_gram456_run8Rows.map Grid.ofRows
private theorem box17503_4_gram456_run8_eq : (box17503_4_gram456_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8)) = box17503_4_gram456_run8 := by decide +kernel

private def box17503_4_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram456_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_4_gram456_run16 : Option (Grid 11) := box17503_4_gram456_run16Rows.map Grid.ofRows
private theorem box17503_4_gram456_run16_eq : (box17503_4_gram456_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_4_gram456_run16 := by decide +kernel

private theorem box17503_4_gram456_run : box17503_4_gram454_right.bind (run row17503Orientation.signs 17 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371a941) = box17503_4_gram456_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371a941 box17503_4_gram456_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a193817251a94191a8 box17503_4_gram456_run8_eq (box17503_4_gram456_run16_eq))

def box17503_4_gram456 : Tree 11 := .close 17 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371a941
private theorem box17503_4_gram456_checked : box17503_4_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram456_run (by decide +kernel)

def box17503_4_gram454 : Tree 11 := .split 10 0x519895a353a89381a371a94175a891a8718387a1 1 10 (132287420100097) box17503_4_gram455 box17503_4_gram456
private theorem box17503_4_gram454_checked : box17503_4_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram454_run box17503_4_gram454_left_eq box17503_4_gram454_right_eq box17503_4_gram455_checked box17503_4_gram456_checked

def box17503_4_gram452 : Tree 11 := .split 1 0x91a8 1 8 (121934801418028) box17503_4_gram453 box17503_4_gram454
private theorem box17503_4_gram452_checked : box17503_4_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram448_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram452_run box17503_4_gram452_left_eq box17503_4_gram452_right_eq box17503_4_gram453_checked box17503_4_gram454_checked

def box17503_4_gram448 : Tree 11 := .split 1 0x91a4 8 10 (-170735203596236) box17503_4_gram449 box17503_4_gram452
private theorem box17503_4_gram448_checked : box17503_4_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram448_run box17503_4_gram448_left_eq box17503_4_gram448_right_eq box17503_4_gram449_checked box17503_4_gram452_checked

def box17503_4_gram426 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram427 box17503_4_gram448
private theorem box17503_4_gram426_checked : box17503_4_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram425_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram426_run box17503_4_gram426_left_eq box17503_4_gram426_right_eq box17503_4_gram427_checked box17503_4_gram448_checked

private def box17503_4_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram425_right.bind (run row17503Orientation.signs 2 0x91a88431))).map Grid.toRows)
private def box17503_4_gram457_run0 : Option (Grid 11) := box17503_4_gram457_run0Rows.map Grid.ofRows
private theorem box17503_4_gram457_run0_eq : (box17503_4_gram425_right.bind (run row17503Orientation.signs 2 0x91a88431)) = box17503_4_gram457_run0 := by decide +kernel

private theorem box17503_4_gram457_run : box17503_4_gram425_right.bind (run row17503Orientation.signs 2 0x91a88431) = box17503_4_gram457_run0 :=
  box17503_4_gram457_run0_eq

private def box17503_4_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram457_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram457_left : Option (Grid 11) := box17503_4_gram457_leftRows.map Grid.ofRows
private theorem box17503_4_gram457_left_eq : splitChild? row17503Orientation.signs box17503_4_gram457_run0 0 0 1 10 (119471492268051) false = box17503_4_gram457_left := by decide +kernel

private def box17503_4_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram457_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram457_right : Option (Grid 11) := box17503_4_gram457_rightRows.map Grid.ofRows
private theorem box17503_4_gram457_right_eq : splitChild? row17503Orientation.signs box17503_4_gram457_run0 0 0 1 10 (119471492268051) true = box17503_4_gram457_right := by decide +kernel

private theorem box17503_4_gram458_run : box17503_4_gram457_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram457_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram457_left

private def box17503_4_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram457_left 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram458_left : Option (Grid 11) := box17503_4_gram458_leftRows.map Grid.ofRows
private theorem box17503_4_gram458_left_eq : splitChild? row17503Orientation.signs box17503_4_gram457_left 0 0 8 10 (-170735203596236) false = box17503_4_gram458_left := by decide +kernel

private def box17503_4_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram457_left 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram458_right : Option (Grid 11) := box17503_4_gram458_rightRows.map Grid.ofRows
private theorem box17503_4_gram458_right_eq : splitChild? row17503Orientation.signs box17503_4_gram457_left 0 0 8 10 (-170735203596236) true = box17503_4_gram458_right := by decide +kernel

private def box17503_4_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram458_left.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a9419341a21081a953a891a851a8a981a081))).map Grid.toRows)
private def box17503_4_gram459_run0 : Option (Grid 11) := box17503_4_gram459_run0Rows.map Grid.ofRows
private theorem box17503_4_gram459_run0_eq : (box17503_4_gram458_left.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a9419341a21081a953a891a851a8a981a081)) = box17503_4_gram459_run0 := by decide +kernel

private def box17503_4_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram459_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a941))).map Grid.toRows)
private def box17503_4_gram459_run8 : Option (Grid 11) := box17503_4_gram459_run8Rows.map Grid.ofRows
private theorem box17503_4_gram459_run8_eq : (box17503_4_gram459_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a941)) = box17503_4_gram459_run8 := by decide +kernel

private def box17503_4_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram459_run8.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a1))).map Grid.toRows)
private def box17503_4_gram459_run16 : Option (Grid 11) := box17503_4_gram459_run16Rows.map Grid.ofRows
private theorem box17503_4_gram459_run16_eq : (box17503_4_gram459_run8.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a1)) = box17503_4_gram459_run16 := by decide +kernel

private def box17503_4_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram459_run16.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a697))).map Grid.toRows)
private def box17503_4_gram459_run24 : Option (Grid 11) := box17503_4_gram459_run24Rows.map Grid.ofRows
private theorem box17503_4_gram459_run24_eq : (box17503_4_gram459_run16.bind (run row17503Orientation.signs 8 0x72617251213061a975a851a85198a697)) = box17503_4_gram459_run24 := by decide +kernel

private theorem box17503_4_gram459_run : box17503_4_gram458_left.bind (run row17503Orientation.signs 32 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a9419341a21081a953a891a851a8a981a081) = box17503_4_gram459_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a9419341a21081a953a891a851a8a981a081 box17503_4_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a941 box17503_4_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a1 box17503_4_gram459_run16_eq (box17503_4_gram459_run24_eq)))

def box17503_4_gram459 : Tree 11 := .close 32 0x72617251213061a975a851a85198a69732a5a194a384538495a354a3718397a187a154a1a8918491a39143919381a9419341a21081a953a891a851a8a981a081
private theorem box17503_4_gram459_checked : box17503_4_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram458_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram459_run (by decide +kernel)

private def box17503_4_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram458_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_4_gram460_run0 : Option (Grid 11) := box17503_4_gram460_run0Rows.map Grid.ofRows
private theorem box17503_4_gram460_run0_eq : (box17503_4_gram458_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_4_gram460_run0 := by decide +kernel

private theorem box17503_4_gram460_run : box17503_4_gram458_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_4_gram460_run0 :=
  box17503_4_gram460_run0_eq

private def box17503_4_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram460_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram460_left : Option (Grid 11) := box17503_4_gram460_leftRows.map Grid.ofRows
private theorem box17503_4_gram460_left_eq : splitChild? row17503Orientation.signs box17503_4_gram460_run0 0 0 1 8 (171556306646228) false = box17503_4_gram460_left := by decide +kernel

private def box17503_4_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram460_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram460_right : Option (Grid 11) := box17503_4_gram460_rightRows.map Grid.ofRows
private theorem box17503_4_gram460_right_eq : splitChild? row17503Orientation.signs box17503_4_gram460_run0 0 0 1 8 (171556306646228) true = box17503_4_gram460_right := by decide +kernel

private def box17503_4_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram460_left.bind (run row17503Orientation.signs 6 0x7483438187a184a1a0818031))).map Grid.toRows)
private def box17503_4_gram461_run0 : Option (Grid 11) := box17503_4_gram461_run0Rows.map Grid.ofRows
private theorem box17503_4_gram461_run0_eq : (box17503_4_gram460_left.bind (run row17503Orientation.signs 6 0x7483438187a184a1a0818031)) = box17503_4_gram461_run0 := by decide +kernel

private theorem box17503_4_gram461_run : box17503_4_gram460_left.bind (run row17503Orientation.signs 6 0x7483438187a184a1a0818031) = box17503_4_gram461_run0 :=
  box17503_4_gram461_run0_eq

private def box17503_4_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram461_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram461_left : Option (Grid 11) := box17503_4_gram461_leftRows.map Grid.ofRows
private theorem box17503_4_gram461_left_eq : splitChild? row17503Orientation.signs box17503_4_gram461_run0 0 0 1 10 (106655564436005) false = box17503_4_gram461_left := by decide +kernel

private def box17503_4_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram461_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram461_right : Option (Grid 11) := box17503_4_gram461_rightRows.map Grid.ofRows
private theorem box17503_4_gram461_right_eq : splitChild? row17503Orientation.signs box17503_4_gram461_run0 0 0 1 10 (106655564436005) true = box17503_4_gram461_right := by decide +kernel

private def box17503_4_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram461_left.bind (run row17503Orientation.signs 8 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081a37151a871a484a174a190a140a1a941))).map Grid.toRows)
private def box17503_4_gram462_run0 : Option (Grid 11) := box17503_4_gram462_run0Rows.map Grid.ofRows
private theorem box17503_4_gram462_run0_eq : (box17503_4_gram461_left.bind (run row17503Orientation.signs 8 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081a37151a871a484a174a190a140a1a941)) = box17503_4_gram462_run0 := by decide +kernel

private def box17503_4_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram462_run0.bind (run row17503Orientation.signs 8 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081))).map Grid.toRows)
private def box17503_4_gram462_run8 : Option (Grid 11) := box17503_4_gram462_run8Rows.map Grid.ofRows
private theorem box17503_4_gram462_run8_eq : (box17503_4_gram462_run0.bind (run row17503Orientation.signs 8 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081)) = box17503_4_gram462_run8 := by decide +kernel

private def box17503_4_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram462_run8.bind (run row17503Orientation.signs 7 0x53a86194a67464a7a38574a1a371))).map Grid.toRows)
private def box17503_4_gram462_run16 : Option (Grid 11) := box17503_4_gram462_run16Rows.map Grid.ofRows
private theorem box17503_4_gram462_run16_eq : (box17503_4_gram462_run8.bind (run row17503Orientation.signs 7 0x53a86194a67464a7a38574a1a371)) = box17503_4_gram462_run16 := by decide +kernel

private theorem box17503_4_gram462_run : box17503_4_gram461_left.bind (run row17503Orientation.signs 23 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081a37151a871a484a174a190a140a1a941) = box17503_4_gram462_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081a37151a871a484a174a190a140a1a941 box17503_4_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081 box17503_4_gram462_run8_eq (box17503_4_gram462_run16_eq))

private def box17503_4_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram462_run16 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram462_left : Option (Grid 11) := box17503_4_gram462_leftRows.map Grid.ofRows
private theorem box17503_4_gram462_left_eq : splitChild? row17503Orientation.signs box17503_4_gram462_run16 0 0 8 10 (-157919275764190) false = box17503_4_gram462_left := by decide +kernel

private def box17503_4_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram462_run16 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram462_right : Option (Grid 11) := box17503_4_gram462_rightRows.map Grid.ofRows
private theorem box17503_4_gram462_right_eq : splitChild? row17503Orientation.signs box17503_4_gram462_run16 0 0 8 10 (-157919275764190) true = box17503_4_gram462_right := by decide +kernel

private def box17503_4_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram462_left.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a851a850a87183504387a184a140a1a081))).map Grid.toRows)
private def box17503_4_gram463_run0 : Option (Grid 11) := box17503_4_gram463_run0Rows.map Grid.ofRows
private theorem box17503_4_gram463_run0_eq : (box17503_4_gram462_left.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a851a850a87183504387a184a140a1a081)) = box17503_4_gram463_run0 := by decide +kernel

private def box17503_4_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram463_run0.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a8))).map Grid.toRows)
private def box17503_4_gram463_run8 : Option (Grid 11) := box17503_4_gram463_run8Rows.map Grid.ofRows
private theorem box17503_4_gram463_run8_eq : (box17503_4_gram463_run0.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a8)) = box17503_4_gram463_run8 := by decide +kernel

private def box17503_4_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram463_run8.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a19381))).map Grid.toRows)
private def box17503_4_gram463_run16 : Option (Grid 11) := box17503_4_gram463_run16Rows.map Grid.ofRows
private theorem box17503_4_gram463_run16_eq : (box17503_4_gram463_run8.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a19381)) = box17503_4_gram463_run16 := by decide +kernel

private def box17503_4_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram463_run16.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a04140316120))).map Grid.toRows)
private def box17503_4_gram463_run24 : Option (Grid 11) := box17503_4_gram463_run24Rows.map Grid.ofRows
private theorem box17503_4_gram463_run24_eq : (box17503_4_gram463_run16.bind (run row17503Orientation.signs 8 0x4053506254a160a1a6716571a04140316120)) = box17503_4_gram463_run24 := by decide +kernel

private def box17503_4_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram463_run24.bind (run row17503Orientation.signs 1 0x4053))).map Grid.toRows)
private def box17503_4_gram463_run32 : Option (Grid 11) := box17503_4_gram463_run32Rows.map Grid.ofRows
private theorem box17503_4_gram463_run32_eq : (box17503_4_gram463_run24.bind (run row17503Orientation.signs 1 0x4053)) = box17503_4_gram463_run32 := by decide +kernel

private theorem box17503_4_gram463_run : box17503_4_gram462_left.bind (run row17503Orientation.signs 33 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a851a850a87183504387a184a140a1a081) = box17503_4_gram463_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a851a850a87183504387a184a140a1a081 box17503_4_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a8 box17503_4_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a19381 box17503_4_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4053506254a160a1a6716571a04140316120 box17503_4_gram463_run24_eq (box17503_4_gram463_run32_eq))))

def box17503_4_gram463 : Tree 11 := .close 33 0x4053506254a160a1a6716571a0414031612061a953a85198a3859543605254a193814381a6716571a94121a061a975a891a851a850a87183504387a184a140a1a081
private theorem box17503_4_gram463_checked : box17503_4_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram462_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram463_run (by decide +kernel)

private def box17503_4_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram462_right.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198a385954354a19381a94153a891a851a8))).map Grid.toRows)
private def box17503_4_gram464_run0 : Option (Grid 11) := box17503_4_gram464_run0Rows.map Grid.ofRows
private theorem box17503_4_gram464_run0_eq : (box17503_4_gram462_right.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198a385954354a19381a94153a891a851a8)) = box17503_4_gram464_run0 := by decide +kernel

private def box17503_4_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram464_run0.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198))).map Grid.toRows)
private def box17503_4_gram464_run8 : Option (Grid 11) := box17503_4_gram464_run8Rows.map Grid.ofRows
private theorem box17503_4_gram464_run8_eq : (box17503_4_gram464_run0.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198)) = box17503_4_gram464_run8 := by decide +kernel

private def box17503_4_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram464_run8.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1))).map Grid.toRows)
private def box17503_4_gram464_run16 : Option (Grid 11) := box17503_4_gram464_run16Rows.map Grid.ofRows
private theorem box17503_4_gram464_run16_eq : (box17503_4_gram464_run8.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1)) = box17503_4_gram464_run16 := by decide +kernel

private def box17503_4_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram464_run16.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a16571))).map Grid.toRows)
private def box17503_4_gram464_run24 : Option (Grid 11) := box17503_4_gram464_run24Rows.map Grid.ofRows
private theorem box17503_4_gram464_run24_eq : (box17503_4_gram464_run16.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a16571)) = box17503_4_gram464_run24 := by decide +kernel

private def box17503_4_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram464_run24.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a67165716480))).map Grid.toRows)
private def box17503_4_gram464_run32 : Option (Grid 11) := box17503_4_gram464_run32Rows.map Grid.ofRows
private theorem box17503_4_gram464_run32_eq : (box17503_4_gram464_run24.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a096619495439062605275a154a1a67165716480)) = box17503_4_gram464_run32 := by decide +kernel

private def box17503_4_gram464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram464_run32.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a0966194))).map Grid.toRows)
private def box17503_4_gram464_run40 : Option (Grid 11) := box17503_4_gram464_run40Rows.map Grid.ofRows
private theorem box17503_4_gram464_run40_eq : (box17503_4_gram464_run32.bind (run row17503Orientation.signs 8 0x7261725121a06120a2105198a0966194)) = box17503_4_gram464_run40 := by decide +kernel

private theorem box17503_4_gram464_run : box17503_4_gram462_right.bind (run row17503Orientation.signs 48 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198a385954354a19381a94153a891a851a8) = box17503_4_gram464_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198a385954354a19381a94153a891a851a8 box17503_4_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198 box17503_4_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1 box17503_4_gram464_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a16571 box17503_4_gram464_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x7261725121a06120a2105198a096619495439062605275a154a1a67165716480 box17503_4_gram464_run32_eq (box17503_4_gram464_run40_eq)))))

def box17503_4_gram464 : Tree 11 := .close 48 0x7261725121a06120a2105198a096619495439062605275a154a1a671657164805198619495435043605275a154a1657164806120519895435043605275a154a1657151989543504375a154a153a85198a385954354a19381a94153a891a851a8
private theorem box17503_4_gram464_checked : box17503_4_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram462_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram464_run (by decide +kernel)

def box17503_4_gram462 : Tree 11 := .split 23 0x53a86194a67464a7a38574a1a371a041403153a8718387a154a143819081a37151a871a484a174a190a140a1a941 8 10 (-157919275764190) box17503_4_gram463 box17503_4_gram464
private theorem box17503_4_gram462_checked : box17503_4_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram461_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram462_run box17503_4_gram462_left_eq box17503_4_gram462_right_eq box17503_4_gram463_checked box17503_4_gram464_checked

private def box17503_4_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram461_right.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4718387a184a174a140a1a381a081a941))).map Grid.toRows)
private def box17503_4_gram465_run0 : Option (Grid 11) := box17503_4_gram465_run0Rows.map Grid.ofRows
private theorem box17503_4_gram465_run0_eq : (box17503_4_gram461_right.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4718387a184a174a140a1a381a081a941)) = box17503_4_gram465_run0 := by decide +kernel

private def box17503_4_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram465_run0.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4))).map Grid.toRows)
private def box17503_4_gram465_run8 : Option (Grid 11) := box17503_4_gram465_run8Rows.map Grid.ofRows
private theorem box17503_4_gram465_run8_eq : (box17503_4_gram465_run0.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4)) = box17503_4_gram465_run8 := by decide +kernel

private def box17503_4_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram465_run8.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371))).map Grid.toRows)
private def box17503_4_gram465_run16 : Option (Grid 11) := box17503_4_gram465_run16Rows.map Grid.ofRows
private theorem box17503_4_gram465_run16_eq : (box17503_4_gram465_run8.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371)) = box17503_4_gram465_run16 := by decide +kernel

private def box17503_4_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram465_run16.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a9))).map Grid.toRows)
private def box17503_4_gram465_run24 : Option (Grid 11) := box17503_4_gram465_run24Rows.map Grid.ofRows
private theorem box17503_4_gram465_run24_eq : (box17503_4_gram465_run16.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a961a9508475a154a1a671403161a9)) = box17503_4_gram465_run24 := by decide +kernel

private def box17503_4_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram465_run24.bind (run row17503Orientation.signs 6 0x907660847063605286716571))).map Grid.toRows)
private def box17503_4_gram465_run32 : Option (Grid 11) := box17503_4_gram465_run32Rows.map Grid.ofRows
private theorem box17503_4_gram465_run32_eq : (box17503_4_gram465_run24.bind (run row17503Orientation.signs 6 0x907660847063605286716571)) = box17503_4_gram465_run32 := by decide +kernel

private theorem box17503_4_gram465_run : box17503_4_gram461_right.bind (run row17503Orientation.signs 38 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4718387a184a174a140a1a381a081a941) = box17503_4_gram465_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4718387a184a174a140a1a381a081a941 box17503_4_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4 box17503_4_gram465_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371 box17503_4_gram465_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x90766084706360528671657163a961a9508475a154a1a671403161a9 box17503_4_gram465_run24_eq (box17503_4_gram465_run32_eq))))

def box17503_4_gram465 : Tree 11 := .close 38 0x90766084706360528671657163a961a9508475a154a1a671403161a95198a697619495a397a193819081a371a941903164a953a891a851a891a471a4718387a184a174a140a1a381a081a941
private theorem box17503_4_gram465_checked : box17503_4_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram461_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram465_run (by decide +kernel)

def box17503_4_gram461 : Tree 11 := .split 6 0x7483438187a184a1a0818031 1 10 (106655564436005) box17503_4_gram462 box17503_4_gram465
private theorem box17503_4_gram461_checked : box17503_4_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram461_run box17503_4_gram461_left_eq box17503_4_gram461_right_eq box17503_4_gram462_checked box17503_4_gram465_checked

private def box17503_4_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram460_right.bind (run row17503Orientation.signs 8 0x83212130321032a882a5a384438121a0a310a21084a1a0818431))).map Grid.toRows)
private def box17503_4_gram466_run0 : Option (Grid 11) := box17503_4_gram466_run0Rows.map Grid.ofRows
private theorem box17503_4_gram466_run0_eq : (box17503_4_gram460_right.bind (run row17503Orientation.signs 8 0x83212130321032a882a5a384438121a0a310a21084a1a0818431)) = box17503_4_gram466_run0 := by decide +kernel

private def box17503_4_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram466_run0.bind (run row17503Orientation.signs 5 0x83212130321032a882a5))).map Grid.toRows)
private def box17503_4_gram466_run8 : Option (Grid 11) := box17503_4_gram466_run8Rows.map Grid.ofRows
private theorem box17503_4_gram466_run8_eq : (box17503_4_gram466_run0.bind (run row17503Orientation.signs 5 0x83212130321032a882a5)) = box17503_4_gram466_run8 := by decide +kernel

private theorem box17503_4_gram466_run : box17503_4_gram460_right.bind (run row17503Orientation.signs 13 0x83212130321032a882a5a384438121a0a310a21084a1a0818431) = box17503_4_gram466_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x83212130321032a882a5a384438121a0a310a21084a1a0818431 box17503_4_gram466_run0_eq (box17503_4_gram466_run8_eq)

def box17503_4_gram466 : Tree 11 := .close 13 0x83212130321032a882a5a384438121a0a310a21084a1a0818431
private theorem box17503_4_gram466_checked : box17503_4_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram460_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram466_run (by decide +kernel)

def box17503_4_gram460 : Tree 11 := .split 2 0x903191a8 1 8 (171556306646228) box17503_4_gram461 box17503_4_gram466
private theorem box17503_4_gram460_checked : box17503_4_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram458_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram460_run box17503_4_gram460_left_eq box17503_4_gram460_right_eq box17503_4_gram461_checked box17503_4_gram466_checked

def box17503_4_gram458 : Tree 11 := .split 0 0x0 8 10 (-170735203596236) box17503_4_gram459 box17503_4_gram460
private theorem box17503_4_gram458_checked : box17503_4_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram457_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram458_run box17503_4_gram458_left_eq box17503_4_gram458_right_eq box17503_4_gram459_checked box17503_4_gram460_checked

private def box17503_4_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram457_right.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a39143919381a94181a953a891a891a4a371a941))).map Grid.toRows)
private def box17503_4_gram467_run0 : Option (Grid 11) := box17503_4_gram467_run0Rows.map Grid.ofRows
private theorem box17503_4_gram467_run0_eq : (box17503_4_gram457_right.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a39143919381a94181a953a891a891a4a371a941)) = box17503_4_gram467_run0 := by decide +kernel

private def box17503_4_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram467_run0.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a3914391))).map Grid.toRows)
private def box17503_4_gram467_run8 : Option (Grid 11) := box17503_4_gram467_run8Rows.map Grid.ofRows
private theorem box17503_4_gram467_run8_eq : (box17503_4_gram467_run0.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a3914391)) = box17503_4_gram467_run8 := by decide +kernel

private def box17503_4_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram467_run8.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a194))).map Grid.toRows)
private def box17503_4_gram467_run16 : Option (Grid 11) := box17503_4_gram467_run16Rows.map Grid.ofRows
private theorem box17503_4_gram467_run16_eq : (box17503_4_gram467_run8.bind (run row17503Orientation.signs 8 0x2176619471837251213064a932a981a961a975a85198a28571a4a194)) = box17503_4_gram467_run16 := by decide +kernel

private def box17503_4_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram467_run16.bind (run row17503Orientation.signs 6 0x2176619471837251213064a9))).map Grid.toRows)
private def box17503_4_gram467_run24 : Option (Grid 11) := box17503_4_gram467_run24Rows.map Grid.ofRows
private theorem box17503_4_gram467_run24_eq : (box17503_4_gram467_run16.bind (run row17503Orientation.signs 6 0x2176619471837251213064a9)) = box17503_4_gram467_run24 := by decide +kernel

private theorem box17503_4_gram467_run : box17503_4_gram457_right.bind (run row17503Orientation.signs 30 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a39143919381a94181a953a891a891a4a371a941) = box17503_4_gram467_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a39143919381a94181a953a891a891a4a371a941 box17503_4_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a3914391 box17503_4_gram467_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619471837251213064a932a981a961a975a85198a28571a4a194 box17503_4_gram467_run16_eq (box17503_4_gram467_run24_eq)))

def box17503_4_gram467 : Tree 11 := .close 30 0x2176619471837251213064a932a981a961a975a85198a28571a4a19495a37483718387a1a8918491a39143919381a94181a953a891a891a4a371a941
private theorem box17503_4_gram467_checked : box17503_4_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram467_run (by decide +kernel)

def box17503_4_gram457 : Tree 11 := .split 2 0x91a88431 1 10 (119471492268051) box17503_4_gram458 box17503_4_gram467
private theorem box17503_4_gram457_checked : box17503_4_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram425_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram457_run box17503_4_gram457_left_eq box17503_4_gram457_right_eq box17503_4_gram458_checked box17503_4_gram467_checked

def box17503_4_gram425 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a285a385 1 8 (146745554032128) box17503_4_gram426 box17503_4_gram457
theorem box17503_4_gram425_checked : box17503_4_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram424_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram425_run box17503_4_gram425_left_eq box17503_4_gram425_right_eq box17503_4_gram426_checked box17503_4_gram457_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
