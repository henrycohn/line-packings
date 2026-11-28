module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram812_run : box17503_5_gram811_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram811_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram811_left

private def box17503_5_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram811_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram812_left : Option (Grid 11) := box17503_5_gram812_leftRows.map Grid.ofRows
private theorem box17503_5_gram812_left_eq : splitChild? row17503Orientation.signs box17503_5_gram811_left 0 0 1 8 (172069478299726) false = box17503_5_gram812_left := by decide +kernel

private def box17503_5_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram811_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram812_right : Option (Grid 11) := box17503_5_gram812_rightRows.map Grid.ofRows
private theorem box17503_5_gram812_right_eq : splitChild? row17503Orientation.signs box17503_5_gram811_left 0 0 1 8 (172069478299726) true = box17503_5_gram812_right := by decide +kernel

private def box17503_5_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram812_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram813_run0 : Option (Grid 11) := box17503_5_gram813_run0Rows.map Grid.ofRows
private theorem box17503_5_gram813_run0_eq : (box17503_5_gram812_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram813_run0 := by decide +kernel

private theorem box17503_5_gram813_run : box17503_5_gram812_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram813_run0 :=
  box17503_5_gram813_run0_eq

private def box17503_5_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram813_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram813_left : Option (Grid 11) := box17503_5_gram813_leftRows.map Grid.ofRows
private theorem box17503_5_gram813_left_eq : splitChild? row17503Orientation.signs box17503_5_gram813_run0 0 0 1 10 (107421595418691) false = box17503_5_gram813_left := by decide +kernel

private def box17503_5_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram813_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram813_right : Option (Grid 11) := box17503_5_gram813_rightRows.map Grid.ofRows
private theorem box17503_5_gram813_right_eq : splitChild? row17503Orientation.signs box17503_5_gram813_run0 0 0 1 10 (107421595418691) true = box17503_5_gram813_right := by decide +kernel

private def box17503_5_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram813_left.bind (run row17503Orientation.signs 8 0x918375a154a175a851a887a3a083a381a371))).map Grid.toRows)
private def box17503_5_gram814_run0 : Option (Grid 11) := box17503_5_gram814_run0Rows.map Grid.ofRows
private theorem box17503_5_gram814_run0_eq : (box17503_5_gram813_left.bind (run row17503Orientation.signs 8 0x918375a154a175a851a887a3a083a381a371)) = box17503_5_gram814_run0 := by decide +kernel

private def box17503_5_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram814_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_5_gram814_run8 : Option (Grid 11) := box17503_5_gram814_run8Rows.map Grid.ofRows
private theorem box17503_5_gram814_run8_eq : (box17503_5_gram814_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_5_gram814_run8 := by decide +kernel

private theorem box17503_5_gram814_run : box17503_5_gram813_left.bind (run row17503Orientation.signs 9 0x918375a154a175a851a887a3a083a381a371) = box17503_5_gram814_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918375a154a175a851a887a3a083a381a371 box17503_5_gram814_run0_eq (box17503_5_gram814_run8_eq)

private def box17503_5_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram814_run8 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram814_left : Option (Grid 11) := box17503_5_gram814_leftRows.map Grid.ofRows
private theorem box17503_5_gram814_left_eq : splitChild? row17503Orientation.signs box17503_5_gram814_run8 0 0 8 10 (-81885787159369) false = box17503_5_gram814_left := by decide +kernel

private def box17503_5_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram814_run8 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram814_right : Option (Grid 11) := box17503_5_gram814_rightRows.map Grid.ofRows
private theorem box17503_5_gram814_right_eq : splitChild? row17503Orientation.signs box17503_5_gram814_run8 0 0 8 10 (-81885787159369) true = box17503_5_gram814_right := by decide +kernel

private def box17503_5_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram814_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a98143817451a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram815_run0 : Option (Grid 11) := box17503_5_gram815_run0Rows.map Grid.ofRows
private theorem box17503_5_gram815_run0_eq : (box17503_5_gram814_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a98143817451a25151a8918487a384a1a381a081)) = box17503_5_gram815_run0 := by decide +kernel

private def box17503_5_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram815_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a9814381))).map Grid.toRows)
private def box17503_5_gram815_run8 : Option (Grid 11) := box17503_5_gram815_run8Rows.map Grid.ofRows
private theorem box17503_5_gram815_run8_eq : (box17503_5_gram815_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a9814381)) = box17503_5_gram815_run8 := by decide +kernel

private def box17503_5_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram815_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0))).map Grid.toRows)
private def box17503_5_gram815_run16 : Option (Grid 11) := box17503_5_gram815_run16Rows.map Grid.ofRows
private theorem box17503_5_gram815_run16_eq : (box17503_5_gram815_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0)) = box17503_5_gram815_run16 := by decide +kernel

private def box17503_5_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram815_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a285))).map Grid.toRows)
private def box17503_5_gram815_run24 : Option (Grid 11) := box17503_5_gram815_run24Rows.map Grid.ofRows
private theorem box17503_5_gram815_run24_eq : (box17503_5_gram815_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a285)) = box17503_5_gram815_run24 := by decide +kernel

private def box17503_5_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram815_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a974))).map Grid.toRows)
private def box17503_5_gram815_run32 : Option (Grid 11) := box17503_5_gram815_run32Rows.map Grid.ofRows
private theorem box17503_5_gram815_run32_eq : (box17503_5_gram815_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a941321021a942989276a285a974)) = box17503_5_gram815_run32 := by decide +kernel

private def box17503_5_gram815_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram815_run32.bind (run row17503Orientation.signs 3 0x943292a142a1))).map Grid.toRows)
private def box17503_5_gram815_run40 : Option (Grid 11) := box17503_5_gram815_run40Rows.map Grid.ofRows
private theorem box17503_5_gram815_run40_eq : (box17503_5_gram815_run32.bind (run row17503Orientation.signs 3 0x943292a142a1)) = box17503_5_gram815_run40 := by decide +kernel

private theorem box17503_5_gram815_run : box17503_5_gram814_left.bind (run row17503Orientation.signs 43 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a98143817451a25151a8918487a384a1a381a081) = box17503_5_gram815_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a98143817451a25151a8918487a384a1a381a081 box17503_5_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a9814381 box17503_5_gram815_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0 box17503_5_gram815_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a285 box17503_5_gram815_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a142a19381a941321021a942989276a285a974 box17503_5_gram815_run32_eq (box17503_5_gram815_run40_eq)))))

def box17503_5_gram815 : Tree 11 := .close 43 0x943292a142a19381a941321021a942989276a285a97491a2976292a172a182a021a09276a2857251425182a021a0a28597a474a182a0a08782a571a487a175a174a1a98143817451a25151a8918487a384a1a381a081
private theorem box17503_5_gram815_checked : box17503_5_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram814_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram815_run (by decide +kernel)

private def box17503_5_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram814_right.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a193817451a25151a8918487a384a1a081))).map Grid.toRows)
private def box17503_5_gram816_run0 : Option (Grid 11) := box17503_5_gram816_run0Rows.map Grid.ofRows
private theorem box17503_5_gram816_run0_eq : (box17503_5_gram814_right.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a193817451a25151a8918487a384a1a081)) = box17503_5_gram816_run0 := by decide +kernel

private def box17503_5_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram816_run0.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a1))).map Grid.toRows)
private def box17503_5_gram816_run8 : Option (Grid 11) := box17503_5_gram816_run8Rows.map Grid.ofRows
private theorem box17503_5_gram816_run8_eq : (box17503_5_gram816_run0.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a1)) = box17503_5_gram816_run8 := by decide +kernel

private def box17503_5_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram816_run8.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1))).map Grid.toRows)
private def box17503_5_gram816_run16 : Option (Grid 11) := box17503_5_gram816_run16Rows.map Grid.ofRows
private theorem box17503_5_gram816_run16_eq : (box17503_5_gram816_run8.bind (run row17503Orientation.signs 8 0x512021a99276a2857285a97475a174a1)) = box17503_5_gram816_run16 := by decide +kernel

private theorem box17503_5_gram816_run : box17503_5_gram814_right.bind (run row17503Orientation.signs 24 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a193817451a25151a8918487a384a1a081) = box17503_5_gram816_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a193817451a25151a8918487a384a1a081 box17503_5_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a1 box17503_5_gram816_run8_eq (box17503_5_gram816_run16_eq))

def box17503_5_gram816 : Tree 11 := .close 24 0x512021a99276a2857285a97475a174a1978182a050a8a08771a4918387a174a193817451a25151a8918487a384a1a081
private theorem box17503_5_gram816_checked : box17503_5_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram814_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram816_run (by decide +kernel)

def box17503_5_gram814 : Tree 11 := .split 9 0x918375a154a175a851a887a3a083a381a371 8 10 (-81885787159369) box17503_5_gram815 box17503_5_gram816
private theorem box17503_5_gram814_checked : box17503_5_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram813_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram814_run box17503_5_gram814_left_eq box17503_5_gram814_right_eq box17503_5_gram815_checked box17503_5_gram816_checked

private def box17503_5_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram813_right.bind (run row17503Orientation.signs 6 0x54a1a03151a851a4a381a371))).map Grid.toRows)
private def box17503_5_gram817_run0 : Option (Grid 11) := box17503_5_gram817_run0Rows.map Grid.ofRows
private theorem box17503_5_gram817_run0_eq : (box17503_5_gram813_right.bind (run row17503Orientation.signs 6 0x54a1a03151a851a4a381a371)) = box17503_5_gram817_run0 := by decide +kernel

private theorem box17503_5_gram817_run : box17503_5_gram813_right.bind (run row17503Orientation.signs 6 0x54a1a03151a851a4a381a371) = box17503_5_gram817_run0 :=
  box17503_5_gram817_run0_eq

private def box17503_5_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram817_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram817_left : Option (Grid 11) := box17503_5_gram817_leftRows.map Grid.ofRows
private theorem box17503_5_gram817_left_eq : splitChild? row17503Orientation.signs box17503_5_gram817_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram817_left := by decide +kernel

private def box17503_5_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram817_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram817_right : Option (Grid 11) := box17503_5_gram817_rightRows.map Grid.ofRows
private theorem box17503_5_gram817_right_eq : splitChild? row17503Orientation.signs box17503_5_gram817_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram817_right := by decide +kernel

private def box17503_5_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram817_left.bind (run row17503Orientation.signs 8 0xa28582a053a8a28582a0a28582a087a575a154a1a081a25191a851a8a083))).map Grid.toRows)
private def box17503_5_gram818_run0 : Option (Grid 11) := box17503_5_gram818_run0Rows.map Grid.ofRows
private theorem box17503_5_gram818_run0_eq : (box17503_5_gram817_left.bind (run row17503Orientation.signs 8 0xa28582a053a8a28582a0a28582a087a575a154a1a081a25191a851a8a083)) = box17503_5_gram818_run0 := by decide +kernel

private def box17503_5_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram818_run0.bind (run row17503Orientation.signs 7 0xa28582a053a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_5_gram818_run8 : Option (Grid 11) := box17503_5_gram818_run8Rows.map Grid.ofRows
private theorem box17503_5_gram818_run8_eq : (box17503_5_gram818_run0.bind (run row17503Orientation.signs 7 0xa28582a053a8a28582a0a28582a0)) = box17503_5_gram818_run8 := by decide +kernel

private theorem box17503_5_gram818_run : box17503_5_gram817_left.bind (run row17503Orientation.signs 15 0xa28582a053a8a28582a0a28582a087a575a154a1a081a25191a851a8a083) = box17503_5_gram818_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a053a8a28582a0a28582a087a575a154a1a081a25191a851a8a083 box17503_5_gram818_run0_eq (box17503_5_gram818_run8_eq)

private def box17503_5_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram818_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram818_left : Option (Grid 11) := box17503_5_gram818_leftRows.map Grid.ofRows
private theorem box17503_5_gram818_left_eq : splitChild? row17503Orientation.signs box17503_5_gram818_run8 0 0 1 8 (159705755286427) false = box17503_5_gram818_left := by decide +kernel

private def box17503_5_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram818_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram818_right : Option (Grid 11) := box17503_5_gram818_rightRows.map Grid.ofRows
private theorem box17503_5_gram818_right_eq : splitChild? row17503Orientation.signs box17503_5_gram818_run8 0 0 1 8 (159705755286427) true = box17503_5_gram818_right := by decide +kernel

private def box17503_5_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram818_left.bind (run row17503Orientation.signs 8 0x927692859543978193814381725182a021a0918487a184a1a0818031))).map Grid.toRows)
private def box17503_5_gram819_run0 : Option (Grid 11) := box17503_5_gram819_run0Rows.map Grid.ofRows
private theorem box17503_5_gram819_run0_eq : (box17503_5_gram818_left.bind (run row17503Orientation.signs 8 0x927692859543978193814381725182a021a0918487a184a1a0818031)) = box17503_5_gram819_run0 := by decide +kernel

private def box17503_5_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram819_run0.bind (run row17503Orientation.signs 6 0x927692859543978193814381))).map Grid.toRows)
private def box17503_5_gram819_run8 : Option (Grid 11) := box17503_5_gram819_run8Rows.map Grid.ofRows
private theorem box17503_5_gram819_run8_eq : (box17503_5_gram819_run0.bind (run row17503Orientation.signs 6 0x927692859543978193814381)) = box17503_5_gram819_run8 := by decide +kernel

private theorem box17503_5_gram819_run : box17503_5_gram818_left.bind (run row17503Orientation.signs 14 0x927692859543978193814381725182a021a0918487a184a1a0818031) = box17503_5_gram819_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927692859543978193814381725182a021a0918487a184a1a0818031 box17503_5_gram819_run0_eq (box17503_5_gram819_run8_eq)

def box17503_5_gram819 : Tree 11 := .close 14 0x927692859543978193814381725182a021a0918487a184a1a0818031
private theorem box17503_5_gram819_checked : box17503_5_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram818_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram819_run (by decide +kernel)

private def box17503_5_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram818_right.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram820_run0 : Option (Grid 11) := box17503_5_gram820_run0Rows.map Grid.ofRows
private theorem box17503_5_gram820_run0_eq : (box17503_5_gram818_right.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a38193814381a0818031)) = box17503_5_gram820_run0 := by decide +kernel

private def box17503_5_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram820_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8))).map Grid.toRows)
private def box17503_5_gram820_run8 : Option (Grid 11) := box17503_5_gram820_run8Rows.map Grid.ofRows
private theorem box17503_5_gram820_run8_eq : (box17503_5_gram820_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8)) = box17503_5_gram820_run8 := by decide +kernel

private def box17503_5_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram820_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a981938143814081))).map Grid.toRows)
private def box17503_5_gram820_run16 : Option (Grid 11) := box17503_5_gram820_run16Rows.map Grid.ofRows
private theorem box17503_5_gram820_run16_eq : (box17503_5_gram820_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a981938143814081)) = box17503_5_gram820_run16 := by decide +kernel

private def box17503_5_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram820_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a9439543))).map Grid.toRows)
private def box17503_5_gram820_run24 : Option (Grid 11) := box17503_5_gram820_run24Rows.map Grid.ofRows
private theorem box17503_5_gram820_run24_eq : (box17503_5_gram820_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a9439543)) = box17503_5_gram820_run24 := by decide +kernel

private def box17503_5_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram820_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a8))).map Grid.toRows)
private def box17503_5_gram820_run32 : Option (Grid 11) := box17503_5_gram820_run32Rows.map Grid.ofRows
private theorem box17503_5_gram820_run32_eq : (box17503_5_gram820_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92021a991a8)) = box17503_5_gram820_run32 := by decide +kernel

private theorem box17503_5_gram820_run : box17503_5_gram818_right.bind (run row17503Orientation.signs 40 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a38193814381a0818031) = box17503_5_gram820_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a38193814381a0818031 box17503_5_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8 box17503_5_gram820_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a981938143814081 box17503_5_gram820_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a9439543 box17503_5_gram820_run24_eq (box17503_5_gram820_run32_eq))))

def box17503_5_gram820 : Tree 11 := .close 40 0x976297a192a172a121a0a92021a991a872969276a985a28592859084a94395439762905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a38193814381a0818031
private theorem box17503_5_gram820_checked : box17503_5_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram818_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram820_run (by decide +kernel)

def box17503_5_gram818 : Tree 11 := .split 15 0xa28582a053a8a28582a0a28582a087a575a154a1a081a25191a851a8a083 1 8 (159705755286427) box17503_5_gram819 box17503_5_gram820
private theorem box17503_5_gram818_checked : box17503_5_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram818_run box17503_5_gram818_left_eq box17503_5_gram818_right_eq box17503_5_gram819_checked box17503_5_gram820_checked

private def box17503_5_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram817_right.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram821_run0 : Option (Grid 11) := box17503_5_gram821_run0Rows.map Grid.ofRows
private theorem box17503_5_gram821_run0_eq : (box17503_5_gram817_right.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451a25175a851a8918487a384a1a381a081)) = box17503_5_gram821_run0 := by decide +kernel

private def box17503_5_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram821_run0.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451))).map Grid.toRows)
private def box17503_5_gram821_run8 : Option (Grid 11) := box17503_5_gram821_run8Rows.map Grid.ofRows
private theorem box17503_5_gram821_run8_eq : (box17503_5_gram821_run0.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451)) = box17503_5_gram821_run8 := by decide +kernel

private def box17503_5_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram821_run8.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a3714251))).map Grid.toRows)
private def box17503_5_gram821_run16 : Option (Grid 11) := box17503_5_gram821_run16Rows.map Grid.ofRows
private theorem box17503_5_gram821_run16_eq : (box17503_5_gram821_run8.bind (run row17503Orientation.signs 8 0x72a121a0a2859183938182a0a28582a053a8a2859183a3714251)) = box17503_5_gram821_run16 := by decide +kernel

private def box17503_5_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram821_run16.bind (run row17503Orientation.signs 5 0x72a121a0a28591839381))).map Grid.toRows)
private def box17503_5_gram821_run24 : Option (Grid 11) := box17503_5_gram821_run24Rows.map Grid.ofRows
private theorem box17503_5_gram821_run24_eq : (box17503_5_gram821_run16.bind (run row17503Orientation.signs 5 0x72a121a0a28591839381)) = box17503_5_gram821_run24 := by decide +kernel

private theorem box17503_5_gram821_run : box17503_5_gram817_right.bind (run row17503Orientation.signs 29 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451a25175a851a8918487a384a1a381a081) = box17503_5_gram821_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451a25175a851a8918487a384a1a381a081 box17503_5_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451 box17503_5_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x72a121a0a2859183938182a0a28582a053a8a2859183a3714251 box17503_5_gram821_run16_eq (box17503_5_gram821_run24_eq)))

private def box17503_5_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram821_run24 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram821_left : Option (Grid 11) := box17503_5_gram821_leftRows.map Grid.ofRows
private theorem box17503_5_gram821_left_eq : splitChild? row17503Orientation.signs box17503_5_gram821_run24 0 0 1 8 (159705755286427) false = box17503_5_gram821_left := by decide +kernel

private def box17503_5_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram821_run24 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram821_right : Option (Grid 11) := box17503_5_gram821_rightRows.map Grid.ofRows
private theorem box17503_5_gram821_right_eq : splitChild? row17503Orientation.signs box17503_5_gram821_run24 0 0 1 8 (159705755286427) true = box17503_5_gram821_right := by decide +kernel

private def box17503_5_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram821_left.bind (run row17503Orientation.signs 8 0x542050a8429882a7729692769285954387a184a140a1978193814381a0818031))).map Grid.toRows)
private def box17503_5_gram822_run0 : Option (Grid 11) := box17503_5_gram822_run0Rows.map Grid.ofRows
private theorem box17503_5_gram822_run0_eq : (box17503_5_gram821_left.bind (run row17503Orientation.signs 8 0x542050a8429882a7729692769285954387a184a140a1978193814381a0818031)) = box17503_5_gram822_run0 := by decide +kernel

private def box17503_5_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram822_run0.bind (run row17503Orientation.signs 8 0x542050a8429882a77296927692859543))).map Grid.toRows)
private def box17503_5_gram822_run8 : Option (Grid 11) := box17503_5_gram822_run8Rows.map Grid.ofRows
private theorem box17503_5_gram822_run8_eq : (box17503_5_gram822_run0.bind (run row17503Orientation.signs 8 0x542050a8429882a77296927692859543)) = box17503_5_gram822_run8 := by decide +kernel

private theorem box17503_5_gram822_run : box17503_5_gram821_left.bind (run row17503Orientation.signs 16 0x542050a8429882a7729692769285954387a184a140a1978193814381a0818031) = box17503_5_gram822_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x542050a8429882a7729692769285954387a184a140a1978193814381a0818031 box17503_5_gram822_run0_eq (box17503_5_gram822_run8_eq)

def box17503_5_gram822 : Tree 11 := .close 16 0x542050a8429882a7729692769285954387a184a140a1978193814381a0818031
private theorem box17503_5_gram822_checked : box17503_5_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram821_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram822_run (by decide +kernel)

private def box17503_5_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram821_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a051a89184918384a1a0818031))).map Grid.toRows)
private def box17503_5_gram823_run0 : Option (Grid 11) := box17503_5_gram823_run0Rows.map Grid.ofRows
private theorem box17503_5_gram823_run0_eq : (box17503_5_gram821_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a051a89184918384a1a0818031)) = box17503_5_gram823_run0 := by decide +kernel

private def box17503_5_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram823_run0.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251))).map Grid.toRows)
private def box17503_5_gram823_run8 : Option (Grid 11) := box17503_5_gram823_run8Rows.map Grid.ofRows
private theorem box17503_5_gram823_run8_eq : (box17503_5_gram823_run0.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251)) = box17503_5_gram823_run8 := by decide +kernel

private theorem box17503_5_gram823_run : box17503_5_gram821_right.bind (run row17503Orientation.signs 16 0x92769285954354a1978193814381725182a021a051a89184918384a1a0818031) = box17503_5_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x92769285954354a1978193814381725182a021a051a89184918384a1a0818031 box17503_5_gram823_run0_eq (box17503_5_gram823_run8_eq)

def box17503_5_gram823 : Tree 11 := .close 16 0x92769285954354a1978193814381725182a021a051a89184918384a1a0818031
private theorem box17503_5_gram823_checked : box17503_5_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram821_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram823_run (by decide +kernel)

def box17503_5_gram821 : Tree 11 := .split 29 0x72a121a0a2859183938182a0a28582a053a8a2859183a371425182a071a487a175a174a154a193817451a25175a851a8918487a384a1a381a081 1 8 (159705755286427) box17503_5_gram822 box17503_5_gram823
private theorem box17503_5_gram821_checked : box17503_5_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram821_run box17503_5_gram821_left_eq box17503_5_gram821_right_eq box17503_5_gram822_checked box17503_5_gram823_checked

def box17503_5_gram817 : Tree 11 := .split 6 0x54a1a03151a851a4a381a371 8 10 (-81885787159369) box17503_5_gram818 box17503_5_gram821
private theorem box17503_5_gram817_checked : box17503_5_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram813_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram817_run box17503_5_gram817_left_eq box17503_5_gram817_right_eq box17503_5_gram818_checked box17503_5_gram821_checked

def box17503_5_gram813 : Tree 11 := .split 1 0x8031 1 10 (107421595418691) box17503_5_gram814 box17503_5_gram817
private theorem box17503_5_gram813_checked : box17503_5_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram812_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram813_run box17503_5_gram813_left_eq box17503_5_gram813_right_eq box17503_5_gram814_checked box17503_5_gram817_checked

private def box17503_5_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram812_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram824_run0 : Option (Grid 11) := box17503_5_gram824_run0Rows.map Grid.ofRows
private theorem box17503_5_gram824_run0_eq : (box17503_5_gram812_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram824_run0 := by decide +kernel

private theorem box17503_5_gram824_run : box17503_5_gram812_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram824_run0 :=
  box17503_5_gram824_run0_eq

private def box17503_5_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram824_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram824_left : Option (Grid 11) := box17503_5_gram824_leftRows.map Grid.ofRows
private theorem box17503_5_gram824_left_eq : splitChild? row17503Orientation.signs box17503_5_gram824_run0 0 0 1 10 (107421595418691) false = box17503_5_gram824_left := by decide +kernel

private def box17503_5_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram824_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram824_right : Option (Grid 11) := box17503_5_gram824_rightRows.map Grid.ofRows
private theorem box17503_5_gram824_right_eq : splitChild? row17503Orientation.signs box17503_5_gram824_run0 0 0 1 10 (107421595418691) true = box17503_5_gram824_right := by decide +kernel

private theorem box17503_5_gram825_run : box17503_5_gram824_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram824_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram824_left

private def box17503_5_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram824_left 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram825_left : Option (Grid 11) := box17503_5_gram825_leftRows.map Grid.ofRows
private theorem box17503_5_gram825_left_eq : splitChild? row17503Orientation.signs box17503_5_gram824_left 0 0 8 10 (-81885787159369) false = box17503_5_gram825_left := by decide +kernel

private def box17503_5_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram824_left 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram825_right : Option (Grid 11) := box17503_5_gram825_rightRows.map Grid.ofRows
private theorem box17503_5_gram825_right_eq : splitChild? row17503Orientation.signs box17503_5_gram824_left 0 0 8 10 (-81885787159369) true = box17503_5_gram825_right := by decide +kernel

private def box17503_5_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram825_left.bind (run row17503Orientation.signs 8 0x74a17451a041403175a154a1438175a851a884a1))).map Grid.toRows)
private def box17503_5_gram826_run0 : Option (Grid 11) := box17503_5_gram826_run0Rows.map Grid.ofRows
private theorem box17503_5_gram826_run0_eq : (box17503_5_gram825_left.bind (run row17503Orientation.signs 8 0x74a17451a041403175a154a1438175a851a884a1)) = box17503_5_gram826_run0 := by decide +kernel

private def box17503_5_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram826_run0.bind (run row17503Orientation.signs 2 0x74a17451))).map Grid.toRows)
private def box17503_5_gram826_run8 : Option (Grid 11) := box17503_5_gram826_run8Rows.map Grid.ofRows
private theorem box17503_5_gram826_run8_eq : (box17503_5_gram826_run0.bind (run row17503Orientation.signs 2 0x74a17451)) = box17503_5_gram826_run8 := by decide +kernel

private theorem box17503_5_gram826_run : box17503_5_gram825_left.bind (run row17503Orientation.signs 10 0x74a17451a041403175a154a1438175a851a884a1) = box17503_5_gram826_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a17451a041403175a154a1438175a851a884a1 box17503_5_gram826_run0_eq (box17503_5_gram826_run8_eq)

private def box17503_5_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram826_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram826_left : Option (Grid 11) := box17503_5_gram826_leftRows.map Grid.ofRows
private theorem box17503_5_gram826_left_eq : splitChild? row17503Orientation.signs box17503_5_gram826_run8 0 0 1 8 (184433201313025) false = box17503_5_gram826_left := by decide +kernel

private def box17503_5_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram826_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram826_right : Option (Grid 11) := box17503_5_gram826_rightRows.map Grid.ofRows
private theorem box17503_5_gram826_right_eq : splitChild? row17503Orientation.signs box17503_5_gram826_run8 0 0 1 8 (184433201313025) true = box17503_5_gram826_right := by decide +kernel

private def box17503_5_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram826_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a25153a851a8938484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram827_run0 : Option (Grid 11) := box17503_5_gram827_run0Rows.map Grid.ofRows
private theorem box17503_5_gram827_run0_eq : (box17503_5_gram826_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a25153a851a8938484a1a381a0818031)) = box17503_5_gram827_run0 := by decide +kernel

private def box17503_5_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram827_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381))).map Grid.toRows)
private def box17503_5_gram827_run8 : Option (Grid 11) := box17503_5_gram827_run8Rows.map Grid.ofRows
private theorem box17503_5_gram827_run8_eq : (box17503_5_gram827_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381)) = box17503_5_gram827_run8 := by decide +kernel

private def box17503_5_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram827_run8.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_5_gram827_run16 : Option (Grid 11) := box17503_5_gram827_run16Rows.map Grid.ofRows
private theorem box17503_5_gram827_run16_eq : (box17503_5_gram827_run8.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_5_gram827_run16 := by decide +kernel

private theorem box17503_5_gram827_run : box17503_5_gram826_left.bind (run row17503Orientation.signs 19 0x9276928597a4725182a021a0a985954375a154a14381a25153a851a8938484a1a381a0818031) = box17503_5_gram827_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276928597a4725182a021a0a985954375a154a14381a25153a851a8938484a1a381a0818031 box17503_5_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a4725182a021a0a985954375a154a14381 box17503_5_gram827_run8_eq (box17503_5_gram827_run16_eq))

def box17503_5_gram827 : Tree 11 := .close 19 0x9276928597a4725182a021a0a985954375a154a14381a25153a851a8938484a1a381a0818031
private theorem box17503_5_gram827_checked : box17503_5_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram826_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram827_run (by decide +kernel)

private def box17503_5_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram826_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381a081a25153a891a851a8a083a3818031))).map Grid.toRows)
private def box17503_5_gram828_run0 : Option (Grid 11) := box17503_5_gram828_run0Rows.map Grid.ofRows
private theorem box17503_5_gram828_run0_eq : (box17503_5_gram826_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381a081a25153a891a851a8a083a3818031)) = box17503_5_gram828_run0 := by decide +kernel

private def box17503_5_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram828_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381))).map Grid.toRows)
private def box17503_5_gram828_run8 : Option (Grid 11) := box17503_5_gram828_run8Rows.map Grid.ofRows
private theorem box17503_5_gram828_run8_eq : (box17503_5_gram828_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381)) = box17503_5_gram828_run8 := by decide +kernel

private def box17503_5_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram828_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a4a251))).map Grid.toRows)
private def box17503_5_gram828_run16 : Option (Grid 11) := box17503_5_gram828_run16Rows.map Grid.ofRows
private theorem box17503_5_gram828_run16_eq : (box17503_5_gram828_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a4a251)) = box17503_5_gram828_run16 := by decide +kernel

private theorem box17503_5_gram828_run : box17503_5_gram826_right.bind (run row17503Orientation.signs 22 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381a081a25153a891a851a8a083a3818031) = box17503_5_gram828_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381a081a25153a891a851a8a083a3818031 box17503_5_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381 box17503_5_gram828_run8_eq (box17503_5_gram828_run16_eq))

def box17503_5_gram828 : Tree 11 := .close 22 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a19381a081a25153a891a851a8a083a3818031
private theorem box17503_5_gram828_checked : box17503_5_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram826_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram828_run (by decide +kernel)

def box17503_5_gram826 : Tree 11 := .split 10 0x74a17451a041403175a154a1438175a851a884a1 1 8 (184433201313025) box17503_5_gram827 box17503_5_gram828
private theorem box17503_5_gram826_checked : box17503_5_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram825_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram826_run box17503_5_gram826_left_eq box17503_5_gram826_right_eq box17503_5_gram827_checked box17503_5_gram828_checked

private def box17503_5_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram825_right.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a1a25191a851a8a083a381))).map Grid.toRows)
private def box17503_5_gram829_run0 : Option (Grid 11) := box17503_5_gram829_run0Rows.map Grid.ofRows
private theorem box17503_5_gram829_run0_eq : (box17503_5_gram825_right.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a1a25191a851a8a083a381)) = box17503_5_gram829_run0 := by decide +kernel

private def box17503_5_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram829_run0.bind (run row17503Orientation.signs 2 0x71a47451))).map Grid.toRows)
private def box17503_5_gram829_run8 : Option (Grid 11) := box17503_5_gram829_run8Rows.map Grid.ofRows
private theorem box17503_5_gram829_run8_eq : (box17503_5_gram829_run0.bind (run row17503Orientation.signs 2 0x71a47451)) = box17503_5_gram829_run8 := by decide +kernel

private theorem box17503_5_gram829_run : box17503_5_gram825_right.bind (run row17503Orientation.signs 10 0x71a4745187a575a154a1a25191a851a8a083a381) = box17503_5_gram829_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x71a4745187a575a154a1a25191a851a8a083a381 box17503_5_gram829_run0_eq (box17503_5_gram829_run8_eq)

private def box17503_5_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram829_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram829_left : Option (Grid 11) := box17503_5_gram829_leftRows.map Grid.ofRows
private theorem box17503_5_gram829_left_eq : splitChild? row17503Orientation.signs box17503_5_gram829_run8 0 0 1 8 (184433201313025) false = box17503_5_gram829_left := by decide +kernel

private def box17503_5_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram829_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram829_right : Option (Grid 11) := box17503_5_gram829_rightRows.map Grid.ofRows
private theorem box17503_5_gram829_right_eq : splitChild? row17503Orientation.signs box17503_5_gram829_run8 0 0 1 8 (184433201313025) true = box17503_5_gram829_right := by decide +kernel

private def box17503_5_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram829_left.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram830_run0 : Option (Grid 11) := box17503_5_gram830_run0Rows.map Grid.ofRows
private theorem box17503_5_gram830_run0_eq : (box17503_5_gram829_left.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_5_gram830_run0 := by decide +kernel

private def box17503_5_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram830_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a8))).map Grid.toRows)
private def box17503_5_gram830_run8 : Option (Grid 11) := box17503_5_gram830_run8Rows.map Grid.ofRows
private theorem box17503_5_gram830_run8_eq : (box17503_5_gram830_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a8)) = box17503_5_gram830_run8 := by decide +kernel

private def box17503_5_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram830_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a19381))).map Grid.toRows)
private def box17503_5_gram830_run16 : Option (Grid 11) := box17503_5_gram830_run16Rows.map Grid.ofRows
private theorem box17503_5_gram830_run16_eq : (box17503_5_gram830_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a9859785a2859285954375a154a19381)) = box17503_5_gram830_run16 := by decide +kernel

private def box17503_5_gram830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram830_run16.bind (run row17503Orientation.signs 6 0x752121a0512021a972969276))).map Grid.toRows)
private def box17503_5_gram830_run24 : Option (Grid 11) := box17503_5_gram830_run24Rows.map Grid.ofRows
private theorem box17503_5_gram830_run24_eq : (box17503_5_gram830_run16.bind (run row17503Orientation.signs 6 0x752121a0512021a972969276)) = box17503_5_gram830_run24 := by decide +kernel

private theorem box17503_5_gram830_run : box17503_5_gram829_left.bind (run row17503Orientation.signs 30 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a89184918387a184a1a3819381a0818031) = box17503_5_gram830_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a89184918387a184a1a3819381a0818031 box17503_5_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a8 box17503_5_gram830_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x752121a0512021a972969276a9859785a2859285954375a154a19381 box17503_5_gram830_run16_eq (box17503_5_gram830_run24_eq)))

def box17503_5_gram830 : Tree 11 := .close 30 0x752121a0512021a972969276a9859785a2859285954375a154a1938143817251a94182a0215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_5_gram830_checked : box17503_5_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram829_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram830_run (by decide +kernel)

private def box17503_5_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram829_right.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram831_run0 : Option (Grid 11) := box17503_5_gram831_run0Rows.map Grid.ofRows
private theorem box17503_5_gram831_run0_eq : (box17503_5_gram829_right.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_5_gram831_run0 := by decide +kernel

private def box17503_5_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram831_run0.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a8))).map Grid.toRows)
private def box17503_5_gram831_run8 : Option (Grid 11) := box17503_5_gram831_run8Rows.map Grid.ofRows
private theorem box17503_5_gram831_run8_eq : (box17503_5_gram831_run0.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a8)) = box17503_5_gram831_run8 := by decide +kernel

private def box17503_5_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram831_run8.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a19381))).map Grid.toRows)
private def box17503_5_gram831_run16 : Option (Grid 11) := box17503_5_gram831_run16Rows.map Grid.ofRows
private theorem box17503_5_gram831_run16_eq : (box17503_5_gram831_run8.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a19381)) = box17503_5_gram831_run16 := by decide +kernel

private def box17503_5_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram831_run16.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276))).map Grid.toRows)
private def box17503_5_gram831_run24 : Option (Grid 11) := box17503_5_gram831_run24Rows.map Grid.ofRows
private theorem box17503_5_gram831_run24_eq : (box17503_5_gram831_run16.bind (run row17503Orientation.signs 8 0x905292a1502121a05120a21021a99276)) = box17503_5_gram831_run24 := by decide +kernel

private theorem box17503_5_gram831_run : box17503_5_gram829_right.bind (run row17503Orientation.signs 32 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_5_gram831_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a850a890a4918484a140a1a381a0818031 box17503_5_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a8 box17503_5_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a19381 box17503_5_gram831_run16_eq (box17503_5_gram831_run24_eq)))

def box17503_5_gram831 : Tree 11 := .close 32 0x905292a1502121a05120a21021a99276a985a2859084954397a154a190a1938143817251a94182a021a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_5_gram831_checked : box17503_5_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram829_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram831_run (by decide +kernel)

def box17503_5_gram829 : Tree 11 := .split 10 0x71a4745187a575a154a1a25191a851a8a083a381 1 8 (184433201313025) box17503_5_gram830 box17503_5_gram831
private theorem box17503_5_gram829_checked : box17503_5_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram825_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram829_run box17503_5_gram829_left_eq box17503_5_gram829_right_eq box17503_5_gram830_checked box17503_5_gram831_checked

def box17503_5_gram825 : Tree 11 := .split 0 0x0 8 10 (-81885787159369) box17503_5_gram826 box17503_5_gram829
private theorem box17503_5_gram825_checked : box17503_5_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram824_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram825_run box17503_5_gram825_left_eq box17503_5_gram825_right_eq box17503_5_gram826_checked box17503_5_gram829_checked

private def box17503_5_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram824_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_5_gram832_run0 : Option (Grid 11) := box17503_5_gram832_run0Rows.map Grid.ofRows
private theorem box17503_5_gram832_run0_eq : (box17503_5_gram824_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_5_gram832_run0 := by decide +kernel

private theorem box17503_5_gram832_run : box17503_5_gram824_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_5_gram832_run0 :=
  box17503_5_gram832_run0_eq

private def box17503_5_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram832_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram832_left : Option (Grid 11) := box17503_5_gram832_leftRows.map Grid.ofRows
private theorem box17503_5_gram832_left_eq : splitChild? row17503Orientation.signs box17503_5_gram832_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram832_left := by decide +kernel

private def box17503_5_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram832_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram832_right : Option (Grid 11) := box17503_5_gram832_rightRows.map Grid.ofRows
private theorem box17503_5_gram832_right_eq : splitChild? row17503Orientation.signs box17503_5_gram832_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram832_right := by decide +kernel

private def box17503_5_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram832_left.bind (run row17503Orientation.signs 8 0x74a171a474a1745175a154a1a94175a891a851a8))).map Grid.toRows)
private def box17503_5_gram833_run0 : Option (Grid 11) := box17503_5_gram833_run0Rows.map Grid.ofRows
private theorem box17503_5_gram833_run0_eq : (box17503_5_gram832_left.bind (run row17503Orientation.signs 8 0x74a171a474a1745175a154a1a94175a891a851a8)) = box17503_5_gram833_run0 := by decide +kernel

private def box17503_5_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram833_run0.bind (run row17503Orientation.signs 2 0x74a171a4))).map Grid.toRows)
private def box17503_5_gram833_run8 : Option (Grid 11) := box17503_5_gram833_run8Rows.map Grid.ofRows
private theorem box17503_5_gram833_run8_eq : (box17503_5_gram833_run0.bind (run row17503Orientation.signs 2 0x74a171a4)) = box17503_5_gram833_run8 := by decide +kernel

private theorem box17503_5_gram833_run : box17503_5_gram832_left.bind (run row17503Orientation.signs 10 0x74a171a474a1745175a154a1a94175a891a851a8) = box17503_5_gram833_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a171a474a1745175a154a1a94175a891a851a8 box17503_5_gram833_run0_eq (box17503_5_gram833_run8_eq)

private def box17503_5_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram833_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram833_left : Option (Grid 11) := box17503_5_gram833_leftRows.map Grid.ofRows
private theorem box17503_5_gram833_left_eq : splitChild? row17503Orientation.signs box17503_5_gram833_run8 0 0 1 8 (184433201313025) false = box17503_5_gram833_left := by decide +kernel

private def box17503_5_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram833_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram833_right : Option (Grid 11) := box17503_5_gram833_rightRows.map Grid.ofRows
private theorem box17503_5_gram833_right_eq : splitChild? row17503Orientation.signs box17503_5_gram833_run8 0 0 1 8 (184433201313025) true = box17503_5_gram833_right := by decide +kernel

private def box17503_5_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram833_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram834_run0 : Option (Grid 11) := box17503_5_gram834_run0Rows.map Grid.ofRows
private theorem box17503_5_gram834_run0_eq : (box17503_5_gram833_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031)) = box17503_5_gram834_run0 := by decide +kernel

private def box17503_5_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081))).map Grid.toRows)
private def box17503_5_gram834_run8 : Option (Grid 11) := box17503_5_gram834_run8Rows.map Grid.ofRows
private theorem box17503_5_gram834_run8_eq : (box17503_5_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081)) = box17503_5_gram834_run8 := by decide +kernel

private def box17503_5_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram834_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a0))).map Grid.toRows)
private def box17503_5_gram834_run16 : Option (Grid 11) := box17503_5_gram834_run16Rows.map Grid.ofRows
private theorem box17503_5_gram834_run16_eq : (box17503_5_gram834_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a943725182a021a0)) = box17503_5_gram834_run16 := by decide +kernel

private def box17503_5_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram834_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_5_gram834_run24 : Option (Grid 11) := box17503_5_gram834_run24Rows.map Grid.ofRows
private theorem box17503_5_gram834_run24_eq : (box17503_5_gram834_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_5_gram834_run24 := by decide +kernel

private theorem box17503_5_gram834_run : box17503_5_gram833_left.bind (run row17503Orientation.signs 28 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031) = box17503_5_gram834_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031 box17503_5_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081 box17503_5_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a89276a28597a491a4a943725182a021a0 box17503_5_gram834_run16_eq (box17503_5_gram834_run24_eq)))

def box17503_5_gram834 : Tree 11 := .close 28 0x321032a921a993a89276a28597a491a4a943725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031
private theorem box17503_5_gram834_checked : box17503_5_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram834_run (by decide +kernel)

private def box17503_5_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram833_right.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a193814381a94153a891a851a8a3818431))).map Grid.toRows)
private def box17503_5_gram835_run0 : Option (Grid 11) := box17503_5_gram835_run0Rows.map Grid.ofRows
private theorem box17503_5_gram835_run0_eq : (box17503_5_gram833_right.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a193814381a94153a891a851a8a3818431)) = box17503_5_gram835_run0 := by decide +kernel

private def box17503_5_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram835_run0.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a1))).map Grid.toRows)
private def box17503_5_gram835_run8 : Option (Grid 11) := box17503_5_gram835_run8Rows.map Grid.ofRows
private theorem box17503_5_gram835_run8_eq : (box17503_5_gram835_run0.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a1)) = box17503_5_gram835_run8 := by decide +kernel

private def box17503_5_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram835_run8.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251))).map Grid.toRows)
private def box17503_5_gram835_run16 : Option (Grid 11) := box17503_5_gram835_run16Rows.map Grid.ofRows
private theorem box17503_5_gram835_run16_eq : (box17503_5_gram835_run8.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a2717251729697a175a192a1a251)) = box17503_5_gram835_run16 := by decide +kernel

private def box17503_5_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram835_run16.bind (run row17503Orientation.signs 4 0x321032a821989276))).map Grid.toRows)
private def box17503_5_gram835_run24 : Option (Grid 11) := box17503_5_gram835_run24Rows.map Grid.ofRows
private theorem box17503_5_gram835_run24_eq : (box17503_5_gram835_run16.bind (run row17503Orientation.signs 4 0x321032a821989276)) = box17503_5_gram835_run24 := by decide +kernel

private theorem box17503_5_gram835_run : box17503_5_gram833_right.bind (run row17503Orientation.signs 28 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a193814381a94153a891a851a8a3818431) = box17503_5_gram835_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a193814381a94153a891a851a8a3818431 box17503_5_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a1 box17503_5_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a82198927682a5a2717251729697a175a192a1a251 box17503_5_gram835_run16_eq (box17503_5_gram835_run24_eq)))

def box17503_5_gram835 : Tree 11 := .close 28 0x321032a82198927682a5a2717251729697a175a192a1a251a941519891a495a891a8a985954354a193814381a94153a891a851a8a3818431
private theorem box17503_5_gram835_checked : box17503_5_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram835_run (by decide +kernel)

def box17503_5_gram833 : Tree 11 := .split 10 0x74a171a474a1745175a154a1a94175a891a851a8 1 8 (184433201313025) box17503_5_gram834 box17503_5_gram835
private theorem box17503_5_gram833_checked : box17503_5_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram833_run box17503_5_gram833_left_eq box17503_5_gram833_right_eq box17503_5_gram834_checked box17503_5_gram835_checked

private def box17503_5_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram832_right.bind (run row17503Orientation.signs 7 0x74a171a4745175a154a191a851a8))).map Grid.toRows)
private def box17503_5_gram836_run0 : Option (Grid 11) := box17503_5_gram836_run0Rows.map Grid.ofRows
private theorem box17503_5_gram836_run0_eq : (box17503_5_gram832_right.bind (run row17503Orientation.signs 7 0x74a171a4745175a154a191a851a8)) = box17503_5_gram836_run0 := by decide +kernel

private theorem box17503_5_gram836_run : box17503_5_gram832_right.bind (run row17503Orientation.signs 7 0x74a171a4745175a154a191a851a8) = box17503_5_gram836_run0 :=
  box17503_5_gram836_run0_eq

private def box17503_5_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram836_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram836_left : Option (Grid 11) := box17503_5_gram836_leftRows.map Grid.ofRows
private theorem box17503_5_gram836_left_eq : splitChild? row17503Orientation.signs box17503_5_gram836_run0 0 0 1 8 (184433201313025) false = box17503_5_gram836_left := by decide +kernel

private def box17503_5_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram836_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram836_right : Option (Grid 11) := box17503_5_gram836_rightRows.map Grid.ofRows
private theorem box17503_5_gram836_right_eq : splitChild? row17503Orientation.signs box17503_5_gram836_run0 0 0 1 8 (184433201313025) true = box17503_5_gram836_right := by decide +kernel

private def box17503_5_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram836_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251215053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram837_run0 : Option (Grid 11) := box17503_5_gram837_run0Rows.map Grid.ofRows
private theorem box17503_5_gram837_run0_eq : (box17503_5_gram836_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251215053a851a850a884a1a381a0818031)) = box17503_5_gram837_run0 := by decide +kernel

private def box17503_5_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram837_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251))).map Grid.toRows)
private def box17503_5_gram837_run8 : Option (Grid 11) := box17503_5_gram837_run8Rows.map Grid.ofRows
private theorem box17503_5_gram837_run8_eq : (box17503_5_gram837_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251)) = box17503_5_gram837_run8 := by decide +kernel

private def box17503_5_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram837_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a0))).map Grid.toRows)
private def box17503_5_gram837_run16 : Option (Grid 11) := box17503_5_gram837_run16Rows.map Grid.ofRows
private theorem box17503_5_gram837_run16_eq : (box17503_5_gram837_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4725182a0)) = box17503_5_gram837_run16 := by decide +kernel

private def box17503_5_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram837_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_5_gram837_run24 : Option (Grid 11) := box17503_5_gram837_run24Rows.map Grid.ofRows
private theorem box17503_5_gram837_run24_eq : (box17503_5_gram837_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_5_gram837_run24 := by decide +kernel

private theorem box17503_5_gram837_run : box17503_5_gram836_left.bind (run row17503Orientation.signs 26 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251215053a851a850a884a1a381a0818031) = box17503_5_gram837_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251215053a851a850a884a1a381a0818031 box17503_5_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251 box17503_5_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285928597a491a4725182a0 box17503_5_gram837_run16_eq (box17503_5_gram837_run24_eq)))

def box17503_5_gram837 : Tree 11 := .close 26 0x21a7219772969276a285928597a491a4725182a021a0a985954375a154a193814381a251215053a851a850a884a1a381a0818031
private theorem box17503_5_gram837_checked : box17503_5_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram837_run (by decide +kernel)

private def box17503_5_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram836_right.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a850a8a08384a150a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram838_run0 : Option (Grid 11) := box17503_5_gram838_run0Rows.map Grid.ofRows
private theorem box17503_5_gram838_run0_eq : (box17503_5_gram836_right.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a850a8a08384a150a1a3819381a0818031)) = box17503_5_gram838_run0 := by decide +kernel

private def box17503_5_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram838_run0.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a8))).map Grid.toRows)
private def box17503_5_gram838_run8 : Option (Grid 11) := box17503_5_gram838_run8Rows.map Grid.ofRows
private theorem box17503_5_gram838_run8_eq : (box17503_5_gram838_run0.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a8)) = box17503_5_gram838_run8 := by decide +kernel

private def box17503_5_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram838_run8.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a9859543))).map Grid.toRows)
private def box17503_5_gram838_run16 : Option (Grid 11) := box17503_5_gram838_run16Rows.map Grid.ofRows
private theorem box17503_5_gram838_run16_eq : (box17503_5_gram838_run8.bind (run row17503Orientation.signs 8 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a9859543)) = box17503_5_gram838_run16 := by decide +kernel

private def box17503_5_gram838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram838_run16.bind (run row17503Orientation.signs 7 0x8541512021a9927697a491a492a1))).map Grid.toRows)
private def box17503_5_gram838_run24 : Option (Grid 11) := box17503_5_gram838_run24Rows.map Grid.ofRows
private theorem box17503_5_gram838_run24_eq : (box17503_5_gram838_run16.bind (run row17503Orientation.signs 7 0x8541512021a9927697a491a492a1)) = box17503_5_gram838_run24 := by decide +kernel

private theorem box17503_5_gram838_run : box17503_5_gram836_right.bind (run row17503Orientation.signs 31 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a850a8a08384a150a1a3819381a0818031) = box17503_5_gram838_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a850a8a08384a150a1a3819381a0818031 box17503_5_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a8 box17503_5_gram838_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a9859543 box17503_5_gram838_run16_eq (box17503_5_gram838_run24_eq)))

def box17503_5_gram838 : Tree 11 := .close 31 0x8541512021a9927697a491a492a1a2517251a94121a091a850a8a985954375a154a14381a081a251215053a851a850a8a08384a150a1a3819381a0818031
private theorem box17503_5_gram838_checked : box17503_5_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram838_run (by decide +kernel)

def box17503_5_gram836 : Tree 11 := .split 7 0x74a171a4745175a154a191a851a8 1 8 (184433201313025) box17503_5_gram837 box17503_5_gram838
private theorem box17503_5_gram836_checked : box17503_5_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram832_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram836_run box17503_5_gram836_left_eq box17503_5_gram836_right_eq box17503_5_gram837_checked box17503_5_gram838_checked

def box17503_5_gram832 : Tree 11 := .split 2 0x91a451a4 8 10 (-81885787159369) box17503_5_gram833 box17503_5_gram836
private theorem box17503_5_gram832_checked : box17503_5_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram824_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram832_run box17503_5_gram832_left_eq box17503_5_gram832_right_eq box17503_5_gram833_checked box17503_5_gram836_checked

def box17503_5_gram824 : Tree 11 := .split 1 0x8431 1 10 (107421595418691) box17503_5_gram825 box17503_5_gram832
private theorem box17503_5_gram824_checked : box17503_5_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram812_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram824_run box17503_5_gram824_left_eq box17503_5_gram824_right_eq box17503_5_gram825_checked box17503_5_gram832_checked

def box17503_5_gram812 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram813 box17503_5_gram824
theorem box17503_5_gram812_checked : box17503_5_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram811_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram812_run box17503_5_gram812_left_eq box17503_5_gram812_right_eq box17503_5_gram813_checked box17503_5_gram824_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
