module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram749_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram750_run0 : Option (Grid 11) := box17503_0_gram750_run0Rows.map Grid.ofRows
private theorem box17503_0_gram750_run0_eq : (box17503_0_gram749_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram750_run0 := by decide +kernel

private theorem box17503_0_gram750_run : box17503_0_gram749_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram750_run0 :=
  box17503_0_gram750_run0_eq

private def box17503_0_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram750_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram750_left : Option (Grid 11) := box17503_0_gram750_leftRows.map Grid.ofRows
private theorem box17503_0_gram750_left_eq : splitChild? row17503Orientation.signs box17503_0_gram750_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram750_left := by decide +kernel

private def box17503_0_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram750_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram750_right : Option (Grid 11) := box17503_0_gram750_rightRows.map Grid.ofRows
private theorem box17503_0_gram750_right_eq : splitChild? row17503Orientation.signs box17503_0_gram750_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram750_right := by decide +kernel

private def box17503_0_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram750_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram751_run0 : Option (Grid 11) := box17503_0_gram751_run0Rows.map Grid.ofRows
private theorem box17503_0_gram751_run0_eq : (box17503_0_gram750_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram751_run0 := by decide +kernel

private theorem box17503_0_gram751_run : box17503_0_gram750_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_0_gram751_run0 :=
  box17503_0_gram751_run0_eq

private def box17503_0_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram751_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram751_left : Option (Grid 11) := box17503_0_gram751_leftRows.map Grid.ofRows
private theorem box17503_0_gram751_left_eq : splitChild? row17503Orientation.signs box17503_0_gram751_run0 0 0 1 8 (169508286910362) false = box17503_0_gram751_left := by decide +kernel

private def box17503_0_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram751_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram751_right : Option (Grid 11) := box17503_0_gram751_rightRows.map Grid.ofRows
private theorem box17503_0_gram751_right_eq : splitChild? row17503Orientation.signs box17503_0_gram751_run0 0 0 1 8 (169508286910362) true = box17503_0_gram751_right := by decide +kernel

private def box17503_0_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram751_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram752_run0 : Option (Grid 11) := box17503_0_gram752_run0Rows.map Grid.ofRows
private theorem box17503_0_gram752_run0_eq : (box17503_0_gram751_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram752_run0 := by decide +kernel

private theorem box17503_0_gram752_run : box17503_0_gram751_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram752_run0 :=
  box17503_0_gram752_run0_eq

private def box17503_0_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram752_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram752_left : Option (Grid 11) := box17503_0_gram752_leftRows.map Grid.ofRows
private theorem box17503_0_gram752_left_eq : splitChild? row17503Orientation.signs box17503_0_gram752_run0 0 0 1 10 (155628454705762) false = box17503_0_gram752_left := by decide +kernel

private def box17503_0_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram752_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram752_right : Option (Grid 11) := box17503_0_gram752_rightRows.map Grid.ofRows
private theorem box17503_0_gram752_right_eq : splitChild? row17503Orientation.signs box17503_0_gram752_run0 0 0 1 10 (155628454705762) true = box17503_0_gram752_right := by decide +kernel

private def box17503_0_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram752_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a981438151a891a484a140a1a371))).map Grid.toRows)
private def box17503_0_gram753_run0 : Option (Grid 11) := box17503_0_gram753_run0Rows.map Grid.ofRows
private theorem box17503_0_gram753_run0_eq : (box17503_0_gram752_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a981438151a891a484a140a1a371)) = box17503_0_gram753_run0 := by decide +kernel

private def box17503_0_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram753_run0.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_0_gram753_run8 : Option (Grid 11) := box17503_0_gram753_run8Rows.map Grid.ofRows
private theorem box17503_0_gram753_run8_eq : (box17503_0_gram753_run0.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4)) = box17503_0_gram753_run8 := by decide +kernel

private theorem box17503_0_gram753_run : box17503_0_gram752_left.bind (run row17503Orientation.signs 14 0x91a451a454a1a98191a451a454a1a981438151a891a484a140a1a371) = box17503_0_gram753_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a451a454a1a98191a451a454a1a981438151a891a484a140a1a371 box17503_0_gram753_run0_eq (box17503_0_gram753_run8_eq)

private def box17503_0_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram753_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram753_left : Option (Grid 11) := box17503_0_gram753_leftRows.map Grid.ofRows
private theorem box17503_0_gram753_left_eq : splitChild? row17503Orientation.signs box17503_0_gram753_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram753_left := by decide +kernel

private def box17503_0_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram753_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram753_right : Option (Grid 11) := box17503_0_gram753_rightRows.map Grid.ofRows
private theorem box17503_0_gram753_right_eq : splitChild? row17503Orientation.signs box17503_0_gram753_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram753_right := by decide +kernel

private def box17503_0_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram753_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381a251a94153a891a851a891a484a1a981))).map Grid.toRows)
private def box17503_0_gram754_run0 : Option (Grid 11) := box17503_0_gram754_run0Rows.map Grid.ofRows
private theorem box17503_0_gram754_run0_eq : (box17503_0_gram753_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381a251a94153a891a851a891a484a1a981)) = box17503_0_gram754_run0 := by decide +kernel

private def box17503_0_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram754_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381))).map Grid.toRows)
private def box17503_0_gram754_run8 : Option (Grid 11) := box17503_0_gram754_run8Rows.map Grid.ofRows
private theorem box17503_0_gram754_run8_eq : (box17503_0_gram754_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381)) = box17503_0_gram754_run8 := by decide +kernel

private def box17503_0_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram754_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a8))).map Grid.toRows)
private def box17503_0_gram754_run16 : Option (Grid 11) := box17503_0_gram754_run16Rows.map Grid.ofRows
private theorem box17503_0_gram754_run16_eq : (box17503_0_gram754_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a8)) = box17503_0_gram754_run16 := by decide +kernel

private def box17503_0_gram754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram754_run16.bind (run row17503Orientation.signs 5 0x931093a891a4905292a1))).map Grid.toRows)
private def box17503_0_gram754_run24 : Option (Grid 11) := box17503_0_gram754_run24Rows.map Grid.ofRows
private theorem box17503_0_gram754_run24_eq : (box17503_0_gram754_run16.bind (run row17503Orientation.signs 5 0x931093a891a4905292a1)) = box17503_0_gram754_run24 := by decide +kernel

private theorem box17503_0_gram754_run : box17503_0_gram753_left.bind (run row17503Orientation.signs 29 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381a251a94153a891a851a891a484a1a981) = box17503_0_gram754_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381a251a94153a891a851a891a484a1a981 box17503_0_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381 box17503_0_gram754_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a8 box17503_0_gram754_run16_eq (box17503_0_gram754_run24_eq)))

def box17503_0_gram754 : Tree 11 := .close 29 0x931093a891a4905292a1a391a941903195a8a98591a4a94195a891a850a8a9859543504354a193814381a251a94153a891a851a891a484a1a981
private theorem box17503_0_gram754_checked : box17503_0_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram753_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram754_run (by decide +kernel)

private def box17503_0_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram753_right.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5a9859543504354a1938153a891a851a8))).map Grid.toRows)
private def box17503_0_gram755_run0 : Option (Grid 11) := box17503_0_gram755_run0Rows.map Grid.ofRows
private theorem box17503_0_gram755_run0_eq : (box17503_0_gram753_right.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5a9859543504354a1938153a891a851a8)) = box17503_0_gram755_run0 := by decide +kernel

private def box17503_0_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram755_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5))).map Grid.toRows)
private def box17503_0_gram755_run8 : Option (Grid 11) := box17503_0_gram755_run8Rows.map Grid.ofRows
private theorem box17503_0_gram755_run8_eq : (box17503_0_gram755_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5)) = box17503_0_gram755_run8 := by decide +kernel

private def box17503_0_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram755_run8.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8))).map Grid.toRows)
private def box17503_0_gram755_run16 : Option (Grid 11) := box17503_0_gram755_run16Rows.map Grid.ofRows
private theorem box17503_0_gram755_run16_eq : (box17503_0_gram755_run8.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8)) = box17503_0_gram755_run16 := by decide +kernel

private def box17503_0_gram755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram755_run16.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a941))).map Grid.toRows)
private def box17503_0_gram755_run24 : Option (Grid 11) := box17503_0_gram755_run24Rows.map Grid.ofRows
private theorem box17503_0_gram755_run24_eq : (box17503_0_gram755_run16.bind (run row17503Orientation.signs 8 0x90529231903195a893a850a891a4a3919381a941)) = box17503_0_gram755_run24 := by decide +kernel

private def box17503_0_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram755_run24.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_0_gram755_run32 : Option (Grid 11) := box17503_0_gram755_run32Rows.map Grid.ofRows
private theorem box17503_0_gram755_run32_eq : (box17503_0_gram755_run24.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_0_gram755_run32 := by decide +kernel

private theorem box17503_0_gram755_run : box17503_0_gram753_right.bind (run row17503Orientation.signs 34 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5a9859543504354a1938153a891a851a8) = box17503_0_gram755_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5a9859543504354a1938153a891a851a8 box17503_0_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5 box17503_0_gram755_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8 box17503_0_gram755_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90529231903195a893a850a891a4a3919381a941 box17503_0_gram755_run24_eq (box17503_0_gram755_run32_eq))))

def box17503_0_gram755 : Tree 11 := .close 34 0x90529231903195a893a850a891a4a3919381a94191a8a98591a4954393814381a94191a8a98591a4954384a19381438191a884a5a9859543504354a1938153a891a851a8
private theorem box17503_0_gram755_checked : box17503_0_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram753_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram755_run (by decide +kernel)

def box17503_0_gram753 : Tree 11 := .split 14 0x91a451a454a1a98191a451a454a1a981438151a891a484a140a1a371 8 10 (-77590166124593) box17503_0_gram754 box17503_0_gram755
private theorem box17503_0_gram753_checked : box17503_0_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram752_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram753_run box17503_0_gram753_left_eq box17503_0_gram753_right_eq box17503_0_gram754_checked box17503_0_gram755_checked

private def box17503_0_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram752_right.bind (run row17503Orientation.signs 8 0x954354a1938191a451a4504354a14381a94153a891a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_0_gram756_run0 : Option (Grid 11) := box17503_0_gram756_run0Rows.map Grid.ofRows
private theorem box17503_0_gram756_run0_eq : (box17503_0_gram752_right.bind (run row17503Orientation.signs 8 0x954354a1938191a451a4504354a14381a94153a891a851a891a451a484a140a1a081a371)) = box17503_0_gram756_run0 := by decide +kernel

private def box17503_0_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram756_run0.bind (run row17503Orientation.signs 8 0x954354a1938191a451a4504354a14381a94153a8))).map Grid.toRows)
private def box17503_0_gram756_run8 : Option (Grid 11) := box17503_0_gram756_run8Rows.map Grid.ofRows
private theorem box17503_0_gram756_run8_eq : (box17503_0_gram756_run0.bind (run row17503Orientation.signs 8 0x954354a1938191a451a4504354a14381a94153a8)) = box17503_0_gram756_run8 := by decide +kernel

private def box17503_0_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram756_run8.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_0_gram756_run16 : Option (Grid 11) := box17503_0_gram756_run16Rows.map Grid.ofRows
private theorem box17503_0_gram756_run16_eq : (box17503_0_gram756_run8.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_0_gram756_run16 := by decide +kernel

private theorem box17503_0_gram756_run : box17503_0_gram752_right.bind (run row17503Orientation.signs 18 0x954354a1938191a451a4504354a14381a94153a891a851a891a451a484a140a1a081a371) = box17503_0_gram756_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x954354a1938191a451a4504354a14381a94153a891a851a891a451a484a140a1a081a371 box17503_0_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x954354a1938191a451a4504354a14381a94153a8 box17503_0_gram756_run8_eq (box17503_0_gram756_run16_eq))

private def box17503_0_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram756_run16 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram756_left : Option (Grid 11) := box17503_0_gram756_leftRows.map Grid.ofRows
private theorem box17503_0_gram756_left_eq : splitChild? row17503Orientation.signs box17503_0_gram756_run16 0 0 8 10 (-77590166124593) false = box17503_0_gram756_left := by decide +kernel

private def box17503_0_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram756_run16 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram756_right : Option (Grid 11) := box17503_0_gram756_rightRows.map Grid.ofRows
private theorem box17503_0_gram756_right_eq : splitChild? row17503Orientation.signs box17503_0_gram756_run16 0 0 8 10 (-77590166124593) true = box17503_0_gram756_right := by decide +kernel

private def box17503_0_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram756_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a8))).map Grid.toRows)
private def box17503_0_gram757_run0 : Option (Grid 11) := box17503_0_gram757_run0Rows.map Grid.ofRows
private theorem box17503_0_gram757_run0_eq : (box17503_0_gram756_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a8)) = box17503_0_gram757_run0 := by decide +kernel

private def box17503_0_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram757_run0.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_0_gram757_run8 : Option (Grid 11) := box17503_0_gram757_run8Rows.map Grid.ofRows
private theorem box17503_0_gram757_run8_eq : (box17503_0_gram757_run0.bind (run row17503Orientation.signs 1 0xa194)) = box17503_0_gram757_run8 := by decide +kernel

private theorem box17503_0_gram757_run : box17503_0_gram756_left.bind (run row17503Orientation.signs 9 0xa19491a8a985954354a1938153a891a851a8) = box17503_0_gram757_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa19491a8a985954354a1938153a891a851a8 box17503_0_gram757_run0_eq (box17503_0_gram757_run8_eq)

def box17503_0_gram757 : Tree 11 := .close 9 0xa19491a8a985954354a1938153a891a851a8
private theorem box17503_0_gram757_checked : box17503_0_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram756_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram757_run (by decide +kernel)

private def box17503_0_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram756_right.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a8a98591a4954354a1938153a891a851a850a8a985))).map Grid.toRows)
private def box17503_0_gram758_run0 : Option (Grid 11) := box17503_0_gram758_run0Rows.map Grid.ofRows
private theorem box17503_0_gram758_run0_eq : (box17503_0_gram756_right.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a8a98591a4954354a1938153a891a851a850a8a985)) = box17503_0_gram758_run0 := by decide +kernel

private def box17503_0_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram758_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a8a98591a4))).map Grid.toRows)
private def box17503_0_gram758_run8 : Option (Grid 11) := box17503_0_gram758_run8Rows.map Grid.ofRows
private theorem box17503_0_gram758_run8_eq : (box17503_0_gram758_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a8a98591a4)) = box17503_0_gram758_run8 := by decide +kernel

private def box17503_0_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram758_run8.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_0_gram758_run16 : Option (Grid 11) := box17503_0_gram758_run16Rows.map Grid.ofRows
private theorem box17503_0_gram758_run16_eq : (box17503_0_gram758_run8.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_0_gram758_run16 := by decide +kernel

private theorem box17503_0_gram758_run : box17503_0_gram756_right.bind (run row17503Orientation.signs 18 0x90529231903195a893a891a4a94191a8a98591a4954354a1938153a891a851a850a8a985) = box17503_0_gram758_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90529231903195a893a891a4a94191a8a98591a4954354a1938153a891a851a850a8a985 box17503_0_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90529231903195a893a891a4a94191a8a98591a4 box17503_0_gram758_run8_eq (box17503_0_gram758_run16_eq))

def box17503_0_gram758 : Tree 11 := .close 18 0x90529231903195a893a891a4a94191a8a98591a4954354a1938153a891a851a850a8a985
private theorem box17503_0_gram758_checked : box17503_0_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram756_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram758_run (by decide +kernel)

def box17503_0_gram756 : Tree 11 := .split 18 0x954354a1938191a451a4504354a14381a94153a891a851a891a451a484a140a1a081a371 8 10 (-77590166124593) box17503_0_gram757 box17503_0_gram758
private theorem box17503_0_gram756_checked : box17503_0_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram756_run box17503_0_gram756_left_eq box17503_0_gram756_right_eq box17503_0_gram757_checked box17503_0_gram758_checked

def box17503_0_gram752 : Tree 11 := .split 1 0x8031 1 10 (155628454705762) box17503_0_gram753 box17503_0_gram756
private theorem box17503_0_gram752_checked : box17503_0_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram752_run box17503_0_gram752_left_eq box17503_0_gram752_right_eq box17503_0_gram753_checked box17503_0_gram756_checked

private def box17503_0_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram751_right.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031))).map Grid.toRows)
private def box17503_0_gram759_run0 : Option (Grid 11) := box17503_0_gram759_run0Rows.map Grid.ofRows
private theorem box17503_0_gram759_run0_eq : (box17503_0_gram751_right.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031)) = box17503_0_gram759_run0 := by decide +kernel

private def box17503_0_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram759_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381))).map Grid.toRows)
private def box17503_0_gram759_run8 : Option (Grid 11) := box17503_0_gram759_run8Rows.map Grid.ofRows
private theorem box17503_0_gram759_run8_eq : (box17503_0_gram759_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381)) = box17503_0_gram759_run8 := by decide +kernel

private def box17503_0_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram759_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381))).map Grid.toRows)
private def box17503_0_gram759_run16 : Option (Grid 11) := box17503_0_gram759_run16Rows.map Grid.ofRows
private theorem box17503_0_gram759_run16_eq : (box17503_0_gram759_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381)) = box17503_0_gram759_run16 := by decide +kernel

private def box17503_0_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram759_run16.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a941))).map Grid.toRows)
private def box17503_0_gram759_run24 : Option (Grid 11) := box17503_0_gram759_run24Rows.map Grid.ofRows
private theorem box17503_0_gram759_run24_eq : (box17503_0_gram759_run16.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a941)) = box17503_0_gram759_run24 := by decide +kernel

private def box17503_0_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram759_run24.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a9419031))).map Grid.toRows)
private def box17503_0_gram759_run32 : Option (Grid 11) := box17503_0_gram759_run32Rows.map Grid.ofRows
private theorem box17503_0_gram759_run32_eq : (box17503_0_gram759_run24.bind (run row17503Orientation.signs 8 0x931093a891a4a194905292a1a251a9419031)) = box17503_0_gram759_run32 := by decide +kernel

private def box17503_0_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram759_run32.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_0_gram759_run40 : Option (Grid 11) := box17503_0_gram759_run40Rows.map Grid.ofRows
private theorem box17503_0_gram759_run40_eq : (box17503_0_gram759_run32.bind (run row17503Orientation.signs 1 0x9310)) = box17503_0_gram759_run40 := by decide +kernel

private theorem box17503_0_gram759_run : box17503_0_gram751_right.bind (run row17503Orientation.signs 41 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031) = box17503_0_gram759_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031 box17503_0_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381 box17503_0_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381 box17503_0_gram759_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a941 box17503_0_gram759_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a891a4a194905292a1a251a9419031 box17503_0_gram759_run32_eq (box17503_0_gram759_run40_eq)))))

def box17503_0_gram759 : Tree 11 := .close 41 0x931093a891a4a194905292a1a251a941903195a893a891a8a1985198a98591a4a94195a891a850a8a98591a4954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031
private theorem box17503_0_gram759_checked : box17503_0_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram751_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram759_run (by decide +kernel)

def box17503_0_gram751 : Tree 11 := .split 1 0x51a4 1 8 (169508286910362) box17503_0_gram752 box17503_0_gram759
private theorem box17503_0_gram751_checked : box17503_0_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram750_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram751_run box17503_0_gram751_left_eq box17503_0_gram751_right_eq box17503_0_gram752_checked box17503_0_gram759_checked

private theorem box17503_0_gram760_run : box17503_0_gram750_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram750_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram750_right

private def box17503_0_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram750_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram760_left : Option (Grid 11) := box17503_0_gram760_leftRows.map Grid.ofRows
private theorem box17503_0_gram760_left_eq : splitChild? row17503Orientation.signs box17503_0_gram750_right 0 0 1 8 (169508286910362) false = box17503_0_gram760_left := by decide +kernel

private def box17503_0_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram750_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram760_right : Option (Grid 11) := box17503_0_gram760_rightRows.map Grid.ofRows
private theorem box17503_0_gram760_right_eq : splitChild? row17503Orientation.signs box17503_0_gram750_right 0 0 1 8 (169508286910362) true = box17503_0_gram760_right := by decide +kernel

private def box17503_0_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram760_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram761_run0 : Option (Grid 11) := box17503_0_gram761_run0Rows.map Grid.ofRows
private theorem box17503_0_gram761_run0_eq : (box17503_0_gram760_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram761_run0 := by decide +kernel

private theorem box17503_0_gram761_run : box17503_0_gram760_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram761_run0 :=
  box17503_0_gram761_run0_eq

private def box17503_0_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram761_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram761_left : Option (Grid 11) := box17503_0_gram761_leftRows.map Grid.ofRows
private theorem box17503_0_gram761_left_eq : splitChild? row17503Orientation.signs box17503_0_gram761_run0 0 0 1 10 (155628454705762) false = box17503_0_gram761_left := by decide +kernel

private def box17503_0_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram761_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram761_right : Option (Grid 11) := box17503_0_gram761_rightRows.map Grid.ofRows
private theorem box17503_0_gram761_right_eq : splitChild? row17503Orientation.signs box17503_0_gram761_run0 0 0 1 10 (155628454705762) true = box17503_0_gram761_right := by decide +kernel

private def box17503_0_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram761_left.bind (run row17503Orientation.signs 8 0x903191a4a94191a491839381a94191a491839381a94191a491839381a9419183938191a451a440a1a371))).map Grid.toRows)
private def box17503_0_gram762_run0 : Option (Grid 11) := box17503_0_gram762_run0Rows.map Grid.ofRows
private theorem box17503_0_gram762_run0_eq : (box17503_0_gram761_left.bind (run row17503Orientation.signs 8 0x903191a4a94191a491839381a94191a491839381a94191a491839381a9419183938191a451a440a1a371)) = box17503_0_gram762_run0 := by decide +kernel

private def box17503_0_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram762_run0.bind (run row17503Orientation.signs 8 0x903191a4a94191a491839381a94191a491839381a94191a49183))).map Grid.toRows)
private def box17503_0_gram762_run8 : Option (Grid 11) := box17503_0_gram762_run8Rows.map Grid.ofRows
private theorem box17503_0_gram762_run8_eq : (box17503_0_gram762_run0.bind (run row17503Orientation.signs 8 0x903191a4a94191a491839381a94191a491839381a94191a49183)) = box17503_0_gram762_run8 := by decide +kernel

private def box17503_0_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram762_run8.bind (run row17503Orientation.signs 5 0x903191a4a94191a49183))).map Grid.toRows)
private def box17503_0_gram762_run16 : Option (Grid 11) := box17503_0_gram762_run16Rows.map Grid.ofRows
private theorem box17503_0_gram762_run16_eq : (box17503_0_gram762_run8.bind (run row17503Orientation.signs 5 0x903191a4a94191a49183)) = box17503_0_gram762_run16 := by decide +kernel

private theorem box17503_0_gram762_run : box17503_0_gram761_left.bind (run row17503Orientation.signs 21 0x903191a4a94191a491839381a94191a491839381a94191a491839381a9419183938191a451a440a1a371) = box17503_0_gram762_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x903191a4a94191a491839381a94191a491839381a94191a491839381a9419183938191a451a440a1a371 box17503_0_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x903191a4a94191a491839381a94191a491839381a94191a49183 box17503_0_gram762_run8_eq (box17503_0_gram762_run16_eq))

private def box17503_0_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram762_run16 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram762_left : Option (Grid 11) := box17503_0_gram762_leftRows.map Grid.ofRows
private theorem box17503_0_gram762_left_eq : splitChild? row17503Orientation.signs box17503_0_gram762_run16 0 0 8 10 (-51577403264203) false = box17503_0_gram762_left := by decide +kernel

private def box17503_0_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram762_run16 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram762_right : Option (Grid 11) := box17503_0_gram762_rightRows.map Grid.ofRows
private theorem box17503_0_gram762_right_eq : splitChild? row17503Orientation.signs box17503_0_gram762_run16 0 0 8 10 (-51577403264203) true = box17503_0_gram762_right := by decide +kernel

private def box17503_0_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram762_left.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985954354a143814081a25153a851a884a1))).map Grid.toRows)
private def box17503_0_gram763_run0 : Option (Grid 11) := box17503_0_gram763_run0Rows.map Grid.ofRows
private theorem box17503_0_gram763_run0_eq : (box17503_0_gram762_left.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985954354a143814081a25153a851a884a1)) = box17503_0_gram763_run0 := by decide +kernel

private def box17503_0_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run0.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985))).map Grid.toRows)
private def box17503_0_gram763_run8 : Option (Grid 11) := box17503_0_gram763_run8Rows.map Grid.ofRows
private theorem box17503_0_gram763_run8_eq : (box17503_0_gram763_run0.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985)) = box17503_0_gram763_run8 := by decide +kernel

private def box17503_0_gram763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run8.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543))).map Grid.toRows)
private def box17503_0_gram763_run16 : Option (Grid 11) := box17503_0_gram763_run16Rows.map Grid.ofRows
private theorem box17503_0_gram763_run16_eq : (box17503_0_gram763_run8.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543)) = box17503_0_gram763_run16 := by decide +kernel

private def box17503_0_gram763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run16.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381))).map Grid.toRows)
private def box17503_0_gram763_run24 : Option (Grid 11) := box17503_0_gram763_run24Rows.map Grid.ofRows
private theorem box17503_0_gram763_run24_eq : (box17503_0_gram763_run16.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381)) = box17503_0_gram763_run24 := by decide +kernel

private def box17503_0_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run24.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a4))).map Grid.toRows)
private def box17503_0_gram763_run32 : Option (Grid 11) := box17503_0_gram763_run32Rows.map Grid.ofRows
private theorem box17503_0_gram763_run32_eq : (box17503_0_gram763_run24.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a4)) = box17503_0_gram763_run32 := by decide +kernel

private def box17503_0_gram763_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run32.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a85098))).map Grid.toRows)
private def box17503_0_gram763_run40 : Option (Grid 11) := box17503_0_gram763_run40Rows.map Grid.ofRows
private theorem box17503_0_gram763_run40_eq : (box17503_0_gram763_run32.bind (run row17503Orientation.signs 8 0x3091938191809130931093a891a4905292a1a391a98195a893a850a85098)) = box17503_0_gram763_run40 := by decide +kernel

private def box17503_0_gram763_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram763_run40.bind (run row17503Orientation.signs 7 0x3091938191809130931093a891a4))).map Grid.toRows)
private def box17503_0_gram763_run48 : Option (Grid 11) := box17503_0_gram763_run48Rows.map Grid.ofRows
private theorem box17503_0_gram763_run48_eq : (box17503_0_gram763_run40.bind (run row17503Orientation.signs 7 0x3091938191809130931093a891a4)) = box17503_0_gram763_run48 := by decide +kernel

private theorem box17503_0_gram763_run : box17503_0_gram762_left.bind (run row17503Orientation.signs 55 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985954354a143814081a25153a851a884a1) = box17503_0_gram763_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985954354a143814081a25153a851a884a1 box17503_0_gram763_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985 box17503_0_gram763_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543 box17503_0_gram763_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381 box17503_0_gram763_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a4 box17503_0_gram763_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x3091938191809130931093a891a4905292a1a391a98195a893a850a85098 box17503_0_gram763_run40_eq (box17503_0_gram763_run48_eq))))))

def box17503_0_gram763 : Tree 11 := .close 55 0x3091938191809130931093a891a4905292a1a391a98195a893a850a8509891a4905292a1a981903195a8a98591a45043a98195a8a98591a49543a9819381a98591a495439381a98591a491839543a981938191a4a9859543938191a4a985954354a143814081a25153a851a884a1
private theorem box17503_0_gram763_checked : box17503_0_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram762_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram763_run (by decide +kernel)

private def box17503_0_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram762_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_0_gram764_run0 : Option (Grid 11) := box17503_0_gram764_run0Rows.map Grid.ofRows
private theorem box17503_0_gram764_run0_eq : (box17503_0_gram762_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a081)) = box17503_0_gram764_run0 := by decide +kernel

private def box17503_0_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram764_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_0_gram764_run8 : Option (Grid 11) := box17503_0_gram764_run8Rows.map Grid.ofRows
private theorem box17503_0_gram764_run8_eq : (box17503_0_gram764_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_0_gram764_run8 := by decide +kernel

private theorem box17503_0_gram764_run : box17503_0_gram762_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a054a1a25153a851a884a1a081) = box17503_0_gram764_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a054a1a25153a851a884a1a081 box17503_0_gram764_run0_eq (box17503_0_gram764_run8_eq)

private def box17503_0_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram764_run8 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram764_left : Option (Grid 11) := box17503_0_gram764_leftRows.map Grid.ofRows
private theorem box17503_0_gram764_left_eq : splitChild? row17503Orientation.signs box17503_0_gram764_run8 0 0 1 8 (156938630867369) false = box17503_0_gram764_left := by decide +kernel

private def box17503_0_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram764_run8 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram764_right : Option (Grid 11) := box17503_0_gram764_rightRows.map Grid.ofRows
private theorem box17503_0_gram764_right_eq : splitChild? row17503Orientation.signs box17503_0_gram764_run8 0 0 1 8 (156938630867369) true = box17503_0_gram764_right := by decide +kernel

private def box17503_0_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram764_left.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381a0818031))).map Grid.toRows)
private def box17503_0_gram765_run0 : Option (Grid 11) := box17503_0_gram765_run0Rows.map Grid.ofRows
private theorem box17503_0_gram765_run0_eq : (box17503_0_gram764_left.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381a0818031)) = box17503_0_gram765_run0 := by decide +kernel

private def box17503_0_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram765_run0.bind (run row17503Orientation.signs 3 0x809490524081))).map Grid.toRows)
private def box17503_0_gram765_run8 : Option (Grid 11) := box17503_0_gram765_run8Rows.map Grid.ofRows
private theorem box17503_0_gram765_run8_eq : (box17503_0_gram765_run0.bind (run row17503Orientation.signs 3 0x809490524081)) = box17503_0_gram765_run8 := by decide +kernel

private theorem box17503_0_gram765_run : box17503_0_gram764_left.bind (run row17503Orientation.signs 11 0x80949052408150a89285954384a193814381a0818031) = box17503_0_gram765_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x80949052408150a89285954384a193814381a0818031 box17503_0_gram765_run0_eq (box17503_0_gram765_run8_eq)

def box17503_0_gram765 : Tree 11 := .close 11 0x80949052408150a89285954384a193814381a0818031
private theorem box17503_0_gram765_checked : box17503_0_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram764_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram765_run (by decide +kernel)

private def box17503_0_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram764_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a39183954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram766_run0 : Option (Grid 11) := box17503_0_gram766_run0Rows.map Grid.ofRows
private theorem box17503_0_gram766_run0_eq : (box17503_0_gram764_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a39183954384a1a38193814381a0818031)) = box17503_0_gram766_run0 := by decide +kernel

private def box17503_0_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram766_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a3))).map Grid.toRows)
private def box17503_0_gram766_run8 : Option (Grid 11) := box17503_0_gram766_run8Rows.map Grid.ofRows
private theorem box17503_0_gram766_run8_eq : (box17503_0_gram766_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a3)) = box17503_0_gram766_run8 := by decide +kernel

private def box17503_0_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram766_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a0))).map Grid.toRows)
private def box17503_0_gram766_run16 : Option (Grid 11) := box17503_0_gram766_run16Rows.map Grid.ofRows
private theorem box17503_0_gram766_run16_eq : (box17503_0_gram766_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a0)) = box17503_0_gram766_run16 := by decide +kernel

private def box17503_0_gram766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram766_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a94395439762))).map Grid.toRows)
private def box17503_0_gram766_run24 : Option (Grid 11) := box17503_0_gram766_run24Rows.map Grid.ofRows
private theorem box17503_0_gram766_run24_eq : (box17503_0_gram766_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4a94395439762)) = box17503_0_gram766_run24 := by decide +kernel

private def box17503_0_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram766_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_0_gram766_run32 : Option (Grid 11) := box17503_0_gram766_run32Rows.map Grid.ofRows
private theorem box17503_0_gram766_run32_eq : (box17503_0_gram766_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_0_gram766_run32 := by decide +kernel

private theorem box17503_0_gram766_run : box17503_0_gram764_right.bind (run row17503Orientation.signs 35 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a39183954384a1a38193814381a0818031) = box17503_0_gram766_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a39183954384a1a38193814381a0818031 box17503_0_gram766_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a3 box17503_0_gram766_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a0 box17503_0_gram766_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285928597a491a4a94395439762 box17503_0_gram766_run24_eq (box17503_0_gram766_run32_eq))))

def box17503_0_gram766 : Tree 11 := .close 35 0x21a7219772969276a285928597a491a4a9439543976274a154a1938143817451725182a021a075a853a851a87296a9859285918487a39183954384a1a38193814381a0818031
private theorem box17503_0_gram766_checked : box17503_0_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram764_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram766_run (by decide +kernel)

def box17503_0_gram764 : Tree 11 := .split 10 0xa28582a0a28582a054a1a25153a851a884a1a081 1 8 (156938630867369) box17503_0_gram765 box17503_0_gram766
private theorem box17503_0_gram764_checked : box17503_0_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram764_run box17503_0_gram764_left_eq box17503_0_gram764_right_eq box17503_0_gram765_checked box17503_0_gram766_checked

def box17503_0_gram762 : Tree 11 := .split 21 0x903191a4a94191a491839381a94191a491839381a94191a491839381a9419183938191a451a440a1a371 8 10 (-51577403264203) box17503_0_gram763 box17503_0_gram764
private theorem box17503_0_gram762_checked : box17503_0_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram762_run box17503_0_gram762_left_eq box17503_0_gram762_right_eq box17503_0_gram763_checked box17503_0_gram764_checked

private def box17503_0_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram761_right.bind (run row17503Orientation.signs 8 0x51a491a49381a94191a491839381a371))).map Grid.toRows)
private def box17503_0_gram767_run0 : Option (Grid 11) := box17503_0_gram767_run0Rows.map Grid.ofRows
private theorem box17503_0_gram767_run0_eq : (box17503_0_gram761_right.bind (run row17503Orientation.signs 8 0x51a491a49381a94191a491839381a371)) = box17503_0_gram767_run0 := by decide +kernel

private theorem box17503_0_gram767_run : box17503_0_gram761_right.bind (run row17503Orientation.signs 8 0x51a491a49381a94191a491839381a371) = box17503_0_gram767_run0 :=
  box17503_0_gram767_run0_eq

private def box17503_0_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram767_run0 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram767_left : Option (Grid 11) := box17503_0_gram767_leftRows.map Grid.ofRows
private theorem box17503_0_gram767_left_eq : splitChild? row17503Orientation.signs box17503_0_gram767_run0 0 0 8 10 (-51577403264203) false = box17503_0_gram767_left := by decide +kernel

private def box17503_0_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram767_run0 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram767_right : Option (Grid 11) := box17503_0_gram767_rightRows.map Grid.ofRows
private theorem box17503_0_gram767_right_eq : splitChild? row17503Orientation.signs box17503_0_gram767_run0 0 0 8 10 (-51577403264203) true = box17503_0_gram767_right := by decide +kernel

private def box17503_0_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram767_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a454a1a94153a891a851a884a140a1a081))).map Grid.toRows)
private def box17503_0_gram768_run0 : Option (Grid 11) := box17503_0_gram768_run0Rows.map Grid.ofRows
private theorem box17503_0_gram768_run0_eq : (box17503_0_gram767_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a454a1a94153a891a851a884a140a1a081)) = box17503_0_gram768_run0 := by decide +kernel

private def box17503_0_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram768_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a4))).map Grid.toRows)
private def box17503_0_gram768_run8 : Option (Grid 11) := box17503_0_gram768_run8Rows.map Grid.ofRows
private theorem box17503_0_gram768_run8_eq : (box17503_0_gram768_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a4)) = box17503_0_gram768_run8 := by decide +kernel

private def box17503_0_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram768_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a4))).map Grid.toRows)
private def box17503_0_gram768_run16 : Option (Grid 11) := box17503_0_gram768_run16Rows.map Grid.ofRows
private theorem box17503_0_gram768_run16_eq : (box17503_0_gram768_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a4)) = box17503_0_gram768_run16 := by decide +kernel

private def box17503_0_gram768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram768_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4))).map Grid.toRows)
private def box17503_0_gram768_run24 : Option (Grid 11) := box17503_0_gram768_run24Rows.map Grid.ofRows
private theorem box17503_0_gram768_run24_eq : (box17503_0_gram768_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4)) = box17503_0_gram768_run24 := by decide +kernel

private def box17503_0_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram768_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8))).map Grid.toRows)
private def box17503_0_gram768_run32 : Option (Grid 11) := box17503_0_gram768_run32Rows.map Grid.ofRows
private theorem box17503_0_gram768_run32_eq : (box17503_0_gram768_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8)) = box17503_0_gram768_run32 := by decide +kernel

private def box17503_0_gram768_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram768_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a94192319031))).map Grid.toRows)
private def box17503_0_gram768_run40 : Option (Grid 11) := box17503_0_gram768_run40Rows.map Grid.ofRows
private theorem box17503_0_gram768_run40_eq : (box17503_0_gram768_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a94192319031)) = box17503_0_gram768_run40 := by decide +kernel

private theorem box17503_0_gram768_run : box17503_0_gram767_left.bind (run row17503Orientation.signs 48 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a454a1a94153a891a851a884a140a1a081) = box17503_0_gram768_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a454a1a94153a891a851a884a140a1a081 box17503_0_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a4 box17503_0_gram768_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a4 box17503_0_gram768_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4 box17503_0_gram768_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8 box17503_0_gram768_run32_eq (box17503_0_gram768_run40_eq)))))

def box17503_0_gram768 : Tree 11 := .close 48 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a4954393814381a94191a850a8a98591a49543504384a193814381a94184a591a454a1a94153a891a851a884a140a1a081
private theorem box17503_0_gram768_checked : box17503_0_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram767_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram768_run (by decide +kernel)

private def box17503_0_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram767_right.bind (run row17503Orientation.signs 8 0x91a4a941918354a1a25153a851a884a1))).map Grid.toRows)
private def box17503_0_gram769_run0 : Option (Grid 11) := box17503_0_gram769_run0Rows.map Grid.ofRows
private theorem box17503_0_gram769_run0_eq : (box17503_0_gram767_right.bind (run row17503Orientation.signs 8 0x91a4a941918354a1a25153a851a884a1)) = box17503_0_gram769_run0 := by decide +kernel

private theorem box17503_0_gram769_run : box17503_0_gram767_right.bind (run row17503Orientation.signs 8 0x91a4a941918354a1a25153a851a884a1) = box17503_0_gram769_run0 :=
  box17503_0_gram769_run0_eq

private def box17503_0_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram769_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram769_left : Option (Grid 11) := box17503_0_gram769_leftRows.map Grid.ofRows
private theorem box17503_0_gram769_left_eq : splitChild? row17503Orientation.signs box17503_0_gram769_run0 0 0 1 8 (156938630867369) false = box17503_0_gram769_left := by decide +kernel

private def box17503_0_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram769_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram769_right : Option (Grid 11) := box17503_0_gram769_rightRows.map Grid.ofRows
private theorem box17503_0_gram769_right_eq : splitChild? row17503Orientation.signs box17503_0_gram769_run0 0 0 1 8 (156938630867369) true = box17503_0_gram769_right := by decide +kernel

private def box17503_0_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram769_left.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram770_run0 : Option (Grid 11) := box17503_0_gram770_run0Rows.map Grid.ofRows
private theorem box17503_0_gram770_run0_eq : (box17503_0_gram769_left.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943954384a140a1a38193814381a0818031)) = box17503_0_gram770_run0 := by decide +kernel

private def box17503_0_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram770_run0.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943))).map Grid.toRows)
private def box17503_0_gram770_run8 : Option (Grid 11) := box17503_0_gram770_run8Rows.map Grid.ofRows
private theorem box17503_0_gram770_run8_eq : (box17503_0_gram770_run0.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943)) = box17503_0_gram770_run8 := by decide +kernel

private def box17503_0_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram770_run8.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a02150))).map Grid.toRows)
private def box17503_0_gram770_run16 : Option (Grid 11) := box17503_0_gram770_run16Rows.map Grid.ofRows
private theorem box17503_0_gram770_run16_eq : (box17503_0_gram770_run8.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a02150)) = box17503_0_gram770_run16 := by decide +kernel

private def box17503_0_gram770_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram770_run16.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285))).map Grid.toRows)
private def box17503_0_gram770_run24 : Option (Grid 11) := box17503_0_gram770_run24Rows.map Grid.ofRows
private theorem box17503_0_gram770_run24_eq : (box17503_0_gram770_run16.bind (run row17503Orientation.signs 8 0x7032729132919721324072302130321032a993a842987296a285)) = box17503_0_gram770_run24 := by decide +kernel

private def box17503_0_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram770_run24.bind (run row17503Orientation.signs 5 0x70327291329197213240))).map Grid.toRows)
private def box17503_0_gram770_run32 : Option (Grid 11) := box17503_0_gram770_run32Rows.map Grid.ofRows
private theorem box17503_0_gram770_run32_eq : (box17503_0_gram770_run24.bind (run row17503Orientation.signs 5 0x70327291329197213240)) = box17503_0_gram770_run32 := by decide +kernel

private theorem box17503_0_gram770_run : box17503_0_gram769_left.bind (run row17503Orientation.signs 37 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943954384a140a1a38193814381a0818031) = box17503_0_gram770_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943954384a140a1a38193814381a0818031 box17503_0_gram770_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943 box17503_0_gram770_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a02150 box17503_0_gram770_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x7032729132919721324072302130321032a993a842987296a285 box17503_0_gram770_run24_eq (box17503_0_gram770_run32_eq))))

def box17503_0_gram770 : Tree 11 := .close 37 0x7032729132919721324072302130321032a993a842987296a285928591a4a943954354a1425182a0215093a853a851a870a850a8a98587a3a943954384a140a1a38193814381a0818031
private theorem box17503_0_gram770_checked : box17503_0_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram769_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram770_run (by decide +kernel)

private def box17503_0_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram769_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram771_run0 : Option (Grid 11) := box17503_0_gram771_run0Rows.map Grid.ofRows
private theorem box17503_0_gram771_run0_eq : (box17503_0_gram769_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985a943954384a1a38193814381a0818031)) = box17503_0_gram771_run0 := by decide +kernel

private def box17503_0_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram771_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985))).map Grid.toRows)
private def box17503_0_gram771_run8 : Option (Grid 11) := box17503_0_gram771_run8Rows.map Grid.ofRows
private theorem box17503_0_gram771_run8_eq : (box17503_0_gram771_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985)) = box17503_0_gram771_run8 := by decide +kernel

private def box17503_0_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram771_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a2859285))).map Grid.toRows)
private def box17503_0_gram771_run16 : Option (Grid 11) := box17503_0_gram771_run16Rows.map Grid.ofRows
private theorem box17503_0_gram771_run16_eq : (box17503_0_gram771_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821988295a985a2859285)) = box17503_0_gram771_run16 := by decide +kernel

private def box17503_0_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram771_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_0_gram771_run24 : Option (Grid 11) := box17503_0_gram771_run24Rows.map Grid.ofRows
private theorem box17503_0_gram771_run24_eq : (box17503_0_gram771_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_0_gram771_run24 := by decide +kernel

private theorem box17503_0_gram771_run : box17503_0_gram769_right.bind (run row17503Orientation.signs 25 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985a943954384a1a38193814381a0818031) = box17503_0_gram771_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985a943954384a1a38193814381a0818031 box17503_0_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985 box17503_0_gram771_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a821988295a985a2859285 box17503_0_gram771_run16_eq (box17503_0_gram771_run24_eq)))

def box17503_0_gram771 : Tree 11 := .close 25 0x321032a921a993a821988295a985a285928591a49183a943438182a095a893a8a985a943954384a1a38193814381a0818031
private theorem box17503_0_gram771_checked : box17503_0_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram769_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram771_run (by decide +kernel)

def box17503_0_gram769 : Tree 11 := .split 8 0x91a4a941918354a1a25153a851a884a1 1 8 (156938630867369) box17503_0_gram770 box17503_0_gram771
private theorem box17503_0_gram769_checked : box17503_0_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram767_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram769_run box17503_0_gram769_left_eq box17503_0_gram769_right_eq box17503_0_gram770_checked box17503_0_gram771_checked

def box17503_0_gram767 : Tree 11 := .split 8 0x51a491a49381a94191a491839381a371 8 10 (-51577403264203) box17503_0_gram768 box17503_0_gram769
private theorem box17503_0_gram767_checked : box17503_0_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram761_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram767_run box17503_0_gram767_left_eq box17503_0_gram767_right_eq box17503_0_gram768_checked box17503_0_gram769_checked

def box17503_0_gram761 : Tree 11 := .split 1 0x8031 1 10 (155628454705762) box17503_0_gram762 box17503_0_gram767
private theorem box17503_0_gram761_checked : box17503_0_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram760_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram761_run box17503_0_gram761_left_eq box17503_0_gram761_right_eq box17503_0_gram762_checked box17503_0_gram767_checked

private def box17503_0_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram760_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a891a4a94191a451a491839381a94191a851a891a4438184318031))).map Grid.toRows)
private def box17503_0_gram772_run0 : Option (Grid 11) := box17503_0_gram772_run0Rows.map Grid.ofRows
private theorem box17503_0_gram772_run0_eq : (box17503_0_gram760_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a891a4a94191a451a491839381a94191a851a891a4438184318031)) = box17503_0_gram772_run0 := by decide +kernel

private def box17503_0_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram772_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a891a4a94191a451a49183))).map Grid.toRows)
private def box17503_0_gram772_run8 : Option (Grid 11) := box17503_0_gram772_run8Rows.map Grid.ofRows
private theorem box17503_0_gram772_run8_eq : (box17503_0_gram772_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a891a4a94191a451a49183)) = box17503_0_gram772_run8 := by decide +kernel

private def box17503_0_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram772_run8.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram772_run16 : Option (Grid 11) := box17503_0_gram772_run16Rows.map Grid.ofRows
private theorem box17503_0_gram772_run16_eq : (box17503_0_gram772_run8.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram772_run16 := by decide +kernel

private theorem box17503_0_gram772_run : box17503_0_gram760_right.bind (run row17503Orientation.signs 17 0x51a4918354a193a891a4a94191a451a491839381a94191a851a891a4438184318031) = box17503_0_gram772_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a4918354a193a891a4a94191a451a491839381a94191a851a891a4438184318031 box17503_0_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a4918354a193a891a4a94191a451a49183 box17503_0_gram772_run8_eq (box17503_0_gram772_run16_eq))

private def box17503_0_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram772_run16 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram772_left : Option (Grid 11) := box17503_0_gram772_leftRows.map Grid.ofRows
private theorem box17503_0_gram772_left_eq : splitChild? row17503Orientation.signs box17503_0_gram772_run16 0 0 1 10 (155628454705762) false = box17503_0_gram772_left := by decide +kernel

private def box17503_0_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram772_run16 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram772_right : Option (Grid 11) := box17503_0_gram772_rightRows.map Grid.ofRows
private theorem box17503_0_gram772_right_eq : splitChild? row17503Orientation.signs box17503_0_gram772_run16 0 0 1 10 (155628454705762) true = box17503_0_gram772_right := by decide +kernel

private def box17503_0_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram772_left.bind (run row17503Orientation.signs 8 0x54a151a454a193a853a851a840a1a371a941))).map Grid.toRows)
private def box17503_0_gram773_run0 : Option (Grid 11) := box17503_0_gram773_run0Rows.map Grid.ofRows
private theorem box17503_0_gram773_run0_eq : (box17503_0_gram772_left.bind (run row17503Orientation.signs 8 0x54a151a454a193a853a851a840a1a371a941)) = box17503_0_gram773_run0 := by decide +kernel

private def box17503_0_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram773_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_0_gram773_run8 : Option (Grid 11) := box17503_0_gram773_run8Rows.map Grid.ofRows
private theorem box17503_0_gram773_run8_eq : (box17503_0_gram773_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_0_gram773_run8 := by decide +kernel

private theorem box17503_0_gram773_run : box17503_0_gram772_left.bind (run row17503Orientation.signs 9 0x54a151a454a193a853a851a840a1a371a941) = box17503_0_gram773_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a151a454a193a853a851a840a1a371a941 box17503_0_gram773_run0_eq (box17503_0_gram773_run8_eq)

private def box17503_0_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram773_run8 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram773_left : Option (Grid 11) := box17503_0_gram773_leftRows.map Grid.ofRows
private theorem box17503_0_gram773_left_eq : splitChild? row17503Orientation.signs box17503_0_gram773_run8 0 0 8 10 (-51577403264203) false = box17503_0_gram773_left := by decide +kernel

private def box17503_0_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram773_run8 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram773_right : Option (Grid 11) := box17503_0_gram773_rightRows.map Grid.ofRows
private theorem box17503_0_gram773_right_eq : splitChild? row17503Orientation.signs box17503_0_gram773_run8 0 0 8 10 (-51577403264203) true = box17503_0_gram773_right := by decide +kernel

private def box17503_0_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram773_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4954354a1503193a853a851a8a9859543))).map Grid.toRows)
private def box17503_0_gram774_run0 : Option (Grid 11) := box17503_0_gram774_run0Rows.map Grid.ofRows
private theorem box17503_0_gram774_run0_eq : (box17503_0_gram773_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4954354a1503193a853a851a8a9859543)) = box17503_0_gram774_run0 := by decide +kernel

private def box17503_0_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram774_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4))).map Grid.toRows)
private def box17503_0_gram774_run8 : Option (Grid 11) := box17503_0_gram774_run8Rows.map Grid.ofRows
private theorem box17503_0_gram774_run8_eq : (box17503_0_gram774_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4)) = box17503_0_gram774_run8 := by decide +kernel

private def box17503_0_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram774_run8.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391))).map Grid.toRows)
private def box17503_0_gram774_run16 : Option (Grid 11) := box17503_0_gram774_run16Rows.map Grid.ofRows
private theorem box17503_0_gram774_run16_eq : (box17503_0_gram774_run8.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391)) = box17503_0_gram774_run16 := by decide +kernel

private theorem box17503_0_gram774_run : box17503_0_gram773_left.bind (run row17503Orientation.signs 22 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4954354a1503193a853a851a8a9859543) = box17503_0_gram774_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4954354a1503193a853a851a8a9859543 box17503_0_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4 box17503_0_gram774_run8_eq (box17503_0_gram774_run16_eq))

def box17503_0_gram774 : Tree 11 := .close 22 0x931093a891a4905292a1a391a251a941903195a891a850a8a98591a4954354a1503193a853a851a8a9859543
private theorem box17503_0_gram774_checked : box17503_0_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram774_run (by decide +kernel)

private def box17503_0_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram773_right.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381a94193a853a851a884a5a98591839543))).map Grid.toRows)
private def box17503_0_gram775_run0 : Option (Grid 11) := box17503_0_gram775_run0Rows.map Grid.ofRows
private theorem box17503_0_gram775_run0_eq : (box17503_0_gram773_right.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381a94193a853a851a884a5a98591839543)) = box17503_0_gram775_run0 := by decide +kernel

private def box17503_0_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram775_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381))).map Grid.toRows)
private def box17503_0_gram775_run8 : Option (Grid 11) := box17503_0_gram775_run8Rows.map Grid.ofRows
private theorem box17503_0_gram775_run8_eq : (box17503_0_gram775_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381)) = box17503_0_gram775_run8 := by decide +kernel

private def box17503_0_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram775_run8.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a9419031))).map Grid.toRows)
private def box17503_0_gram775_run16 : Option (Grid 11) := box17503_0_gram775_run16Rows.map Grid.ofRows
private theorem box17503_0_gram775_run16_eq : (box17503_0_gram775_run8.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a9419031)) = box17503_0_gram775_run16 := by decide +kernel

private def box17503_0_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram775_run16.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a8))).map Grid.toRows)
private def box17503_0_gram775_run24 : Option (Grid 11) := box17503_0_gram775_run24Rows.map Grid.ofRows
private theorem box17503_0_gram775_run24_eq : (box17503_0_gram775_run16.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a391a941903195a893a8)) = box17503_0_gram775_run24 := by decide +kernel

private def box17503_0_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram775_run24.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_0_gram775_run32 : Option (Grid 11) := box17503_0_gram775_run32Rows.map Grid.ofRows
private theorem box17503_0_gram775_run32_eq : (box17503_0_gram775_run24.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_0_gram775_run32 := by decide +kernel

private theorem box17503_0_gram775_run : box17503_0_gram773_right.bind (run row17503Orientation.signs 35 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381a94193a853a851a884a5a98591839543) = box17503_0_gram775_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381a94193a853a851a884a5a98591839543 box17503_0_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381 box17503_0_gram775_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a9419031 box17503_0_gram775_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a49183905292a1a391a941903195a893a8 box17503_0_gram775_run24_eq (box17503_0_gram775_run32_eq))))

def box17503_0_gram775 : Tree 11 := .close 35 0x931093a891a49183905292a1a391a941903195a893a85098a98591a4905292a1a251a941903195a8a98591a491839543504354a14381a94193a853a851a884a5a98591839543
private theorem box17503_0_gram775_checked : box17503_0_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram773_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram775_run (by decide +kernel)

def box17503_0_gram773 : Tree 11 := .split 9 0x54a151a454a193a853a851a840a1a371a941 8 10 (-51577403264203) box17503_0_gram774 box17503_0_gram775
private theorem box17503_0_gram773_checked : box17503_0_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram773_run box17503_0_gram773_left_eq box17503_0_gram773_right_eq box17503_0_gram774_checked box17503_0_gram775_checked

private def box17503_0_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram772_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a853a851a851a484a154a1a081a371a941))).map Grid.toRows)
private def box17503_0_gram776_run0 : Option (Grid 11) := box17503_0_gram776_run0Rows.map Grid.ofRows
private theorem box17503_0_gram776_run0_eq : (box17503_0_gram772_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a853a851a851a484a154a1a081a371a941)) = box17503_0_gram776_run0 := by decide +kernel

private def box17503_0_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram776_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a8))).map Grid.toRows)
private def box17503_0_gram776_run8 : Option (Grid 11) := box17503_0_gram776_run8Rows.map Grid.ofRows
private theorem box17503_0_gram776_run8_eq : (box17503_0_gram776_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a8)) = box17503_0_gram776_run8 := by decide +kernel

private def box17503_0_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram776_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4))).map Grid.toRows)
private def box17503_0_gram776_run16 : Option (Grid 11) := box17503_0_gram776_run16Rows.map Grid.ofRows
private theorem box17503_0_gram776_run16_eq : (box17503_0_gram776_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4)) = box17503_0_gram776_run16 := by decide +kernel

private def box17503_0_gram776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram776_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a49052))).map Grid.toRows)
private def box17503_0_gram776_run24 : Option (Grid 11) := box17503_0_gram776_run24Rows.map Grid.ofRows
private theorem box17503_0_gram776_run24_eq : (box17503_0_gram776_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a49052)) = box17503_0_gram776_run24 := by decide +kernel

private def box17503_0_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram776_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941))).map Grid.toRows)
private def box17503_0_gram776_run32 : Option (Grid 11) := box17503_0_gram776_run32Rows.map Grid.ofRows
private theorem box17503_0_gram776_run32_eq : (box17503_0_gram776_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941)) = box17503_0_gram776_run32 := by decide +kernel

private theorem box17503_0_gram776_run : box17503_0_gram772_right.bind (run row17503Orientation.signs 40 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a853a851a851a484a154a1a081a371a941) = box17503_0_gram776_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a853a851a851a484a154a1a081a371a941 box17503_0_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a8 box17503_0_gram776_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4 box17503_0_gram776_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a49052 box17503_0_gram776_run24_eq (box17503_0_gram776_run32_eq))))

def box17503_0_gram776 : Tree 11 := .close 40 0x931093a891a4905292a1a391a251a941903195a893a850a8509891a451a4905292a150a1a391a251a941903195a891a4a94191a8a98591a4954354a1438193a853a851a851a484a154a1a081a371a941
private theorem box17503_0_gram776_checked : box17503_0_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram772_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram776_run (by decide +kernel)

def box17503_0_gram772 : Tree 11 := .split 17 0x51a4918354a193a891a4a94191a451a491839381a94191a851a891a4438184318031 1 10 (155628454705762) box17503_0_gram773 box17503_0_gram776
private theorem box17503_0_gram772_checked : box17503_0_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram760_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram772_run box17503_0_gram772_left_eq box17503_0_gram772_right_eq box17503_0_gram773_checked box17503_0_gram776_checked

def box17503_0_gram760 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram761 box17503_0_gram772
private theorem box17503_0_gram760_checked : box17503_0_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram750_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram760_run box17503_0_gram760_left_eq box17503_0_gram760_right_eq box17503_0_gram761_checked box17503_0_gram772_checked

def box17503_0_gram750 : Tree 11 := .split 1 0xa371 8 10 (-64583784694398) box17503_0_gram751 box17503_0_gram760
theorem box17503_0_gram750_checked : box17503_0_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram749_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram750_run box17503_0_gram750_left_eq box17503_0_gram750_right_eq box17503_0_gram751_checked box17503_0_gram760_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
