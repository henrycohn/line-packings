module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram819_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram820_run0 : Option (Grid 11) := box17503_1_gram820_run0Rows.map Grid.ofRows
private theorem box17503_1_gram820_run0_eq : (box17503_1_gram819_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram820_run0 := by decide +kernel

private theorem box17503_1_gram820_run : box17503_1_gram819_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram820_run0 :=
  box17503_1_gram820_run0_eq

private def box17503_1_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram820_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram820_left : Option (Grid 11) := box17503_1_gram820_leftRows.map Grid.ofRows
private theorem box17503_1_gram820_left_eq : splitChild? row17503Orientation.signs box17503_1_gram820_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram820_left := by decide +kernel

private def box17503_1_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram820_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram820_right : Option (Grid 11) := box17503_1_gram820_rightRows.map Grid.ofRows
private theorem box17503_1_gram820_right_eq : splitChild? row17503Orientation.signs box17503_1_gram820_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram820_right := by decide +kernel

private def box17503_1_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram820_left.bind (run row17503Orientation.signs 2 0x51a491a8))).map Grid.toRows)
private def box17503_1_gram821_run0 : Option (Grid 11) := box17503_1_gram821_run0Rows.map Grid.ofRows
private theorem box17503_1_gram821_run0_eq : (box17503_1_gram820_left.bind (run row17503Orientation.signs 2 0x51a491a8)) = box17503_1_gram821_run0 := by decide +kernel

private theorem box17503_1_gram821_run : box17503_1_gram820_left.bind (run row17503Orientation.signs 2 0x51a491a8) = box17503_1_gram821_run0 :=
  box17503_1_gram821_run0_eq

private def box17503_1_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram821_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram821_left : Option (Grid 11) := box17503_1_gram821_leftRows.map Grid.ofRows
private theorem box17503_1_gram821_left_eq : splitChild? row17503Orientation.signs box17503_1_gram821_run0 0 0 1 8 (170019590148610) false = box17503_1_gram821_left := by decide +kernel

private def box17503_1_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram821_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram821_right : Option (Grid 11) := box17503_1_gram821_rightRows.map Grid.ofRows
private theorem box17503_1_gram821_right_eq : splitChild? row17503Orientation.signs box17503_1_gram821_run0 0 0 1 8 (170019590148610) true = box17503_1_gram821_right := by decide +kernel

private def box17503_1_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram821_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram822_run0 : Option (Grid 11) := box17503_1_gram822_run0Rows.map Grid.ofRows
private theorem box17503_1_gram822_run0_eq : (box17503_1_gram821_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram822_run0 := by decide +kernel

private theorem box17503_1_gram822_run : box17503_1_gram821_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram822_run0 :=
  box17503_1_gram822_run0_eq

private def box17503_1_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram822_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram822_left : Option (Grid 11) := box17503_1_gram822_leftRows.map Grid.ofRows
private theorem box17503_1_gram822_left_eq : splitChild? row17503Orientation.signs box17503_1_gram822_run0 0 0 1 10 (156200421425244) false = box17503_1_gram822_left := by decide +kernel

private def box17503_1_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram822_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram822_right : Option (Grid 11) := box17503_1_gram822_rightRows.map Grid.ofRows
private theorem box17503_1_gram822_right_eq : splitChild? row17503Orientation.signs box17503_1_gram822_run0 0 0 1 10 (156200421425244) true = box17503_1_gram822_right := by decide +kernel

private def box17503_1_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram822_left.bind (run row17503Orientation.signs 8 0x91a451a4a94191a454a14381a94191a484a140a1a371a941))).map Grid.toRows)
private def box17503_1_gram823_run0 : Option (Grid 11) := box17503_1_gram823_run0Rows.map Grid.ofRows
private theorem box17503_1_gram823_run0_eq : (box17503_1_gram822_left.bind (run row17503Orientation.signs 8 0x91a451a4a94191a454a14381a94191a484a140a1a371a941)) = box17503_1_gram823_run0 := by decide +kernel

private def box17503_1_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram823_run0.bind (run row17503Orientation.signs 4 0x91a451a4a94191a4))).map Grid.toRows)
private def box17503_1_gram823_run8 : Option (Grid 11) := box17503_1_gram823_run8Rows.map Grid.ofRows
private theorem box17503_1_gram823_run8_eq : (box17503_1_gram823_run0.bind (run row17503Orientation.signs 4 0x91a451a4a94191a4)) = box17503_1_gram823_run8 := by decide +kernel

private theorem box17503_1_gram823_run : box17503_1_gram822_left.bind (run row17503Orientation.signs 12 0x91a451a4a94191a454a14381a94191a484a140a1a371a941) = box17503_1_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a4a94191a454a14381a94191a484a140a1a371a941 box17503_1_gram823_run0_eq (box17503_1_gram823_run8_eq)

private def box17503_1_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram823_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram823_left : Option (Grid 11) := box17503_1_gram823_leftRows.map Grid.ofRows
private theorem box17503_1_gram823_left_eq : splitChild? row17503Orientation.signs box17503_1_gram823_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram823_left := by decide +kernel

private def box17503_1_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram823_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram823_right : Option (Grid 11) := box17503_1_gram823_rightRows.map Grid.ofRows
private theorem box17503_1_gram823_right_eq : splitChild? row17503Orientation.signs box17503_1_gram823_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram823_right := by decide +kernel

private def box17503_1_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram823_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a884a1))).map Grid.toRows)
private def box17503_1_gram824_run0 : Option (Grid 11) := box17503_1_gram824_run0Rows.map Grid.ofRows
private theorem box17503_1_gram824_run0_eq : (box17503_1_gram823_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a884a1)) = box17503_1_gram824_run0 := by decide +kernel

private def box17503_1_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram824_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a495435043))).map Grid.toRows)
private def box17503_1_gram824_run8 : Option (Grid 11) := box17503_1_gram824_run8Rows.map Grid.ofRows
private theorem box17503_1_gram824_run8_eq : (box17503_1_gram824_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a495435043)) = box17503_1_gram824_run8 := by decide +kernel

private def box17503_1_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram824_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a941))).map Grid.toRows)
private def box17503_1_gram824_run16 : Option (Grid 11) := box17503_1_gram824_run16Rows.map Grid.ofRows
private theorem box17503_1_gram824_run16_eq : (box17503_1_gram824_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a941)) = box17503_1_gram824_run16 := by decide +kernel

private def box17503_1_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram824_run16.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391))).map Grid.toRows)
private def box17503_1_gram824_run24 : Option (Grid 11) := box17503_1_gram824_run24Rows.map Grid.ofRows
private theorem box17503_1_gram824_run24_eq : (box17503_1_gram824_run16.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a391)) = box17503_1_gram824_run24 := by decide +kernel

private theorem box17503_1_gram824_run : box17503_1_gram823_left.bind (run row17503Orientation.signs 30 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a884a1) = box17503_1_gram824_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a884a1 box17503_1_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a495435043 box17503_1_gram824_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a941 box17503_1_gram824_run16_eq (box17503_1_gram824_run24_eq)))

def box17503_1_gram824 : Tree 11 := .close 30 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a884a1
private theorem box17503_1_gram824_checked : box17503_1_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram823_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram824_run (by decide +kernel)

private def box17503_1_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram823_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543504354a19381a251a94153a891a851a8))).map Grid.toRows)
private def box17503_1_gram825_run0 : Option (Grid 11) := box17503_1_gram825_run0Rows.map Grid.ofRows
private theorem box17503_1_gram825_run0_eq : (box17503_1_gram823_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543504354a19381a251a94153a891a851a8)) = box17503_1_gram825_run0 := by decide +kernel

private def box17503_1_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543))).map Grid.toRows)
private def box17503_1_gram825_run8 : Option (Grid 11) := box17503_1_gram825_run8Rows.map Grid.ofRows
private theorem box17503_1_gram825_run8_eq : (box17503_1_gram825_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543)) = box17503_1_gram825_run8 := by decide +kernel

private def box17503_1_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a495439381))).map Grid.toRows)
private def box17503_1_gram825_run16 : Option (Grid 11) := box17503_1_gram825_run16Rows.map Grid.ofRows
private theorem box17503_1_gram825_run16_eq : (box17503_1_gram825_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a495439381)) = box17503_1_gram825_run16 := by decide +kernel

private def box17503_1_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram825_run24 : Option (Grid 11) := box17503_1_gram825_run24Rows.map Grid.ofRows
private theorem box17503_1_gram825_run24_eq : (box17503_1_gram825_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a49543)) = box17503_1_gram825_run24 := by decide +kernel

private def box17503_1_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_1_gram825_run32 : Option (Grid 11) := box17503_1_gram825_run32Rows.map Grid.ofRows
private theorem box17503_1_gram825_run32_eq : (box17503_1_gram825_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4)) = box17503_1_gram825_run32 := by decide +kernel

private def box17503_1_gram825_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8))).map Grid.toRows)
private def box17503_1_gram825_run40 : Option (Grid 11) := box17503_1_gram825_run40Rows.map Grid.ofRows
private theorem box17503_1_gram825_run40_eq : (box17503_1_gram825_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a3919381a941903195a891a8)) = box17503_1_gram825_run40 := by decide +kernel

private def box17503_1_gram825_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram825_run40.bind (run row17503Orientation.signs 4 0x9130931093a891a4))).map Grid.toRows)
private def box17503_1_gram825_run48 : Option (Grid 11) := box17503_1_gram825_run48Rows.map Grid.ofRows
private theorem box17503_1_gram825_run48_eq : (box17503_1_gram825_run40.bind (run row17503Orientation.signs 4 0x9130931093a891a4)) = box17503_1_gram825_run48 := by decide +kernel

private theorem box17503_1_gram825_run : box17503_1_gram823_right.bind (run row17503Orientation.signs 52 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543504354a19381a251a94153a891a851a8) = box17503_1_gram825_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543504354a19381a251a94153a891a851a8 box17503_1_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543 box17503_1_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a495439381 box17503_1_gram825_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a49543 box17503_1_gram825_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4 box17503_1_gram825_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x9130931093a891a4905292a1a3919381a941903195a891a8 box17503_1_gram825_run40_eq (box17503_1_gram825_run48_eq))))))

def box17503_1_gram825 : Tree 11 := .close 52 0x9130931093a891a4905292a1a3919381a941903195a891a8a98591a49381a94195a891a8a98591a4954393814381a94191a8a98591a4954384919381a94191a8a98591a4954393814381a94191a850a884a5a98591a49543504354a19381a251a94153a891a851a8
private theorem box17503_1_gram825_checked : box17503_1_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram825_run (by decide +kernel)

def box17503_1_gram823 : Tree 11 := .split 12 0x91a451a4a94191a454a14381a94191a484a140a1a371a941 8 10 (-78446336151048) box17503_1_gram824 box17503_1_gram825
private theorem box17503_1_gram823_checked : box17503_1_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram822_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram823_run box17503_1_gram823_left_eq box17503_1_gram823_right_eq box17503_1_gram824_checked box17503_1_gram825_checked

private def box17503_1_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram822_right.bind (run row17503Orientation.signs 8 0x954354a1938191a451a454a1a94191a451a4504354a14381a94153a891a851a851a484a140a1a081a371))).map Grid.toRows)
private def box17503_1_gram826_run0 : Option (Grid 11) := box17503_1_gram826_run0Rows.map Grid.ofRows
private theorem box17503_1_gram826_run0_eq : (box17503_1_gram822_right.bind (run row17503Orientation.signs 8 0x954354a1938191a451a454a1a94191a451a4504354a14381a94153a891a851a851a484a140a1a081a371)) = box17503_1_gram826_run0 := by decide +kernel

private def box17503_1_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram826_run0.bind (run row17503Orientation.signs 8 0x954354a1938191a451a454a1a94191a451a4504354a14381a941))).map Grid.toRows)
private def box17503_1_gram826_run8 : Option (Grid 11) := box17503_1_gram826_run8Rows.map Grid.ofRows
private theorem box17503_1_gram826_run8_eq : (box17503_1_gram826_run0.bind (run row17503Orientation.signs 8 0x954354a1938191a451a454a1a94191a451a4504354a14381a941)) = box17503_1_gram826_run8 := by decide +kernel

private def box17503_1_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram826_run8.bind (run row17503Orientation.signs 5 0x954354a1938191a451a4))).map Grid.toRows)
private def box17503_1_gram826_run16 : Option (Grid 11) := box17503_1_gram826_run16Rows.map Grid.ofRows
private theorem box17503_1_gram826_run16_eq : (box17503_1_gram826_run8.bind (run row17503Orientation.signs 5 0x954354a1938191a451a4)) = box17503_1_gram826_run16 := by decide +kernel

private theorem box17503_1_gram826_run : box17503_1_gram822_right.bind (run row17503Orientation.signs 21 0x954354a1938191a451a454a1a94191a451a4504354a14381a94153a891a851a851a484a140a1a081a371) = box17503_1_gram826_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x954354a1938191a451a454a1a94191a451a4504354a14381a94153a891a851a851a484a140a1a081a371 box17503_1_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x954354a1938191a451a454a1a94191a451a4504354a14381a941 box17503_1_gram826_run8_eq (box17503_1_gram826_run16_eq))

private def box17503_1_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram826_run16 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram826_left : Option (Grid 11) := box17503_1_gram826_leftRows.map Grid.ofRows
private theorem box17503_1_gram826_left_eq : splitChild? row17503Orientation.signs box17503_1_gram826_run16 0 0 8 10 (-78446336151048) false = box17503_1_gram826_left := by decide +kernel

private def box17503_1_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram826_run16 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram826_right : Option (Grid 11) := box17503_1_gram826_rightRows.map Grid.ofRows
private theorem box17503_1_gram826_right_eq : splitChild? row17503Orientation.signs box17503_1_gram826_run16 0 0 8 10 (-78446336151048) true = box17503_1_gram826_right := by decide +kernel

private def box17503_1_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram826_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a8))).map Grid.toRows)
private def box17503_1_gram827_run0 : Option (Grid 11) := box17503_1_gram827_run0Rows.map Grid.ofRows
private theorem box17503_1_gram827_run0_eq : (box17503_1_gram826_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a8)) = box17503_1_gram827_run0 := by decide +kernel

private def box17503_1_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram827_run0.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_1_gram827_run8 : Option (Grid 11) := box17503_1_gram827_run8Rows.map Grid.ofRows
private theorem box17503_1_gram827_run8_eq : (box17503_1_gram827_run0.bind (run row17503Orientation.signs 1 0xa194)) = box17503_1_gram827_run8 := by decide +kernel

private theorem box17503_1_gram827_run : box17503_1_gram826_left.bind (run row17503Orientation.signs 9 0xa19491a8a985954354a1938153a891a851a8) = box17503_1_gram827_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa19491a8a985954354a1938153a891a851a8 box17503_1_gram827_run0_eq (box17503_1_gram827_run8_eq)

def box17503_1_gram827 : Tree 11 := .close 9 0xa19491a8a985954354a1938153a891a851a8
private theorem box17503_1_gram827_checked : box17503_1_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram826_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram827_run (by decide +kernel)

private def box17503_1_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram826_right.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a851a850a8a985a381))).map Grid.toRows)
private def box17503_1_gram828_run0 : Option (Grid 11) := box17503_1_gram828_run0Rows.map Grid.ofRows
private theorem box17503_1_gram828_run0_eq : (box17503_1_gram826_right.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a851a850a8a985a381)) = box17503_1_gram828_run0 := by decide +kernel

private def box17503_1_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram828_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a1))).map Grid.toRows)
private def box17503_1_gram828_run8 : Option (Grid 11) := box17503_1_gram828_run8Rows.map Grid.ofRows
private theorem box17503_1_gram828_run8_eq : (box17503_1_gram828_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a1)) = box17503_1_gram828_run8 := by decide +kernel

private def box17503_1_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram828_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a985))).map Grid.toRows)
private def box17503_1_gram828_run16 : Option (Grid 11) := box17503_1_gram828_run16Rows.map Grid.ofRows
private theorem box17503_1_gram828_run16_eq : (box17503_1_gram828_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a891a8a985)) = box17503_1_gram828_run16 := by decide +kernel

private def box17503_1_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram828_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram828_run24 : Option (Grid 11) := box17503_1_gram828_run24Rows.map Grid.ofRows
private theorem box17503_1_gram828_run24_eq : (box17503_1_gram828_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram828_run24 := by decide +kernel

private theorem box17503_1_gram828_run : box17503_1_gram826_right.bind (run row17503Orientation.signs 25 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a851a850a8a985a381) = box17503_1_gram828_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a851a850a8a985a381 box17503_1_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a1 box17503_1_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a251a941903195a893a891a8a985 box17503_1_gram828_run16_eq (box17503_1_gram828_run24_eq)))

def box17503_1_gram828 : Tree 11 := .close 25 0x905292a1a251a941903195a893a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a851a850a8a985a381
private theorem box17503_1_gram828_checked : box17503_1_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram826_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram828_run (by decide +kernel)

def box17503_1_gram826 : Tree 11 := .split 21 0x954354a1938191a451a454a1a94191a451a4504354a14381a94153a891a851a851a484a140a1a081a371 8 10 (-78446336151048) box17503_1_gram827 box17503_1_gram828
private theorem box17503_1_gram826_checked : box17503_1_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram822_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram826_run box17503_1_gram826_left_eq box17503_1_gram826_right_eq box17503_1_gram827_checked box17503_1_gram828_checked

def box17503_1_gram822 : Tree 11 := .split 1 0x8031 1 10 (156200421425244) box17503_1_gram823 box17503_1_gram826
private theorem box17503_1_gram822_checked : box17503_1_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram821_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram822_run box17503_1_gram822_left_eq box17503_1_gram822_right_eq box17503_1_gram823_checked box17503_1_gram826_checked

private def box17503_1_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram821_right.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031))).map Grid.toRows)
private def box17503_1_gram829_run0 : Option (Grid 11) := box17503_1_gram829_run0Rows.map Grid.ofRows
private theorem box17503_1_gram829_run0_eq : (box17503_1_gram821_right.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031)) = box17503_1_gram829_run0 := by decide +kernel

private def box17503_1_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram829_run0.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381))).map Grid.toRows)
private def box17503_1_gram829_run8 : Option (Grid 11) := box17503_1_gram829_run8Rows.map Grid.ofRows
private theorem box17503_1_gram829_run8_eq : (box17503_1_gram829_run0.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381)) = box17503_1_gram829_run8 := by decide +kernel

private def box17503_1_gram829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram829_run8.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381))).map Grid.toRows)
private def box17503_1_gram829_run16 : Option (Grid 11) := box17503_1_gram829_run16Rows.map Grid.ofRows
private theorem box17503_1_gram829_run16_eq : (box17503_1_gram829_run8.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381)) = box17503_1_gram829_run16 := by decide +kernel

private def box17503_1_gram829_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram829_run16.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4))).map Grid.toRows)
private def box17503_1_gram829_run24 : Option (Grid 11) := box17503_1_gram829_run24Rows.map Grid.ofRows
private theorem box17503_1_gram829_run24_eq : (box17503_1_gram829_run16.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4)) = box17503_1_gram829_run24 := by decide +kernel

private def box17503_1_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram829_run24.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251))).map Grid.toRows)
private def box17503_1_gram829_run32 : Option (Grid 11) := box17503_1_gram829_run32Rows.map Grid.ofRows
private theorem box17503_1_gram829_run32_eq : (box17503_1_gram829_run24.bind (run row17503Orientation.signs 8 0x3190931091a4a194905292a19381a251)) = box17503_1_gram829_run32 := by decide +kernel

private theorem box17503_1_gram829_run : box17503_1_gram821_right.bind (run row17503Orientation.signs 40 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031) = box17503_1_gram829_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031 box17503_1_gram829_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381 box17503_1_gram829_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381 box17503_1_gram829_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4 box17503_1_gram829_run24_eq (box17503_1_gram829_run32_eq))))

def box17503_1_gram829 : Tree 11 := .close 40 0x3190931091a4a194905292a19381a251a941903191a8a1985198a98591a451a4a94195a891a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a08184318031
private theorem box17503_1_gram829_checked : box17503_1_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram821_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram829_run (by decide +kernel)

def box17503_1_gram821 : Tree 11 := .split 2 0x51a491a8 1 8 (170019590148610) box17503_1_gram822 box17503_1_gram829
private theorem box17503_1_gram821_checked : box17503_1_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram820_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram821_run box17503_1_gram821_left_eq box17503_1_gram821_right_eq box17503_1_gram822_checked box17503_1_gram829_checked

private theorem box17503_1_gram830_run : box17503_1_gram820_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram820_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram820_right

private def box17503_1_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram820_right 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram830_left : Option (Grid 11) := box17503_1_gram830_leftRows.map Grid.ofRows
private theorem box17503_1_gram830_left_eq : splitChild? row17503Orientation.signs box17503_1_gram820_right 0 0 1 8 (170019590148610) false = box17503_1_gram830_left := by decide +kernel

private def box17503_1_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram820_right 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram830_right : Option (Grid 11) := box17503_1_gram830_rightRows.map Grid.ofRows
private theorem box17503_1_gram830_right_eq : splitChild? row17503Orientation.signs box17503_1_gram820_right 0 0 1 8 (170019590148610) true = box17503_1_gram830_right := by decide +kernel

private def box17503_1_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram830_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram831_run0 : Option (Grid 11) := box17503_1_gram831_run0Rows.map Grid.ofRows
private theorem box17503_1_gram831_run0_eq : (box17503_1_gram830_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram831_run0 := by decide +kernel

private theorem box17503_1_gram831_run : box17503_1_gram830_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram831_run0 :=
  box17503_1_gram831_run0_eq

private def box17503_1_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram831_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram831_left : Option (Grid 11) := box17503_1_gram831_leftRows.map Grid.ofRows
private theorem box17503_1_gram831_left_eq : splitChild? row17503Orientation.signs box17503_1_gram831_run0 0 0 1 10 (156200421425244) false = box17503_1_gram831_left := by decide +kernel

private def box17503_1_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram831_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram831_right : Option (Grid 11) := box17503_1_gram831_rightRows.map Grid.ofRows
private theorem box17503_1_gram831_right_eq : splitChild? row17503Orientation.signs box17503_1_gram831_run0 0 0 1 10 (156200421425244) true = box17503_1_gram831_right := by decide +kernel

private def box17503_1_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram831_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4))).map Grid.toRows)
private def box17503_1_gram832_run0 : Option (Grid 11) := box17503_1_gram832_run0Rows.map Grid.ofRows
private theorem box17503_1_gram832_run0_eq : (box17503_1_gram831_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4)) = box17503_1_gram832_run0 := by decide +kernel

private theorem box17503_1_gram832_run : box17503_1_gram831_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4) = box17503_1_gram832_run0 :=
  box17503_1_gram832_run0_eq

private def box17503_1_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram832_run0 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram832_left : Option (Grid 11) := box17503_1_gram832_leftRows.map Grid.ofRows
private theorem box17503_1_gram832_left_eq : splitChild? row17503Orientation.signs box17503_1_gram832_run0 0 0 8 10 (-52528307726316) false = box17503_1_gram832_left := by decide +kernel

private def box17503_1_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram832_run0 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram832_right : Option (Grid 11) := box17503_1_gram832_rightRows.map Grid.ofRows
private theorem box17503_1_gram832_right_eq : splitChild? row17503Orientation.signs box17503_1_gram832_run0 0 0 8 10 (-52528307726316) true = box17503_1_gram832_right := by decide +kernel

private def box17503_1_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram832_left.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1))).map Grid.toRows)
private def box17503_1_gram833_run0 : Option (Grid 11) := box17503_1_gram833_run0Rows.map Grid.ofRows
private theorem box17503_1_gram833_run0_eq : (box17503_1_gram832_left.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1)) = box17503_1_gram833_run0 := by decide +kernel

private theorem box17503_1_gram833_run : box17503_1_gram832_left.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1) = box17503_1_gram833_run0 :=
  box17503_1_gram833_run0_eq

private def box17503_1_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram833_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram833_left : Option (Grid 11) := box17503_1_gram833_leftRows.map Grid.ofRows
private theorem box17503_1_gram833_left_eq : splitChild? row17503Orientation.signs box17503_1_gram833_run0 0 0 1 8 (157490653191744) false = box17503_1_gram833_left := by decide +kernel

private def box17503_1_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram833_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram833_right : Option (Grid 11) := box17503_1_gram833_rightRows.map Grid.ofRows
private theorem box17503_1_gram833_right_eq : splitChild? row17503Orientation.signs box17503_1_gram833_run0 0 0 1 8 (157490653191744) true = box17503_1_gram833_right := by decide +kernel

private def box17503_1_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram833_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a985918487a3954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram834_run0 : Option (Grid 11) := box17503_1_gram834_run0Rows.map Grid.ofRows
private theorem box17503_1_gram834_run0_eq : (box17503_1_gram833_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a985918487a3954384a1a38193814381a0818031)) = box17503_1_gram834_run0 := by decide +kernel

private def box17503_1_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a9859184))).map Grid.toRows)
private def box17503_1_gram834_run8 : Option (Grid 11) := box17503_1_gram834_run8Rows.map Grid.ofRows
private theorem box17503_1_gram834_run8_eq : (box17503_1_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a9859184)) = box17503_1_gram834_run8 := by decide +kernel

private def box17503_1_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram834_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251))).map Grid.toRows)
private def box17503_1_gram834_run16 : Option (Grid 11) := box17503_1_gram834_run16Rows.map Grid.ofRows
private theorem box17503_1_gram834_run16_eq : (box17503_1_gram834_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251)) = box17503_1_gram834_run16 := by decide +kernel

private def box17503_1_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram834_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a2859285))).map Grid.toRows)
private def box17503_1_gram834_run24 : Option (Grid 11) := box17503_1_gram834_run24Rows.map Grid.ofRows
private theorem box17503_1_gram834_run24_eq : (box17503_1_gram834_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a2859285)) = box17503_1_gram834_run24 := by decide +kernel

private theorem box17503_1_gram834_run : box17503_1_gram833_left.bind (run row17503Orientation.signs 32 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a985918487a3954384a1a38193814381a0818031) = box17503_1_gram834_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a985918487a3954384a1a38193814381a0818031 box17503_1_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a9859184 box17503_1_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251 box17503_1_gram834_run16_eq (box17503_1_gram834_run24_eq)))

def box17503_1_gram834 : Tree 11 := .close 32 0x321032a921a993a89276a985a285928597a491a4a943954374a1438174517251a94182a0215075a851a850a8a985918487a3954384a1a38193814381a0818031
private theorem box17503_1_gram834_checked : box17503_1_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram834_run (by decide +kernel)

private def box17503_1_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram833_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram835_run0 : Option (Grid 11) := box17503_1_gram835_run0Rows.map Grid.ofRows
private theorem box17503_1_gram835_run0_eq : (box17503_1_gram833_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943954384a1a981a38193814381a0818031)) = box17503_1_gram835_run0 := by decide +kernel

private def box17503_1_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram835_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943))).map Grid.toRows)
private def box17503_1_gram835_run8 : Option (Grid 11) := box17503_1_gram835_run8Rows.map Grid.ofRows
private theorem box17503_1_gram835_run8_eq : (box17503_1_gram835_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943)) = box17503_1_gram835_run8 := by decide +kernel

private def box17503_1_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram835_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a985a2859285))).map Grid.toRows)
private def box17503_1_gram835_run16 : Option (Grid 11) := box17503_1_gram835_run16Rows.map Grid.ofRows
private theorem box17503_1_gram835_run16_eq : (box17503_1_gram835_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a985a2859285)) = box17503_1_gram835_run16 := by decide +kernel

private theorem box17503_1_gram835_run : box17503_1_gram833_right.bind (run row17503Orientation.signs 23 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943954384a1a981a38193814381a0818031) = box17503_1_gram835_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943954384a1a981a38193814381a0818031 box17503_1_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943 box17503_1_gram835_run8_eq (box17503_1_gram835_run16_eq))

def box17503_1_gram835 : Tree 11 := .close 23 0x321032a921a993a8a985a285928591a4a943438182a095a893a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_1_gram835_checked : box17503_1_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram835_run (by decide +kernel)

def box17503_1_gram833 : Tree 11 := .split 5 0x54a1a25153a851a884a1 1 8 (157490653191744) box17503_1_gram834 box17503_1_gram835
private theorem box17503_1_gram833_checked : box17503_1_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram833_run box17503_1_gram833_left_eq box17503_1_gram833_right_eq box17503_1_gram834_checked box17503_1_gram835_checked

private def box17503_1_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram832_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_1_gram836_run0 : Option (Grid 11) := box17503_1_gram836_run0Rows.map Grid.ofRows
private theorem box17503_1_gram836_run0_eq : (box17503_1_gram832_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_1_gram836_run0 := by decide +kernel

private theorem box17503_1_gram836_run : box17503_1_gram832_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_1_gram836_run0 :=
  box17503_1_gram836_run0_eq

private def box17503_1_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram836_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram836_left : Option (Grid 11) := box17503_1_gram836_leftRows.map Grid.ofRows
private theorem box17503_1_gram836_left_eq : splitChild? row17503Orientation.signs box17503_1_gram836_run0 0 0 1 8 (157490653191744) false = box17503_1_gram836_left := by decide +kernel

private def box17503_1_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram836_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram836_right : Option (Grid 11) := box17503_1_gram836_rightRows.map Grid.ofRows
private theorem box17503_1_gram836_right_eq : splitChild? row17503Orientation.signs box17503_1_gram836_run0 0 0 1 8 (157490653191744) true = box17503_1_gram836_right := by decide +kernel

private def box17503_1_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram836_left.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram837_run0 : Option (Grid 11) := box17503_1_gram837_run0Rows.map Grid.ofRows
private theorem box17503_1_gram837_run0_eq : (box17503_1_gram836_left.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8918487a3918384a1a3819381a0818031)) = box17503_1_gram837_run0 := by decide +kernel

private def box17503_1_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram837_run0.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8))).map Grid.toRows)
private def box17503_1_gram837_run8 : Option (Grid 11) := box17503_1_gram837_run8Rows.map Grid.ofRows
private theorem box17503_1_gram837_run8_eq : (box17503_1_gram837_run0.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8)) = box17503_1_gram837_run8 := by decide +kernel

private def box17503_1_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram837_run8.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a197819381))).map Grid.toRows)
private def box17503_1_gram837_run16 : Option (Grid 11) := box17503_1_gram837_run16Rows.map Grid.ofRows
private theorem box17503_1_gram837_run16_eq : (box17503_1_gram837_run8.bind (run row17503Orientation.signs 8 0x82a9a2989276a2859285a943954354a197819381)) = box17503_1_gram837_run16 := by decide +kernel

private def box17503_1_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram837_run16.bind (run row17503Orientation.signs 2 0x82a9a298))).map Grid.toRows)
private def box17503_1_gram837_run24 : Option (Grid 11) := box17503_1_gram837_run24Rows.map Grid.ofRows
private theorem box17503_1_gram837_run24_eq : (box17503_1_gram837_run16.bind (run row17503Orientation.signs 2 0x82a9a298)) = box17503_1_gram837_run24 := by decide +kernel

private theorem box17503_1_gram837_run : box17503_1_gram836_left.bind (run row17503Orientation.signs 26 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8918487a3918384a1a3819381a0818031) = box17503_1_gram837_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8918487a3918384a1a3819381a0818031 box17503_1_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8 box17503_1_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x82a9a2989276a2859285a943954354a197819381 box17503_1_gram837_run16_eq (box17503_1_gram837_run24_eq)))

def box17503_1_gram837 : Tree 11 := .close 26 0x82a9a2989276a2859285a943954354a19781938143817251a94182a021a075a853a851a8918487a3918384a1a3819381a0818031
private theorem box17503_1_gram837_checked : box17503_1_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram837_run (by decide +kernel)

private def box17503_1_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram836_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram838_run0 : Option (Grid 11) := box17503_1_gram838_run0Rows.map Grid.ofRows
private theorem box17503_1_gram838_run0_eq : (box17503_1_gram836_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a89184918384a1a381a0818031)) = box17503_1_gram838_run0 := by decide +kernel

private def box17503_1_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram838_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a941))).map Grid.toRows)
private def box17503_1_gram838_run8 : Option (Grid 11) := box17503_1_gram838_run8Rows.map Grid.ofRows
private theorem box17503_1_gram838_run8_eq : (box17503_1_gram838_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a941)) = box17503_1_gram838_run8 := by decide +kernel

private def box17503_1_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram838_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a298a985))).map Grid.toRows)
private def box17503_1_gram838_run16 : Option (Grid 11) := box17503_1_gram838_run16Rows.map Grid.ofRows
private theorem box17503_1_gram838_run16_eq : (box17503_1_gram838_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a298a985)) = box17503_1_gram838_run16 := by decide +kernel

private theorem box17503_1_gram838_run : box17503_1_gram836_right.bind (run row17503Orientation.signs 22 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a89184918384a1a381a0818031) = box17503_1_gram838_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a89184918384a1a381a0818031 box17503_1_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a298a985a2859285a943954354a193814381a941 box17503_1_gram838_run8_eq (box17503_1_gram838_run16_eq))

def box17503_1_gram838 : Tree 11 := .close 22 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a89184918384a1a381a0818031
private theorem box17503_1_gram838_checked : box17503_1_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram838_run (by decide +kernel)

def box17503_1_gram836 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (157490653191744) box17503_1_gram837 box17503_1_gram838
private theorem box17503_1_gram836_checked : box17503_1_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram832_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram836_run box17503_1_gram836_left_eq box17503_1_gram836_right_eq box17503_1_gram837_checked box17503_1_gram838_checked

def box17503_1_gram832 : Tree 11 := .split 7 0x91a491839381a94191a4918351a4 8 10 (-52528307726316) box17503_1_gram833 box17503_1_gram836
private theorem box17503_1_gram832_checked : box17503_1_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram831_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram832_run box17503_1_gram832_left_eq box17503_1_gram832_right_eq box17503_1_gram833_checked box17503_1_gram836_checked

private def box17503_1_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram831_right.bind (run row17503Orientation.signs 8 0x938184a591a454a1a94191a451a4918354a151a851a4a371))).map Grid.toRows)
private def box17503_1_gram839_run0 : Option (Grid 11) := box17503_1_gram839_run0Rows.map Grid.ofRows
private theorem box17503_1_gram839_run0_eq : (box17503_1_gram831_right.bind (run row17503Orientation.signs 8 0x938184a591a454a1a94191a451a4918354a151a851a4a371)) = box17503_1_gram839_run0 := by decide +kernel

private def box17503_1_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram839_run0.bind (run row17503Orientation.signs 4 0x938184a591a454a1))).map Grid.toRows)
private def box17503_1_gram839_run8 : Option (Grid 11) := box17503_1_gram839_run8Rows.map Grid.ofRows
private theorem box17503_1_gram839_run8_eq : (box17503_1_gram839_run0.bind (run row17503Orientation.signs 4 0x938184a591a454a1)) = box17503_1_gram839_run8 := by decide +kernel

private theorem box17503_1_gram839_run : box17503_1_gram831_right.bind (run row17503Orientation.signs 12 0x938184a591a454a1a94191a451a4918354a151a851a4a371) = box17503_1_gram839_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x938184a591a454a1a94191a451a4918354a151a851a4a371 box17503_1_gram839_run0_eq (box17503_1_gram839_run8_eq)

private def box17503_1_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram839_run8 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram839_left : Option (Grid 11) := box17503_1_gram839_leftRows.map Grid.ofRows
private theorem box17503_1_gram839_left_eq : splitChild? row17503Orientation.signs box17503_1_gram839_run8 0 0 8 10 (-52528307726316) false = box17503_1_gram839_left := by decide +kernel

private def box17503_1_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram839_run8 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram839_right : Option (Grid 11) := box17503_1_gram839_rightRows.map Grid.ofRows
private theorem box17503_1_gram839_right_eq : splitChild? row17503Orientation.signs box17503_1_gram839_run8 0 0 8 10 (-52528307726316) true = box17503_1_gram839_right := by decide +kernel

private def box17503_1_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram839_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081))).map Grid.toRows)
private def box17503_1_gram840_run0 : Option (Grid 11) := box17503_1_gram840_run0Rows.map Grid.ofRows
private theorem box17503_1_gram840_run0_eq : (box17503_1_gram839_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081)) = box17503_1_gram840_run0 := by decide +kernel

private def box17503_1_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a941))).map Grid.toRows)
private def box17503_1_gram840_run8 : Option (Grid 11) := box17503_1_gram840_run8Rows.map Grid.ofRows
private theorem box17503_1_gram840_run8_eq : (box17503_1_gram840_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a941)) = box17503_1_gram840_run8 := by decide +kernel

private def box17503_1_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a1))).map Grid.toRows)
private def box17503_1_gram840_run16 : Option (Grid 11) := box17503_1_gram840_run16Rows.map Grid.ofRows
private theorem box17503_1_gram840_run16_eq : (box17503_1_gram840_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a1)) = box17503_1_gram840_run16 := by decide +kernel

private def box17503_1_gram840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a8))).map Grid.toRows)
private def box17503_1_gram840_run24 : Option (Grid 11) := box17503_1_gram840_run24Rows.map Grid.ofRows
private theorem box17503_1_gram840_run24_eq : (box17503_1_gram840_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a8)) = box17503_1_gram840_run24 := by decide +kernel

private def box17503_1_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8))).map Grid.toRows)
private def box17503_1_gram840_run32 : Option (Grid 11) := box17503_1_gram840_run32Rows.map Grid.ofRows
private theorem box17503_1_gram840_run32_eq : (box17503_1_gram840_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8)) = box17503_1_gram840_run32 := by decide +kernel

private def box17503_1_gram840_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381))).map Grid.toRows)
private def box17503_1_gram840_run40 : Option (Grid 11) := box17503_1_gram840_run40Rows.map Grid.ofRows
private theorem box17503_1_gram840_run40_eq : (box17503_1_gram840_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381)) = box17503_1_gram840_run40 := by decide +kernel

private def box17503_1_gram840_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run40.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4))).map Grid.toRows)
private def box17503_1_gram840_run48 : Option (Grid 11) := box17503_1_gram840_run48Rows.map Grid.ofRows
private theorem box17503_1_gram840_run48_eq : (box17503_1_gram840_run40.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a8a98591a4)) = box17503_1_gram840_run48 := by decide +kernel

private def box17503_1_gram840_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram840_run48.bind (run row17503Orientation.signs 5 0x931093a891a49052a391))).map Grid.toRows)
private def box17503_1_gram840_run56 : Option (Grid 11) := box17503_1_gram840_run56Rows.map Grid.ofRows
private theorem box17503_1_gram840_run56_eq : (box17503_1_gram840_run48.bind (run row17503Orientation.signs 5 0x931093a891a49052a391)) = box17503_1_gram840_run56 := by decide +kernel

private theorem box17503_1_gram840_run : box17503_1_gram839_left.bind (run row17503Orientation.signs 61 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081) = box17503_1_gram840_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081 box17503_1_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a941 box17503_1_gram840_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a1 box17503_1_gram840_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a8 box17503_1_gram840_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8 box17503_1_gram840_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381 box17503_1_gram840_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a891a49052a391a9419231903195a893a891a8a98591a4 box17503_1_gram840_run48_eq (box17503_1_gram840_run56_eq)))))))

def box17503_1_gram840 : Tree 11 := .close 61 0x931093a891a49052a391a9419231903195a893a891a8a98591a4a391a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a4954354a193814381a94191a850a8a98591a451a49543504384a154a193814381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081
private theorem box17503_1_gram840_checked : box17503_1_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram839_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram840_run (by decide +kernel)

private def box17503_1_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram839_right.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4a9419183504354a14381a25153a851a884a140a1))).map Grid.toRows)
private def box17503_1_gram841_run0 : Option (Grid 11) := box17503_1_gram841_run0Rows.map Grid.ofRows
private theorem box17503_1_gram841_run0_eq : (box17503_1_gram839_right.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4a9419183504354a14381a25153a851a884a140a1)) = box17503_1_gram841_run0 := by decide +kernel

private def box17503_1_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram841_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4a9419183))).map Grid.toRows)
private def box17503_1_gram841_run8 : Option (Grid 11) := box17503_1_gram841_run8Rows.map Grid.ofRows
private theorem box17503_1_gram841_run8_eq : (box17503_1_gram841_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4a9419183)) = box17503_1_gram841_run8 := by decide +kernel

private theorem box17503_1_gram841_run : box17503_1_gram839_right.bind (run row17503Orientation.signs 16 0x918393a8a94191a4a94191a4a9419183504354a14381a25153a851a884a140a1) = box17503_1_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a94191a4a94191a4a9419183504354a14381a25153a851a884a140a1 box17503_1_gram841_run0_eq (box17503_1_gram841_run8_eq)

private def box17503_1_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram841_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram841_left : Option (Grid 11) := box17503_1_gram841_leftRows.map Grid.ofRows
private theorem box17503_1_gram841_left_eq : splitChild? row17503Orientation.signs box17503_1_gram841_run8 0 0 1 8 (157490653191744) false = box17503_1_gram841_left := by decide +kernel

private def box17503_1_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram841_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram841_right : Option (Grid 11) := box17503_1_gram841_rightRows.map Grid.ofRows
private theorem box17503_1_gram841_right_eq : splitChild? row17503Orientation.signs box17503_1_gram841_run8 0 0 1 8 (157490653191744) true = box17503_1_gram841_right := by decide +kernel

private def box17503_1_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram841_left.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a943954384a1a38193814381a081a94190318031))).map Grid.toRows)
private def box17503_1_gram842_run0 : Option (Grid 11) := box17503_1_gram842_run0Rows.map Grid.ofRows
private theorem box17503_1_gram842_run0_eq : (box17503_1_gram841_left.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a943954384a1a38193814381a081a94190318031)) = box17503_1_gram842_run0 := by decide +kernel

private def box17503_1_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram842_run0.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a9439543))).map Grid.toRows)
private def box17503_1_gram842_run8 : Option (Grid 11) := box17503_1_gram842_run8Rows.map Grid.ofRows
private theorem box17503_1_gram842_run8_eq : (box17503_1_gram842_run0.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a9439543)) = box17503_1_gram842_run8 := by decide +kernel

private def box17503_1_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram842_run8.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4))).map Grid.toRows)
private def box17503_1_gram842_run16 : Option (Grid 11) := box17503_1_gram842_run16Rows.map Grid.ofRows
private theorem box17503_1_gram842_run16_eq : (box17503_1_gram842_run8.bind (run row17503Orientation.signs 8 0x905292a1a921213032a993a890a8a28591a4)) = box17503_1_gram842_run16 := by decide +kernel

private def box17503_1_gram842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram842_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram842_run24 : Option (Grid 11) := box17503_1_gram842_run24Rows.map Grid.ofRows
private theorem box17503_1_gram842_run24_eq : (box17503_1_gram842_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram842_run24 := by decide +kernel

private theorem box17503_1_gram842_run : box17503_1_gram841_left.bind (run row17503Orientation.signs 25 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a943954384a1a38193814381a081a94190318031) = box17503_1_gram842_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a943954384a1a38193814381a081a94190318031 box17503_1_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a9439543 box17503_1_gram842_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a921213032a993a890a8a28591a4 box17503_1_gram842_run16_eq (box17503_1_gram842_run24_eq)))

def box17503_1_gram842 : Tree 11 := .close 25 0x905292a1a921213032a993a890a8a28591a4a943438182a093a850a8a985a943954384a1a38193814381a081a94190318031
private theorem box17503_1_gram842_checked : box17503_1_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram842_run (by decide +kernel)

private def box17503_1_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram841_right.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8a985a9439543a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram843_run0 : Option (Grid 11) := box17503_1_gram843_run0Rows.map Grid.ofRows
private theorem box17503_1_gram843_run0_eq : (box17503_1_gram841_right.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8a985a9439543a38193814381a0818031)) = box17503_1_gram843_run0 := by decide +kernel

private def box17503_1_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram843_run0.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8))).map Grid.toRows)
private def box17503_1_gram843_run8 : Option (Grid 11) := box17503_1_gram843_run8Rows.map Grid.ofRows
private theorem box17503_1_gram843_run8_eq : (box17503_1_gram843_run0.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8)) = box17503_1_gram843_run8 := by decide +kernel

private def box17503_1_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram843_run8.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a285))).map Grid.toRows)
private def box17503_1_gram843_run16 : Option (Grid 11) := box17503_1_gram843_run16Rows.map Grid.ofRows
private theorem box17503_1_gram843_run16_eq : (box17503_1_gram843_run8.bind (run row17503Orientation.signs 8 0x905292a1a25190312130321032a993a8a285)) = box17503_1_gram843_run16 := by decide +kernel

private def box17503_1_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram843_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram843_run24 : Option (Grid 11) := box17503_1_gram843_run24Rows.map Grid.ofRows
private theorem box17503_1_gram843_run24_eq : (box17503_1_gram843_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram843_run24 := by decide +kernel

private theorem box17503_1_gram843_run : box17503_1_gram841_right.bind (run row17503Orientation.signs 25 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8a985a9439543a38193814381a0818031) = box17503_1_gram843_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8a985a9439543a38193814381a0818031 box17503_1_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8 box17503_1_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a25190312130321032a993a8a285 box17503_1_gram843_run16_eq (box17503_1_gram843_run24_eq)))

def box17503_1_gram843 : Tree 11 := .close 25 0x905292a1a25190312130321032a993a8a28591a49183a94382a0215093a851a850a8a985a9439543a38193814381a0818031
private theorem box17503_1_gram843_checked : box17503_1_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram843_run (by decide +kernel)

def box17503_1_gram841 : Tree 11 := .split 16 0x918393a8a94191a4a94191a4a9419183504354a14381a25153a851a884a140a1 1 8 (157490653191744) box17503_1_gram842 box17503_1_gram843
private theorem box17503_1_gram841_checked : box17503_1_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram839_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram841_run box17503_1_gram841_left_eq box17503_1_gram841_right_eq box17503_1_gram842_checked box17503_1_gram843_checked

def box17503_1_gram839 : Tree 11 := .split 12 0x938184a591a454a1a94191a451a4918354a151a851a4a371 8 10 (-52528307726316) box17503_1_gram840 box17503_1_gram841
private theorem box17503_1_gram839_checked : box17503_1_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram831_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram839_run box17503_1_gram839_left_eq box17503_1_gram839_right_eq box17503_1_gram840_checked box17503_1_gram841_checked

def box17503_1_gram831 : Tree 11 := .split 1 0x8031 1 10 (156200421425244) box17503_1_gram832 box17503_1_gram839
private theorem box17503_1_gram831_checked : box17503_1_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram830_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram831_run box17503_1_gram831_left_eq box17503_1_gram831_right_eq box17503_1_gram832_checked box17503_1_gram839_checked

private def box17503_1_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram830_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941918393a8a94191a451a49381a94191a851a891a4a08184318031))).map Grid.toRows)
private def box17503_1_gram844_run0 : Option (Grid 11) := box17503_1_gram844_run0Rows.map Grid.ofRows
private theorem box17503_1_gram844_run0_eq : (box17503_1_gram830_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941918393a8a94191a451a49381a94191a851a891a4a08184318031)) = box17503_1_gram844_run0 := by decide +kernel

private def box17503_1_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram844_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941918393a8a94191a451a4))).map Grid.toRows)
private def box17503_1_gram844_run8 : Option (Grid 11) := box17503_1_gram844_run8Rows.map Grid.ofRows
private theorem box17503_1_gram844_run8_eq : (box17503_1_gram844_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941918393a8a94191a451a4)) = box17503_1_gram844_run8 := by decide +kernel

private def box17503_1_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram844_run8.bind (run row17503Orientation.signs 2 0x51a49183))).map Grid.toRows)
private def box17503_1_gram844_run16 : Option (Grid 11) := box17503_1_gram844_run16Rows.map Grid.ofRows
private theorem box17503_1_gram844_run16_eq : (box17503_1_gram844_run8.bind (run row17503Orientation.signs 2 0x51a49183)) = box17503_1_gram844_run16 := by decide +kernel

private theorem box17503_1_gram844_run : box17503_1_gram830_right.bind (run row17503Orientation.signs 18 0x51a4918354a193a8a941918393a8a94191a451a49381a94191a851a891a4a08184318031) = box17503_1_gram844_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x51a4918354a193a8a941918393a8a94191a451a49381a94191a851a891a4a08184318031 box17503_1_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x51a4918354a193a8a941918393a8a94191a451a4 box17503_1_gram844_run8_eq (box17503_1_gram844_run16_eq))

private def box17503_1_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram844_run16 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram844_left : Option (Grid 11) := box17503_1_gram844_leftRows.map Grid.ofRows
private theorem box17503_1_gram844_left_eq : splitChild? row17503Orientation.signs box17503_1_gram844_run16 0 0 1 10 (156200421425244) false = box17503_1_gram844_left := by decide +kernel

private def box17503_1_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram844_run16 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram844_right : Option (Grid 11) := box17503_1_gram844_rightRows.map Grid.ofRows
private theorem box17503_1_gram844_right_eq : splitChild? row17503Orientation.signs box17503_1_gram844_run16 0 0 1 10 (156200421425244) true = box17503_1_gram844_right := by decide +kernel

private def box17503_1_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram844_left.bind (run row17503Orientation.signs 8 0x93a854a14381a94153a851a891a451a454a1a371))).map Grid.toRows)
private def box17503_1_gram845_run0 : Option (Grid 11) := box17503_1_gram845_run0Rows.map Grid.ofRows
private theorem box17503_1_gram845_run0_eq : (box17503_1_gram844_left.bind (run row17503Orientation.signs 8 0x93a854a14381a94153a851a891a451a454a1a371)) = box17503_1_gram845_run0 := by decide +kernel

private def box17503_1_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram845_run0.bind (run row17503Orientation.signs 2 0x93a854a1))).map Grid.toRows)
private def box17503_1_gram845_run8 : Option (Grid 11) := box17503_1_gram845_run8Rows.map Grid.ofRows
private theorem box17503_1_gram845_run8_eq : (box17503_1_gram845_run0.bind (run row17503Orientation.signs 2 0x93a854a1)) = box17503_1_gram845_run8 := by decide +kernel

private theorem box17503_1_gram845_run : box17503_1_gram844_left.bind (run row17503Orientation.signs 10 0x93a854a14381a94153a851a891a451a454a1a371) = box17503_1_gram845_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a854a14381a94153a851a891a451a454a1a371 box17503_1_gram845_run0_eq (box17503_1_gram845_run8_eq)

private def box17503_1_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram845_run8 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram845_left : Option (Grid 11) := box17503_1_gram845_leftRows.map Grid.ofRows
private theorem box17503_1_gram845_left_eq : splitChild? row17503Orientation.signs box17503_1_gram845_run8 0 0 8 10 (-52528307726316) false = box17503_1_gram845_left := by decide +kernel

private def box17503_1_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram845_run8 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram845_right : Option (Grid 11) := box17503_1_gram845_rightRows.map Grid.ofRows
private theorem box17503_1_gram845_right_eq : splitChild? row17503Orientation.signs box17503_1_gram845_run8 0 0 8 10 (-52528307726316) true = box17503_1_gram845_right := by decide +kernel

private def box17503_1_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram845_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941503153a891a851a8a985954384a1a081))).map Grid.toRows)
private def box17503_1_gram846_run0 : Option (Grid 11) := box17503_1_gram846_run0Rows.map Grid.ofRows
private theorem box17503_1_gram846_run0_eq : (box17503_1_gram845_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941503153a891a851a8a985954384a1a081)) = box17503_1_gram846_run0 := by decide +kernel

private def box17503_1_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram846_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941))).map Grid.toRows)
private def box17503_1_gram846_run8 : Option (Grid 11) := box17503_1_gram846_run8Rows.map Grid.ofRows
private theorem box17503_1_gram846_run8_eq : (box17503_1_gram846_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941)) = box17503_1_gram846_run8 := by decide +kernel

private def box17503_1_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram846_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a8))).map Grid.toRows)
private def box17503_1_gram846_run16 : Option (Grid 11) := box17503_1_gram846_run16Rows.map Grid.ofRows
private theorem box17503_1_gram846_run16_eq : (box17503_1_gram846_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903195a893a8)) = box17503_1_gram846_run16 := by decide +kernel

private def box17503_1_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram846_run16.bind (run row17503Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box17503_1_gram846_run24 : Option (Grid 11) := box17503_1_gram846_run24Rows.map Grid.ofRows
private theorem box17503_1_gram846_run24_eq : (box17503_1_gram846_run16.bind (run row17503Orientation.signs 2 0x931093a8)) = box17503_1_gram846_run24 := by decide +kernel

private theorem box17503_1_gram846_run : box17503_1_gram845_left.bind (run row17503Orientation.signs 26 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941503153a891a851a8a985954384a1a081) = box17503_1_gram846_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941503153a891a851a8a985954384a1a081 box17503_1_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941 box17503_1_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x931093a891a4905292a1a251a941903195a893a8 box17503_1_gram846_run16_eq (box17503_1_gram846_run24_eq)))

def box17503_1_gram846 : Tree 11 := .close 26 0x931093a891a4905292a1a251a941903195a893a891a850a8a98591a4954354a14381a941503153a891a851a8a985954384a1a081
private theorem box17503_1_gram846_checked : box17503_1_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram845_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram846_run (by decide +kernel)

private def box17503_1_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram845_right.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183954354a14381503193a853a851a884a5))).map Grid.toRows)
private def box17503_1_gram847_run0 : Option (Grid 11) := box17503_1_gram847_run0Rows.map Grid.ofRows
private theorem box17503_1_gram847_run0_eq : (box17503_1_gram845_right.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183954354a14381503193a853a851a884a5)) = box17503_1_gram847_run0 := by decide +kernel

private def box17503_1_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram847_run0.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183))).map Grid.toRows)
private def box17503_1_gram847_run8 : Option (Grid 11) := box17503_1_gram847_run8Rows.map Grid.ofRows
private theorem box17503_1_gram847_run8_eq : (box17503_1_gram847_run0.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183)) = box17503_1_gram847_run8 := by decide +kernel

private def box17503_1_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram847_run8.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a941))).map Grid.toRows)
private def box17503_1_gram847_run16 : Option (Grid 11) := box17503_1_gram847_run16Rows.map Grid.ofRows
private theorem box17503_1_gram847_run16_eq : (box17503_1_gram847_run8.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a941)) = box17503_1_gram847_run16 := by decide +kernel

private def box17503_1_gram847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram847_run16.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296))).map Grid.toRows)
private def box17503_1_gram847_run24 : Option (Grid 11) := box17503_1_gram847_run24Rows.map Grid.ofRows
private theorem box17503_1_gram847_run24_eq : (box17503_1_gram847_run16.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296)) = box17503_1_gram847_run24 := by decide +kernel

private theorem box17503_1_gram847_run : box17503_1_gram845_right.bind (run row17503Orientation.signs 32 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183954354a14381503193a853a851a884a5) = box17503_1_gram847_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183954354a14381503193a853a851a884a5 box17503_1_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183 box17503_1_gram847_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a941 box17503_1_gram847_run16_eq (box17503_1_gram847_run24_eq)))

def box17503_1_gram847 : Tree 11 := .close 32 0x90529271903195a893a850a85098729691a4a083905297a192a1a391a251a94195a8a98591a4a941903195a8a9859183954354a14381503193a853a851a884a5
private theorem box17503_1_gram847_checked : box17503_1_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram845_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram847_run (by decide +kernel)

def box17503_1_gram845 : Tree 11 := .split 10 0x93a854a14381a94153a851a891a451a454a1a371 8 10 (-52528307726316) box17503_1_gram846 box17503_1_gram847
private theorem box17503_1_gram845_checked : box17503_1_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram844_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram845_run box17503_1_gram845_left_eq box17503_1_gram845_right_eq box17503_1_gram846_checked box17503_1_gram847_checked

private def box17503_1_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram844_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a851a891a451a484a154a1a081a371a941))).map Grid.toRows)
private def box17503_1_gram848_run0 : Option (Grid 11) := box17503_1_gram848_run0Rows.map Grid.ofRows
private theorem box17503_1_gram848_run0_eq : (box17503_1_gram844_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a851a891a451a484a154a1a081a371a941)) = box17503_1_gram848_run0 := by decide +kernel

private def box17503_1_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a8))).map Grid.toRows)
private def box17503_1_gram848_run8 : Option (Grid 11) := box17503_1_gram848_run8Rows.map Grid.ofRows
private theorem box17503_1_gram848_run8_eq : (box17503_1_gram848_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a8)) = box17503_1_gram848_run8 := by decide +kernel

private def box17503_1_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4))).map Grid.toRows)
private def box17503_1_gram848_run16 : Option (Grid 11) := box17503_1_gram848_run16Rows.map Grid.ofRows
private theorem box17503_1_gram848_run16_eq : (box17503_1_gram848_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4)) = box17503_1_gram848_run16 := by decide +kernel

private def box17503_1_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1))).map Grid.toRows)
private def box17503_1_gram848_run24 : Option (Grid 11) := box17503_1_gram848_run24Rows.map Grid.ofRows
private theorem box17503_1_gram848_run24_eq : (box17503_1_gram848_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1)) = box17503_1_gram848_run24 := by decide +kernel

private def box17503_1_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251))).map Grid.toRows)
private def box17503_1_gram848_run32 : Option (Grid 11) := box17503_1_gram848_run32Rows.map Grid.ofRows
private theorem box17503_1_gram848_run32_eq : (box17503_1_gram848_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251)) = box17503_1_gram848_run32 := by decide +kernel

private def box17503_1_gram848_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a985))).map Grid.toRows)
private def box17503_1_gram848_run40 : Option (Grid 11) := box17503_1_gram848_run40Rows.map Grid.ofRows
private theorem box17503_1_gram848_run40_eq : (box17503_1_gram848_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a985)) = box17503_1_gram848_run40 := by decide +kernel

private def box17503_1_gram848_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram848_run40.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251))).map Grid.toRows)
private def box17503_1_gram848_run48 : Option (Grid 11) := box17503_1_gram848_run48Rows.map Grid.ofRows
private theorem box17503_1_gram848_run48_eq : (box17503_1_gram848_run40.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251)) = box17503_1_gram848_run48 := by decide +kernel

private theorem box17503_1_gram848_run : box17503_1_gram844_right.bind (run row17503Orientation.signs 56 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a851a891a451a484a154a1a081a371a941) = box17503_1_gram848_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a851a891a451a484a154a1a081a371a941 box17503_1_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a8 box17503_1_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4 box17503_1_gram848_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1 box17503_1_gram848_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251 box17503_1_gram848_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a985 box17503_1_gram848_run40_eq (box17503_1_gram848_run48_eq))))))

def box17503_1_gram848 : Tree 11 := .close 56 0x9130931093a891a4905292a1a391a251a941903195a893a891a850a85098a98591a451a4905254a192a150a1a391a251a94195a891a8a98591a451a4954354a1a941903193a853a891a8a98591a451a4954354a14381a941a31093a853a891a851a891a451a484a154a1a081a371a941
private theorem box17503_1_gram848_checked : box17503_1_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram848_run (by decide +kernel)

def box17503_1_gram844 : Tree 11 := .split 18 0x51a4918354a193a8a941918393a8a94191a451a49381a94191a851a891a4a08184318031 1 10 (156200421425244) box17503_1_gram845 box17503_1_gram848
private theorem box17503_1_gram844_checked : box17503_1_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram844_run box17503_1_gram844_left_eq box17503_1_gram844_right_eq box17503_1_gram845_checked box17503_1_gram848_checked

def box17503_1_gram830 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram831 box17503_1_gram844
private theorem box17503_1_gram830_checked : box17503_1_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram820_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram830_run box17503_1_gram830_left_eq box17503_1_gram830_right_eq box17503_1_gram831_checked box17503_1_gram844_checked

def box17503_1_gram820 : Tree 11 := .split 1 0xa371 8 10 (-65487321938682) box17503_1_gram821 box17503_1_gram830
theorem box17503_1_gram820_checked : box17503_1_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram819_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram820_run box17503_1_gram820_left_eq box17503_1_gram820_right_eq box17503_1_gram821_checked box17503_1_gram830_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
