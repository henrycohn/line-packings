module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_14_gram19_run : box13172_14_gram18_left.bind (run row13172Orientation.signs 0 0x0) = box13172_14_gram18_left :=
  run_from_zero row13172Orientation.signs 0 box13172_14_gram18_left

private def box13172_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram18_left 0 0 3 10 (-107768652374050) false).map Grid.toRows)
private def box13172_14_gram19_left : Option (Grid 12) := box13172_14_gram19_leftRows.map Grid.ofRows
private theorem box13172_14_gram19_left_eq : splitChild? row13172Orientation.signs box13172_14_gram18_left 0 0 3 10 (-107768652374050) false = box13172_14_gram19_left := by decide +kernel

private def box13172_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram18_left 0 0 3 10 (-107768652374050) true).map Grid.toRows)
private def box13172_14_gram19_right : Option (Grid 12) := box13172_14_gram19_rightRows.map Grid.ofRows
private theorem box13172_14_gram19_right_eq : splitChild? row13172Orientation.signs box13172_14_gram18_left 0 0 3 10 (-107768652374050) true = box13172_14_gram19_right := by decide +kernel

private def box13172_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram19_left.bind (run row13172Orientation.signs 26 0x8730b3a853a7a574a8b35483a8738473704340718730b3a853a7a5745483a873847370434071873070434071b3a770a3a073a031))).map Grid.toRows)
private def box13172_14_gram20_run0 : Option (Grid 12) := box13172_14_gram20_run0Rows.map Grid.ofRows
private theorem box13172_14_gram20_run0_eq : (box13172_14_gram19_left.bind (run row13172Orientation.signs 26 0x8730b3a853a7a574a8b35483a8738473704340718730b3a853a7a5745483a873847370434071873070434071b3a770a3a073a031)) = box13172_14_gram20_run0 := by decide +kernel

private theorem box13172_14_gram20_run : box13172_14_gram19_left.bind (run row13172Orientation.signs 26 0x8730b3a853a7a574a8b35483a8738473704340718730b3a853a7a5745483a873847370434071873070434071b3a770a3a073a031) = box13172_14_gram20_run0 :=
  box13172_14_gram20_run0_eq

private def box13172_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram20_run0 0 0 3 4 (48770781360442) false).map Grid.toRows)
private def box13172_14_gram20_left : Option (Grid 12) := box13172_14_gram20_leftRows.map Grid.ofRows
private theorem box13172_14_gram20_left_eq : splitChild? row13172Orientation.signs box13172_14_gram20_run0 0 0 3 4 (48770781360442) false = box13172_14_gram20_left := by decide +kernel

private def box13172_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram20_run0 0 0 3 4 (48770781360442) true).map Grid.toRows)
private def box13172_14_gram20_right : Option (Grid 12) := box13172_14_gram20_rightRows.map Grid.ofRows
private theorem box13172_14_gram20_right_eq : splitChild? row13172Orientation.signs box13172_14_gram20_run0 0 0 3 4 (48770781360442) true = box13172_14_gram20_right := by decide +kernel

private def box13172_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram20_left.bind (run row13172Orientation.signs 16 0x54a3a5835483a873875343bab3a8a3b4b3a45384a574537474a3548384738431))).map Grid.toRows)
private def box13172_14_gram21_run0 : Option (Grid 12) := box13172_14_gram21_run0Rows.map Grid.ofRows
private theorem box13172_14_gram21_run0_eq : (box13172_14_gram20_left.bind (run row13172Orientation.signs 16 0x54a3a5835483a873875343bab3a8a3b4b3a45384a574537474a3548384738431)) = box13172_14_gram21_run0 := by decide +kernel

private theorem box13172_14_gram21_run : box13172_14_gram20_left.bind (run row13172Orientation.signs 16 0x54a3a5835483a873875343bab3a8a3b4b3a45384a574537474a3548384738431) = box13172_14_gram21_run0 :=
  box13172_14_gram21_run0_eq

def box13172_14_gram21 : Tree 12 := .close 16 0x54a3a5835483a873875343bab3a8a3b4b3a45384a574537474a3548384738431
private theorem box13172_14_gram21_checked : box13172_14_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram21_run (by decide +kernel)

private def box13172_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram20_right.bind (run row13172Orientation.signs 27 0xb3a4537453a8b3a7b7835483b3a7b783b3a8b3a7b783a8738753b3a8b38553745483a873847387534270327053745483847370434031))).map Grid.toRows)
private def box13172_14_gram22_run0 : Option (Grid 12) := box13172_14_gram22_run0Rows.map Grid.ofRows
private theorem box13172_14_gram22_run0_eq : (box13172_14_gram20_right.bind (run row13172Orientation.signs 27 0xb3a4537453a8b3a7b7835483b3a7b783b3a8b3a7b783a8738753b3a8b38553745483a873847387534270327053745483847370434031)) = box13172_14_gram22_run0 := by decide +kernel

private theorem box13172_14_gram22_run : box13172_14_gram20_right.bind (run row13172Orientation.signs 27 0xb3a4537453a8b3a7b7835483b3a7b783b3a8b3a7b783a8738753b3a8b38553745483a873847387534270327053745483847370434031) = box13172_14_gram22_run0 :=
  box13172_14_gram22_run0_eq

private def box13172_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram22_run0 0 0 3 10 (-117924729310896) false).map Grid.toRows)
private def box13172_14_gram22_left : Option (Grid 12) := box13172_14_gram22_leftRows.map Grid.ofRows
private theorem box13172_14_gram22_left_eq : splitChild? row13172Orientation.signs box13172_14_gram22_run0 0 0 3 10 (-117924729310896) false = box13172_14_gram22_left := by decide +kernel

private def box13172_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram22_run0 0 0 3 10 (-117924729310896) true).map Grid.toRows)
private def box13172_14_gram22_right : Option (Grid 12) := box13172_14_gram22_rightRows.map Grid.ofRows
private theorem box13172_14_gram22_right_eq : splitChild? row13172Orientation.signs box13172_14_gram22_run0 0 0 3 10 (-117924729310896) true = box13172_14_gram22_right := by decide +kernel

private def box13172_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram22_left.bind (run row13172Orientation.signs 32 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b354b392b384537453b94386b953a842b593845374b254a5b354b384537453b94353a893845374a8b3a5b354b37483845353a85374a5b354b3b3a853a8a5b3a873))).map Grid.toRows)
private def box13172_14_gram23_run0 : Option (Grid 12) := box13172_14_gram23_run0Rows.map Grid.ofRows
private theorem box13172_14_gram23_run0_eq : (box13172_14_gram22_left.bind (run row13172Orientation.signs 32 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b354b392b384537453b94386b953a842b593845374b254a5b354b384537453b94353a893845374a8b3a5b354b37483845353a85374a5b354b3b3a853a8a5b3a873)) = box13172_14_gram23_run0 := by decide +kernel

private def box13172_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram23_run0.bind (run row13172Orientation.signs 32 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b3))).map Grid.toRows)
private def box13172_14_gram23_run32 : Option (Grid 12) := box13172_14_gram23_run32Rows.map Grid.ofRows
private theorem box13172_14_gram23_run32_eq : (box13172_14_gram23_run0.bind (run row13172Orientation.signs 32 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b3)) = box13172_14_gram23_run32 := by decide +kernel

private def box13172_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram23_run32.bind (run row13172Orientation.signs 9 0xa9b8b29642b592b3b9433240b29642b592b3))).map Grid.toRows)
private def box13172_14_gram23_run64 : Option (Grid 12) := box13172_14_gram23_run64Rows.map Grid.ofRows
private theorem box13172_14_gram23_run64_eq : (box13172_14_gram23_run32.bind (run row13172Orientation.signs 9 0xa9b8b29642b592b3b9433240b29642b592b3)) = box13172_14_gram23_run64 := by decide +kernel

private theorem box13172_14_gram23_run : box13172_14_gram22_left.bind (run row13172Orientation.signs 73 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b354b392b384537453b94386b953a842b593845374b254a5b354b384537453b94353a893845374a8b3a5b354b37483845353a85374a5b354b3b3a853a8a5b3a873) = box13172_14_gram23_run64 :=
  run_from_eq row13172Orientation.signs 32 41 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b354b392b384537453b94386b953a842b593845374b254a5b354b384537453b94353a893845374a8b3a5b354b37483845353a85374a5b354b3b3a853a8a5b3a873 box13172_14_gram23_run0_eq (run_from_eq row13172Orientation.signs 32 9 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b3 box13172_14_gram23_run32_eq (box13172_14_gram23_run64_eq))

private def box13172_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram23_run64 0 0 3 4 (58766990911308) false).map Grid.toRows)
private def box13172_14_gram23_left : Option (Grid 12) := box13172_14_gram23_leftRows.map Grid.ofRows
private theorem box13172_14_gram23_left_eq : splitChild? row13172Orientation.signs box13172_14_gram23_run64 0 0 3 4 (58766990911308) false = box13172_14_gram23_left := by decide +kernel

private def box13172_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram23_run64 0 0 3 4 (58766990911308) true).map Grid.toRows)
private def box13172_14_gram23_right : Option (Grid 12) := box13172_14_gram23_rightRows.map Grid.ofRows
private theorem box13172_14_gram23_right_eq : splitChild? row13172Orientation.signs box13172_14_gram23_run64 0 0 3 4 (58766990911308) true = box13172_14_gram23_right := by decide +kernel

private def box13172_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram23_left.bind (run row13172Orientation.signs 2 0x54a3a573))).map Grid.toRows)
private def box13172_14_gram24_run0 : Option (Grid 12) := box13172_14_gram24_run0Rows.map Grid.ofRows
private theorem box13172_14_gram24_run0_eq : (box13172_14_gram23_left.bind (run row13172Orientation.signs 2 0x54a3a573)) = box13172_14_gram24_run0 := by decide +kernel

private theorem box13172_14_gram24_run : box13172_14_gram23_left.bind (run row13172Orientation.signs 2 0x54a3a573) = box13172_14_gram24_run0 :=
  box13172_14_gram24_run0_eq

def box13172_14_gram24 : Tree 12 := .close 2 0x54a3a573
private theorem box13172_14_gram24_checked : box13172_14_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram24_run (by decide +kernel)

private def box13172_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram23_right.bind (run row13172Orientation.signs 32 0x82758294825492b342b354a372a3a583548384738453b253a25332404230b3a832a7a29672b542b5b875b7a4b3a493845374a9b354b374a37483a57387538453b943924340313240))).map Grid.toRows)
private def box13172_14_gram25_run0 : Option (Grid 12) := box13172_14_gram25_run0Rows.map Grid.ofRows
private theorem box13172_14_gram25_run0_eq : (box13172_14_gram23_right.bind (run row13172Orientation.signs 32 0x82758294825492b342b354a372a3a583548384738453b253a25332404230b3a832a7a29672b542b5b875b7a4b3a493845374a9b354b374a37483a57387538453b943924340313240)) = box13172_14_gram25_run0 := by decide +kernel

private def box13172_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram25_run0.bind (run row13172Orientation.signs 4 0x82758294825492b3))).map Grid.toRows)
private def box13172_14_gram25_run32 : Option (Grid 12) := box13172_14_gram25_run32Rows.map Grid.ofRows
private theorem box13172_14_gram25_run32_eq : (box13172_14_gram25_run0.bind (run row13172Orientation.signs 4 0x82758294825492b3)) = box13172_14_gram25_run32 := by decide +kernel

private theorem box13172_14_gram25_run : box13172_14_gram23_right.bind (run row13172Orientation.signs 36 0x82758294825492b342b354a372a3a583548384738453b253a25332404230b3a832a7a29672b542b5b875b7a4b3a493845374a9b354b374a37483a57387538453b943924340313240) = box13172_14_gram25_run32 :=
  run_from_eq row13172Orientation.signs 32 4 0x82758294825492b342b354a372a3a583548384738453b253a25332404230b3a832a7a29672b542b5b875b7a4b3a493845374a9b354b374a37483a57387538453b943924340313240 box13172_14_gram25_run0_eq (box13172_14_gram25_run32_eq)

def box13172_14_gram25 : Tree 12 := .close 36 0x82758294825492b342b354a372a3a583548384738453b253a25332404230b3a832a7a29672b542b5b875b7a4b3a493845374a9b354b374a37483a57387538453b943924340313240
private theorem box13172_14_gram25_checked : box13172_14_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram25_run (by decide +kernel)

def box13172_14_gram23 : Tree 12 := .split 73 0xa9b8b29642b592b3b9433240b29642b592b33240b29642b592b33240b6a8b29642b5938453749243324086b9b29642b5b254b6a8b29642b554b392b384537453b94386b9b6a853a8b29693845374b254a5b354b392b384537453b94386b953a842b593845374b254a5b354b384537453b94353a893845374a8b3a5b354b37483845353a85374a5b354b3b3a853a8a5b3a873 3 4 (58766990911308) box13172_14_gram24 box13172_14_gram25
private theorem box13172_14_gram23_checked : box13172_14_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram23_run box13172_14_gram23_left_eq box13172_14_gram23_right_eq box13172_14_gram24_checked box13172_14_gram25_checked

private def box13172_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram22_right.bind (run row13172Orientation.signs 11 0xa583a54343bab3a853a8b3a4a574537454b374a3a873))).map Grid.toRows)
private def box13172_14_gram26_run0 : Option (Grid 12) := box13172_14_gram26_run0Rows.map Grid.ofRows
private theorem box13172_14_gram26_run0_eq : (box13172_14_gram22_right.bind (run row13172Orientation.signs 11 0xa583a54343bab3a853a8b3a4a574537454b374a3a873)) = box13172_14_gram26_run0 := by decide +kernel

private theorem box13172_14_gram26_run : box13172_14_gram22_right.bind (run row13172Orientation.signs 11 0xa583a54343bab3a853a8b3a4a574537454b374a3a873) = box13172_14_gram26_run0 :=
  box13172_14_gram26_run0_eq

def box13172_14_gram26 : Tree 12 := .close 11 0xa583a54343bab3a853a8b3a4a574537454b374a3a873
private theorem box13172_14_gram26_checked : box13172_14_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram26_run (by decide +kernel)

def box13172_14_gram22 : Tree 12 := .split 27 0xb3a4537453a8b3a7b7835483b3a7b783b3a8b3a7b783a8738753b3a8b38553745483a873847387534270327053745483847370434031 3 10 (-117924729310896) box13172_14_gram23 box13172_14_gram26
private theorem box13172_14_gram22_checked : box13172_14_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram22_run box13172_14_gram22_left_eq box13172_14_gram22_right_eq box13172_14_gram23_checked box13172_14_gram26_checked

def box13172_14_gram20 : Tree 12 := .split 26 0x8730b3a853a7a574a8b35483a8738473704340718730b3a853a7a5745483a873847370434071873070434071b3a770a3a073a031 3 4 (48770781360442) box13172_14_gram21 box13172_14_gram22
private theorem box13172_14_gram20_checked : box13172_14_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram20_run box13172_14_gram20_left_eq box13172_14_gram20_right_eq box13172_14_gram21_checked box13172_14_gram22_checked

private def box13172_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram19_right.bind (run row13172Orientation.signs 3 0x7032b3a732a7))).map Grid.toRows)
private def box13172_14_gram27_run0 : Option (Grid 12) := box13172_14_gram27_run0Rows.map Grid.ofRows
private theorem box13172_14_gram27_run0_eq : (box13172_14_gram19_right.bind (run row13172Orientation.signs 3 0x7032b3a732a7)) = box13172_14_gram27_run0 := by decide +kernel

private theorem box13172_14_gram27_run : box13172_14_gram19_right.bind (run row13172Orientation.signs 3 0x7032b3a732a7) = box13172_14_gram27_run0 :=
  box13172_14_gram27_run0_eq

private def box13172_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram27_run0 0 0 3 4 (48770781360442) false).map Grid.toRows)
private def box13172_14_gram27_left : Option (Grid 12) := box13172_14_gram27_leftRows.map Grid.ofRows
private theorem box13172_14_gram27_left_eq : splitChild? row13172Orientation.signs box13172_14_gram27_run0 0 0 3 4 (48770781360442) false = box13172_14_gram27_left := by decide +kernel

private def box13172_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram27_run0 0 0 3 4 (48770781360442) true).map Grid.toRows)
private def box13172_14_gram27_right : Option (Grid 12) := box13172_14_gram27_rightRows.map Grid.ofRows
private theorem box13172_14_gram27_right_eq : splitChild? row13172Orientation.signs box13172_14_gram27_run0 0 0 3 4 (48770781360442) true = box13172_14_gram27_right := by decide +kernel

private def box13172_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram27_left.bind (run row13172Orientation.signs 5 0xb48384738730b3a47043))).map Grid.toRows)
private def box13172_14_gram28_run0 : Option (Grid 12) := box13172_14_gram28_run0Rows.map Grid.ofRows
private theorem box13172_14_gram28_run0_eq : (box13172_14_gram27_left.bind (run row13172Orientation.signs 5 0xb48384738730b3a47043)) = box13172_14_gram28_run0 := by decide +kernel

private theorem box13172_14_gram28_run : box13172_14_gram27_left.bind (run row13172Orientation.signs 5 0xb48384738730b3a47043) = box13172_14_gram28_run0 :=
  box13172_14_gram28_run0_eq

def box13172_14_gram28 : Tree 12 := .close 5 0xb48384738730b3a47043
private theorem box13172_14_gram28_checked : box13172_14_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram28_run (by decide +kernel)

private def box13172_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031))).map Grid.toRows)
private def box13172_14_gram29_run0 : Option (Grid 12) := box13172_14_gram29_run0Rows.map Grid.ofRows
private theorem box13172_14_gram29_run0_eq : (box13172_14_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031)) = box13172_14_gram29_run0 := by decide +kernel

private theorem box13172_14_gram29_run : box13172_14_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031) = box13172_14_gram29_run0 :=
  box13172_14_gram29_run0_eq

def box13172_14_gram29 : Tree 12 := .close 6 0xa043a031a0737043a0414031
private theorem box13172_14_gram29_checked : box13172_14_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram29_run (by decide +kernel)

def box13172_14_gram27 : Tree 12 := .split 3 0x7032b3a732a7 3 4 (48770781360442) box13172_14_gram28 box13172_14_gram29
private theorem box13172_14_gram27_checked : box13172_14_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram27_run box13172_14_gram27_left_eq box13172_14_gram27_right_eq box13172_14_gram28_checked box13172_14_gram29_checked

def box13172_14_gram19 : Tree 12 := .split 0 0x0 3 10 (-107768652374050) box13172_14_gram20 box13172_14_gram27
theorem box13172_14_gram19_checked : box13172_14_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram19_run box13172_14_gram19_left_eq box13172_14_gram19_right_eq box13172_14_gram20_checked box13172_14_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
