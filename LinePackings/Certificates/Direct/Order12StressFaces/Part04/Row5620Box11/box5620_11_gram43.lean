module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram42_left.bind (run row5620Orientation.signs 7 0x9173716343914031769391434391))).map Grid.toRows)
private def box5620_11_gram43_run0 : Option (Grid 12) := box5620_11_gram43_run0Rows.map Grid.ofRows
private theorem box5620_11_gram43_run0_eq : (box5620_11_gram42_left.bind (run row5620Orientation.signs 7 0x9173716343914031769391434391)) = box5620_11_gram43_run0 := by decide +kernel

private theorem box5620_11_gram43_run : box5620_11_gram42_left.bind (run row5620Orientation.signs 7 0x9173716343914031769391434391) = box5620_11_gram43_run0 :=
  box5620_11_gram43_run0_eq

private def box5620_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram43_run0 0 0 7 9 (-139699185165479) false).map Grid.toRows)
private def box5620_11_gram43_left : Option (Grid 12) := box5620_11_gram43_leftRows.map Grid.ofRows
private theorem box5620_11_gram43_left_eq : splitChild? row5620Orientation.signs box5620_11_gram43_run0 0 0 7 9 (-139699185165479) false = box5620_11_gram43_left := by decide +kernel

private def box5620_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram43_run0 0 0 7 9 (-139699185165479) true).map Grid.toRows)
private def box5620_11_gram43_right : Option (Grid 12) := box5620_11_gram43_rightRows.map Grid.ofRows
private theorem box5620_11_gram43_right_eq : splitChild? row5620Orientation.signs box5620_11_gram43_run0 0 0 7 9 (-139699185165479) true = box5620_11_gram43_right := by decide +kernel

private def box5620_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram43_left.bind (run row5620Orientation.signs 6 0x95a2a291a176a193a697a397))).map Grid.toRows)
private def box5620_11_gram44_run0 : Option (Grid 12) := box5620_11_gram44_run0Rows.map Grid.ofRows
private theorem box5620_11_gram44_run0_eq : (box5620_11_gram43_left.bind (run row5620Orientation.signs 6 0x95a2a291a176a193a697a397)) = box5620_11_gram44_run0 := by decide +kernel

private theorem box5620_11_gram44_run : box5620_11_gram43_left.bind (run row5620Orientation.signs 6 0x95a2a291a176a193a697a397) = box5620_11_gram44_run0 :=
  box5620_11_gram44_run0_eq

private def box5620_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram44_run0 0 0 3 9 (-188475243131565) false).map Grid.toRows)
private def box5620_11_gram44_left : Option (Grid 12) := box5620_11_gram44_leftRows.map Grid.ofRows
private theorem box5620_11_gram44_left_eq : splitChild? row5620Orientation.signs box5620_11_gram44_run0 0 0 3 9 (-188475243131565) false = box5620_11_gram44_left := by decide +kernel

private def box5620_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram44_run0 0 0 3 9 (-188475243131565) true).map Grid.toRows)
private def box5620_11_gram44_right : Option (Grid 12) := box5620_11_gram44_rightRows.map Grid.ofRows
private theorem box5620_11_gram44_right_eq : splitChild? row5620Orientation.signs box5620_11_gram44_run0 0 0 3 9 (-188475243131565) true = box5620_11_gram44_right := by decide +kernel

private def box5620_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram44_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_11_gram45_run0 : Option (Grid 12) := box5620_11_gram45_run0Rows.map Grid.ofRows
private theorem box5620_11_gram45_run0_eq : (box5620_11_gram44_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_11_gram45_run0 := by decide +kernel

private theorem box5620_11_gram45_run : box5620_11_gram44_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_11_gram45_run0 :=
  box5620_11_gram45_run0_eq

def box5620_11_gram45 : Tree 12 := .close 1 0x9031
private theorem box5620_11_gram45_checked : box5620_11_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram45_run (by decide +kernel)

private def box5620_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram44_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190a697a397a17676936193409390639043))).map Grid.toRows)
private def box5620_11_gram46_run0 : Option (Grid 12) := box5620_11_gram46_run0Rows.map Grid.ofRows
private theorem box5620_11_gram46_run0_eq : (box5620_11_gram44_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190a697a397a17676936193409390639043)) = box5620_11_gram46_run0 := by decide +kernel

private def box5620_11_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram46_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190))).map Grid.toRows)
private def box5620_11_gram46_run8 : Option (Grid 12) := box5620_11_gram46_run8Rows.map Grid.ofRows
private theorem box5620_11_gram46_run8_eq : (box5620_11_gram46_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190)) = box5620_11_gram46_run8 := by decide +kernel

private def box5620_11_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram46_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163))).map Grid.toRows)
private def box5620_11_gram46_run16 : Option (Grid 12) := box5620_11_gram46_run16Rows.map Grid.ofRows
private theorem box5620_11_gram46_run16_eq : (box5620_11_gram46_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163)) = box5620_11_gram46_run16 := by decide +kernel

private def box5620_11_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram46_run16.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a29192614031952121905120))).map Grid.toRows)
private def box5620_11_gram46_run24 : Option (Grid 12) := box5620_11_gram46_run24Rows.map Grid.ofRows
private theorem box5620_11_gram46_run24_eq : (box5620_11_gram46_run16.bind (run row5620Orientation.signs 8 0x90a5904350a2a0924391a29192614031952121905120)) = box5620_11_gram46_run24 := by decide +kernel

private def box5620_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram46_run24.bind (run row5620Orientation.signs 3 0x90a5904350a2))).map Grid.toRows)
private def box5620_11_gram46_run32 : Option (Grid 12) := box5620_11_gram46_run32Rows.map Grid.ofRows
private theorem box5620_11_gram46_run32_eq : (box5620_11_gram46_run24.bind (run row5620Orientation.signs 3 0x90a5904350a2)) = box5620_11_gram46_run32 := by decide +kernel

private theorem box5620_11_gram46_run : box5620_11_gram44_right.bind (run row5620Orientation.signs 35 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190a697a397a17676936193409390639043) = box5620_11_gram46_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190a697a397a17676936193409390639043 box5620_11_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190 box5620_11_gram46_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163 box5620_11_gram46_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x90a5904350a2a0924391a29192614031952121905120 box5620_11_gram46_run24_eq (box5620_11_gram46_run32_eq))))

def box5620_11_gram46 : Tree 12 := .close 35 0x90a5904350a2a0924391a2919261403195212190512051a9a097a176a295a193619391737163904395a2a09250924391a29192612190a697a397a17676936193409390639043
private theorem box5620_11_gram46_checked : box5620_11_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram46_run (by decide +kernel)

def box5620_11_gram44 : Tree 12 := .split 6 0x95a2a291a176a193a697a397 3 9 (-188475243131565) box5620_11_gram45 box5620_11_gram46
private theorem box5620_11_gram44_checked : box5620_11_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram44_run box5620_11_gram44_left_eq box5620_11_gram44_right_eq box5620_11_gram45_checked box5620_11_gram46_checked

private def box5620_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram43_right.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a16343919341a39791739341a697769343919173))).map Grid.toRows)
private def box5620_11_gram47_run0 : Option (Grid 12) := box5620_11_gram47_run0Rows.map Grid.ofRows
private theorem box5620_11_gram47_run0_eq : (box5620_11_gram43_right.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a16343919341a39791739341a697769343919173)) = box5620_11_gram47_run0 := by decide +kernel

private def box5620_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run0.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a1634391))).map Grid.toRows)
private def box5620_11_gram47_run8 : Option (Grid 12) := box5620_11_gram47_run8Rows.map Grid.ofRows
private theorem box5620_11_gram47_run8_eq : (box5620_11_gram47_run0.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a1634391)) = box5620_11_gram47_run8 := by decide +kernel

private def box5620_11_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run8.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391))).map Grid.toRows)
private def box5620_11_gram47_run16 : Option (Grid 12) := box5620_11_gram47_run16Rows.map Grid.ofRows
private theorem box5620_11_gram47_run16_eq : (box5620_11_gram47_run8.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391)) = box5620_11_gram47_run16 := by decide +kernel

private def box5620_11_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run16.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a193))).map Grid.toRows)
private def box5620_11_gram47_run24 : Option (Grid 12) := box5620_11_gram47_run24Rows.map Grid.ofRows
private theorem box5620_11_gram47_run24_eq : (box5620_11_gram47_run16.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a193)) = box5620_11_gram47_run24 := by decide +kernel

private def box5620_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run24.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391))).map Grid.toRows)
private def box5620_11_gram47_run32 : Option (Grid 12) := box5620_11_gram47_run32Rows.map Grid.ofRows
private theorem box5620_11_gram47_run32_eq : (box5620_11_gram47_run24.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391)) = box5620_11_gram47_run32 := by decide +kernel

private def box5620_11_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run32.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295))).map Grid.toRows)
private def box5620_11_gram47_run40 : Option (Grid 12) := box5620_11_gram47_run40Rows.map Grid.ofRows
private theorem box5620_11_gram47_run40_eq : (box5620_11_gram47_run32.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295)) = box5620_11_gram47_run40 := by decide +kernel

private def box5620_11_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_run40.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092))).map Grid.toRows)
private def box5620_11_gram47_run48 : Option (Grid 12) := box5620_11_gram47_run48Rows.map Grid.ofRows
private theorem box5620_11_gram47_run48_eq : (box5620_11_gram47_run40.bind (run row5620Orientation.signs 8 0xa397a295a1939173a163906395a25092)) = box5620_11_gram47_run48 := by decide +kernel

private theorem box5620_11_gram47_run : box5620_11_gram43_right.bind (run row5620Orientation.signs 56 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a16343919341a39791739341a697769343919173) = box5620_11_gram47_run48 :=
  run_from_eq row5620Orientation.signs 8 48 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a16343919341a39791739341a697769343919173 box5620_11_gram47_run0_eq (run_from_eq row5620Orientation.signs 8 40 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a1634391 box5620_11_gram47_run8_eq (run_from_eq row5620Orientation.signs 8 32 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391 box5620_11_gram47_run16_eq (run_from_eq row5620Orientation.signs 8 24 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a193 box5620_11_gram47_run24_eq (run_from_eq row5620Orientation.signs 8 16 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391 box5620_11_gram47_run32_eq (run_from_eq row5620Orientation.signs 8 8 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295 box5620_11_gram47_run40_eq (box5620_11_gram47_run48_eq))))))

private def box5620_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram47_run48 0 0 3 9 (-185531024570995) false).map Grid.toRows)
private def box5620_11_gram47_left : Option (Grid 12) := box5620_11_gram47_leftRows.map Grid.ofRows
private theorem box5620_11_gram47_left_eq : splitChild? row5620Orientation.signs box5620_11_gram47_run48 0 0 3 9 (-185531024570995) false = box5620_11_gram47_left := by decide +kernel

private def box5620_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram47_run48 0 0 3 9 (-185531024570995) true).map Grid.toRows)
private def box5620_11_gram47_right : Option (Grid 12) := box5620_11_gram47_rightRows.map Grid.ofRows
private theorem box5620_11_gram47_right_eq : splitChild? row5620Orientation.signs box5620_11_gram47_run48 0 0 3 9 (-185531024570995) true = box5620_11_gram47_right := by decide +kernel

private def box5620_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_11_gram48_run0 : Option (Grid 12) := box5620_11_gram48_run0Rows.map Grid.ofRows
private theorem box5620_11_gram48_run0_eq : (box5620_11_gram47_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_11_gram48_run0 := by decide +kernel

private theorem box5620_11_gram48_run : box5620_11_gram47_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_11_gram48_run0 :=
  box5620_11_gram48_run0_eq

def box5620_11_gram48 : Tree 12 := .close 1 0x9031
private theorem box5620_11_gram48_checked : box5620_11_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram48_run (by decide +kernel)

private def box5620_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram47_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a1902190a295a193619391739063904395a2a0924391a291926140312190))).map Grid.toRows)
private def box5620_11_gram49_run0 : Option (Grid 12) := box5620_11_gram49_run0Rows.map Grid.ofRows
private theorem box5620_11_gram49_run0_eq : (box5620_11_gram47_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a1902190a295a193619391739063904395a2a0924391a291926140312190)) = box5620_11_gram49_run0 := by decide +kernel

private def box5620_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram49_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a1902190a295a193619391739063))).map Grid.toRows)
private def box5620_11_gram49_run8 : Option (Grid 12) := box5620_11_gram49_run8Rows.map Grid.ofRows
private theorem box5620_11_gram49_run8_eq : (box5620_11_gram49_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a1902190a295a193619391739063)) = box5620_11_gram49_run8 := by decide +kernel

private def box5620_11_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram49_run8.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29192617590))).map Grid.toRows)
private def box5620_11_gram49_run16 : Option (Grid 12) := box5620_11_gram49_run16Rows.map Grid.ofRows
private theorem box5620_11_gram49_run16_eq : (box5620_11_gram49_run8.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29192617590)) = box5620_11_gram49_run16 := by decide +kernel

private theorem box5620_11_gram49_run : box5620_11_gram47_right.bind (run row5620Orientation.signs 22 0x72a5a29595a2a291926175907290a1902190a295a193619391739063904395a2a0924391a291926140312190) = box5620_11_gram49_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a5a29595a2a291926175907290a1902190a295a193619391739063904395a2a0924391a291926140312190 box5620_11_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a29595a2a291926175907290a1902190a295a193619391739063 box5620_11_gram49_run8_eq (box5620_11_gram49_run16_eq))

def box5620_11_gram49 : Tree 12 := .close 22 0x72a5a29595a2a291926175907290a1902190a295a193619391739063904395a2a0924391a291926140312190
private theorem box5620_11_gram49_checked : box5620_11_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram49_run (by decide +kernel)

def box5620_11_gram47 : Tree 12 := .split 56 0xa397a295a1939173a163906395a25092a6914391a291926193412190a397a295a1939173a1639063904395a2a6914391a2919261934140312190a397a295a19340939173a1639063904395a2a6914391a291926193414031a1939173a16343919341a39791739341a697769343919173 3 9 (-185531024570995) box5620_11_gram48 box5620_11_gram49
private theorem box5620_11_gram47_checked : box5620_11_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram47_run box5620_11_gram47_left_eq box5620_11_gram47_right_eq box5620_11_gram48_checked box5620_11_gram49_checked

def box5620_11_gram43 : Tree 12 := .split 7 0x9173716343914031769391434391 7 9 (-139699185165479) box5620_11_gram44 box5620_11_gram47
theorem box5620_11_gram43_checked : box5620_11_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram43_run box5620_11_gram43_left_eq box5620_11_gram43_right_eq box5620_11_gram44_checked box5620_11_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
