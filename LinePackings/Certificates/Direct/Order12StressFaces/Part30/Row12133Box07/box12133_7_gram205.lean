module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_7_gram205_run : box12133_7_gram204_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram204_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram204_left

private def box12133_7_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_left 0 0 4 8 (98352620757526) false).map Grid.toRows)
private def box12133_7_gram205_left : Option (Grid 12) := box12133_7_gram205_leftRows.map Grid.ofRows
private theorem box12133_7_gram205_left_eq : splitChild? row12133Orientation.signs box12133_7_gram204_left 0 0 4 8 (98352620757526) false = box12133_7_gram205_left := by decide +kernel

private def box12133_7_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_left 0 0 4 8 (98352620757526) true).map Grid.toRows)
private def box12133_7_gram205_right : Option (Grid 12) := box12133_7_gram205_rightRows.map Grid.ofRows
private theorem box12133_7_gram205_right_eq : splitChild? row12133Orientation.signs box12133_7_gram204_left 0 0 4 8 (98352620757526) true = box12133_7_gram205_right := by decide +kernel

private theorem box12133_7_gram206_run : box12133_7_gram205_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram205_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram205_left

private def box12133_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram205_left 0 0 1 10 (160344178163677) false).map Grid.toRows)
private def box12133_7_gram206_left : Option (Grid 12) := box12133_7_gram206_leftRows.map Grid.ofRows
private theorem box12133_7_gram206_left_eq : splitChild? row12133Orientation.signs box12133_7_gram205_left 0 0 1 10 (160344178163677) false = box12133_7_gram206_left := by decide +kernel

private def box12133_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram205_left 0 0 1 10 (160344178163677) true).map Grid.toRows)
private def box12133_7_gram206_right : Option (Grid 12) := box12133_7_gram206_rightRows.map Grid.ofRows
private theorem box12133_7_gram206_right_eq : splitChild? row12133Orientation.signs box12133_7_gram205_left 0 0 1 10 (160344178163677) true = box12133_7_gram206_right := by decide +kernel

private theorem box12133_7_gram207_run : box12133_7_gram206_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram206_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram206_left

private def box12133_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram206_left 0 0 1 8 (70838004121503) false).map Grid.toRows)
private def box12133_7_gram207_left : Option (Grid 12) := box12133_7_gram207_leftRows.map Grid.ofRows
private theorem box12133_7_gram207_left_eq : splitChild? row12133Orientation.signs box12133_7_gram206_left 0 0 1 8 (70838004121503) false = box12133_7_gram207_left := by decide +kernel

private def box12133_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram206_left 0 0 1 8 (70838004121503) true).map Grid.toRows)
private def box12133_7_gram207_right : Option (Grid 12) := box12133_7_gram207_rightRows.map Grid.ofRows
private theorem box12133_7_gram207_right_eq : splitChild? row12133Orientation.signs box12133_7_gram206_left 0 0 1 8 (70838004121503) true = box12133_7_gram207_right := by decide +kernel

private def box12133_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram207_left.bind (run row12133Orientation.signs 5 0x96b88671618343818731))).map Grid.toRows)
private def box12133_7_gram208_run0 : Option (Grid 12) := box12133_7_gram208_run0Rows.map Grid.ofRows
private theorem box12133_7_gram208_run0_eq : (box12133_7_gram207_left.bind (run row12133Orientation.signs 5 0x96b88671618343818731)) = box12133_7_gram208_run0 := by decide +kernel

private theorem box12133_7_gram208_run : box12133_7_gram207_left.bind (run row12133Orientation.signs 5 0x96b88671618343818731) = box12133_7_gram208_run0 :=
  box12133_7_gram208_run0_eq

private def box12133_7_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram208_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram208_left : Option (Grid 12) := box12133_7_gram208_leftRows.map Grid.ofRows
private theorem box12133_7_gram208_left_eq : splitChild? row12133Orientation.signs box12133_7_gram208_run0 0 0 4 8 (59749611115153) false = box12133_7_gram208_left := by decide +kernel

private def box12133_7_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram208_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram208_right : Option (Grid 12) := box12133_7_gram208_rightRows.map Grid.ofRows
private theorem box12133_7_gram208_right_eq : splitChild? row12133Orientation.signs box12133_7_gram208_run0 0 0 4 8 (59749611115153) true = box12133_7_gram208_right := by decide +kernel

private def box12133_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram208_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841))).map Grid.toRows)
private def box12133_7_gram209_run0 : Option (Grid 12) := box12133_7_gram209_run0Rows.map Grid.ofRows
private theorem box12133_7_gram209_run0_eq : (box12133_7_gram208_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841)) = box12133_7_gram209_run0 := by decide +kernel

private theorem box12133_7_gram209_run : box12133_7_gram208_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841) = box12133_7_gram209_run0 :=
  box12133_7_gram209_run0_eq

private def box12133_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram209_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram209_left : Option (Grid 12) := box12133_7_gram209_leftRows.map Grid.ofRows
private theorem box12133_7_gram209_left_eq : splitChild? row12133Orientation.signs box12133_7_gram209_run0 0 0 1 10 (137144582048527) false = box12133_7_gram209_left := by decide +kernel

private def box12133_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram209_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram209_right : Option (Grid 12) := box12133_7_gram209_rightRows.map Grid.ofRows
private theorem box12133_7_gram209_right_eq : splitChild? row12133Orientation.signs box12133_7_gram209_run0 0 0 1 10 (137144582048527) true = box12133_7_gram209_right := by decide +kernel

private def box12133_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram209_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_7_gram210_run0 : Option (Grid 12) := box12133_7_gram210_run0Rows.map Grid.ofRows
private theorem box12133_7_gram210_run0_eq : (box12133_7_gram209_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_7_gram210_run0 := by decide +kernel

private theorem box12133_7_gram210_run : box12133_7_gram209_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_7_gram210_run0 :=
  box12133_7_gram210_run0_eq

private def box12133_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram210_run0 0 0 1 8 (48187109742757) false).map Grid.toRows)
private def box12133_7_gram210_left : Option (Grid 12) := box12133_7_gram210_leftRows.map Grid.ofRows
private theorem box12133_7_gram210_left_eq : splitChild? row12133Orientation.signs box12133_7_gram210_run0 0 0 1 8 (48187109742757) false = box12133_7_gram210_left := by decide +kernel

private def box12133_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram210_run0 0 0 1 8 (48187109742757) true).map Grid.toRows)
private def box12133_7_gram210_right : Option (Grid 12) := box12133_7_gram210_rightRows.map Grid.ofRows
private theorem box12133_7_gram210_right_eq : splitChild? row12133Orientation.signs box12133_7_gram210_run0 0 0 1 8 (48187109742757) true = box12133_7_gram210_right := by decide +kernel

private def box12133_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram210_left.bind (run row12133Orientation.signs 18 0x40b3b062b2716084b243b78142a0431042106487b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_7_gram211_run0 : Option (Grid 12) := box12133_7_gram211_run0Rows.map Grid.ofRows
private theorem box12133_7_gram211_run0_eq : (box12133_7_gram210_left.bind (run row12133Orientation.signs 18 0x40b3b062b2716084b243b78142a0431042106487b1834381a08140818671a84180418731)) = box12133_7_gram211_run0 := by decide +kernel

private theorem box12133_7_gram211_run : box12133_7_gram210_left.bind (run row12133Orientation.signs 18 0x40b3b062b2716084b243b78142a0431042106487b1834381a08140818671a84180418731) = box12133_7_gram211_run0 :=
  box12133_7_gram211_run0_eq

def box12133_7_gram211 : Tree 12 := .close 18 0x40b3b062b2716084b243b78142a0431042106487b1834381a08140818671a84180418731
private theorem box12133_7_gram211_checked : box12133_7_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram211_run (by decide +kernel)

private def box12133_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram210_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba408240324042106084b062b2a121306420ba85a28560848671b5808240324050a942a0ba40a940a8406420ba81a041904143104210b19882a59184b08490844081a84187318031))).map Grid.toRows)
private def box12133_7_gram212_run0 : Option (Grid 12) := box12133_7_gram212_run0Rows.map Grid.ofRows
private theorem box12133_7_gram212_run0_eq : (box12133_7_gram210_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba408240324042106084b062b2a121306420ba85a28560848671b5808240324050a942a0ba40a940a8406420ba81a041904143104210b19882a59184b08490844081a84187318031)) = box12133_7_gram212_run0 := by decide +kernel

private def box12133_7_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram212_run0.bind (run row12133Orientation.signs 25 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba40824032404210))).map Grid.toRows)
private def box12133_7_gram212_run32 : Option (Grid 12) := box12133_7_gram212_run32Rows.map Grid.ofRows
private theorem box12133_7_gram212_run32_eq : (box12133_7_gram212_run0.bind (run row12133Orientation.signs 25 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba40824032404210)) = box12133_7_gram212_run32 := by decide +kernel

private theorem box12133_7_gram212_run : box12133_7_gram210_right.bind (run row12133Orientation.signs 57 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba408240324042106084b062b2a121306420ba85a28560848671b5808240324050a942a0ba40a940a8406420ba81a041904143104210b19882a59184b08490844081a84187318031) = box12133_7_gram212_run32 :=
  run_from_eq row12133Orientation.signs 32 25 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba408240324042106084b062b2a121306420ba85a28560848671b5808240324050a942a0ba40a940a8406420ba81a041904143104210b19882a59184b08490844081a84187318031 box12133_7_gram212_run0_eq (box12133_7_gram212_run32_eq)

def box12133_7_gram212 : Tree 12 := .close 57 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba40213092b8a28592a4b062b2a1ba408240324042106084b062b2a121306420ba85a28560848671b5808240324050a942a0ba40a940a8406420ba81a041904143104210b19882a59184b08490844081a84187318031
private theorem box12133_7_gram212_checked : box12133_7_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram212_run (by decide +kernel)

def box12133_7_gram210 : Tree 12 := .split 1 0xa041 1 8 (48187109742757) box12133_7_gram211 box12133_7_gram212
private theorem box12133_7_gram210_checked : box12133_7_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram210_run box12133_7_gram210_left_eq box12133_7_gram210_right_eq box12133_7_gram211_checked box12133_7_gram212_checked

private def box12133_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram209_right.bind (run row12133Orientation.signs 6 0xa840b19891a490a4a341a041))).map Grid.toRows)
private def box12133_7_gram213_run0 : Option (Grid 12) := box12133_7_gram213_run0Rows.map Grid.ofRows
private theorem box12133_7_gram213_run0_eq : (box12133_7_gram209_right.bind (run row12133Orientation.signs 6 0xa840b19891a490a4a341a041)) = box12133_7_gram213_run0 := by decide +kernel

private theorem box12133_7_gram213_run : box12133_7_gram209_right.bind (run row12133Orientation.signs 6 0xa840b19891a490a4a341a041) = box12133_7_gram213_run0 :=
  box12133_7_gram213_run0_eq

private def box12133_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram213_run0 0 0 1 8 (48187109742757) false).map Grid.toRows)
private def box12133_7_gram213_left : Option (Grid 12) := box12133_7_gram213_leftRows.map Grid.ofRows
private theorem box12133_7_gram213_left_eq : splitChild? row12133Orientation.signs box12133_7_gram213_run0 0 0 1 8 (48187109742757) false = box12133_7_gram213_left := by decide +kernel

private def box12133_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram213_run0 0 0 1 8 (48187109742757) true).map Grid.toRows)
private def box12133_7_gram213_right : Option (Grid 12) := box12133_7_gram213_rightRows.map Grid.ofRows
private theorem box12133_7_gram213_right_eq : splitChild? row12133Orientation.signs box12133_7_gram213_run0 0 0 1 8 (48187109742757) true = box12133_7_gram213_right := by decide +kernel

private def box12133_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram213_left.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3a081708140818671a841a341904184316480ba40a8404310421096b853a86487b076ba8571b37483b1836183ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_7_gram214_run0 : Option (Grid 12) := box12133_7_gram214_run0Rows.map Grid.ofRows
private theorem box12133_7_gram214_run0_eq : (box12133_7_gram213_left.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3a081708140818671a841a341904184316480ba40a8404310421096b853a86487b076ba8571b37483b1836183ba81b7814381a081708140818671a84180418731)) = box12133_7_gram214_run0 := by decide +kernel

private def box12133_7_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram214_run0.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3))).map Grid.toRows)
private def box12133_7_gram214_run32 : Option (Grid 12) := box12133_7_gram214_run32Rows.map Grid.ofRows
private theorem box12133_7_gram214_run32_eq : (box12133_7_gram214_run0.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3)) = box12133_7_gram214_run32 := by decide +kernel

private def box12133_7_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram214_run32.bind (run row12133Orientation.signs 2 0x42b0b4a0))).map Grid.toRows)
private def box12133_7_gram214_run64 : Option (Grid 12) := box12133_7_gram214_run64Rows.map Grid.ofRows
private theorem box12133_7_gram214_run64_eq : (box12133_7_gram214_run32.bind (run row12133Orientation.signs 2 0x42b0b4a0)) = box12133_7_gram214_run64 := by decide +kernel

private theorem box12133_7_gram214_run : box12133_7_gram213_left.bind (run row12133Orientation.signs 66 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3a081708140818671a841a341904184316480ba40a8404310421096b853a86487b076ba8571b37483b1836183ba81b7814381a081708140818671a84180418731) = box12133_7_gram214_run64 :=
  run_from_eq row12133Orientation.signs 32 34 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3a081708140818671a841a341904184316480ba40a8404310421096b853a86487b076ba8571b37483b1836183ba81b7814381a081708140818671a84180418731 box12133_7_gram214_run0_eq (run_from_eq row12133Orientation.signs 32 2 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3 box12133_7_gram214_run32_eq (box12133_7_gram214_run64_eq))

def box12133_7_gram214 : Tree 12 := .close 66 0x42b0b4a0b2a042a0ba90b490a2909280a2504250a94090ba50a992b690a5a095b043b062b2a19681b4a054a06180ba40a940b4985098b076ba85a285618490846084b5a3a081708140818671a841a341904184316480ba40a8404310421096b853a86487b076ba8571b37483b1836183ba81b7814381a081708140818671a84180418731
private theorem box12133_7_gram214_checked : box12133_7_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram214_run (by decide +kernel)

private def box12133_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram213_right.bind (run row12133Orientation.signs 32 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7a095ba85b5a3a940a84050a953a85098ba8550a461b3b5a3ba81a341a04190415490a940a840431053a8b1985098ba85b0849084438190814081a84187318031))).map Grid.toRows)
private def box12133_7_gram215_run0 : Option (Grid 12) := box12133_7_gram215_run0Rows.map Grid.ofRows
private theorem box12133_7_gram215_run0_eq : (box12133_7_gram213_right.bind (run row12133Orientation.signs 32 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7a095ba85b5a3a940a84050a953a85098ba8550a461b3b5a3ba81a341a04190415490a940a840431053a8b1985098ba85b0849084438190814081a84187318031)) = box12133_7_gram215_run0 := by decide +kernel

private def box12133_7_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram215_run0.bind (run row12133Orientation.signs 24 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7))).map Grid.toRows)
private def box12133_7_gram215_run32 : Option (Grid 12) := box12133_7_gram215_run32Rows.map Grid.ofRows
private theorem box12133_7_gram215_run32_eq : (box12133_7_gram215_run0.bind (run row12133Orientation.signs 24 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7)) = box12133_7_gram215_run32 := by decide +kernel

private theorem box12133_7_gram215_run : box12133_7_gram213_right.bind (run row12133Orientation.signs 56 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7a095ba85b5a3a940a84050a953a85098ba8550a461b3b5a3ba81a341a04190415490a940a840431053a8b1985098ba85b0849084438190814081a84187318031) = box12133_7_gram215_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7a095ba85b5a3a940a84050a953a85098ba8550a461b3b5a3ba81a341a04190415490a940a840431053a8b1985098ba85b0849084438190814081a84187318031 box12133_7_gram215_run0_eq (box12133_7_gram215_run32_eq)

def box12133_7_gram215 : Tree 12 := .close 56 0x831080b990b8b0626052b2a121a0a250ba4060a950a996b890a5a095ba85b184b0528671b4a0b580a94090ba50a9a6b7a095ba85b5a3a940a84050a953a85098ba8550a461b3b5a3ba81a341a04190415490a940a840431053a8b1985098ba85b0849084438190814081a84187318031
private theorem box12133_7_gram215_checked : box12133_7_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram215_run (by decide +kernel)

def box12133_7_gram213 : Tree 12 := .split 6 0xa840b19891a490a4a341a041 1 8 (48187109742757) box12133_7_gram214 box12133_7_gram215
private theorem box12133_7_gram213_checked : box12133_7_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram209_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram213_run box12133_7_gram213_left_eq box12133_7_gram213_right_eq box12133_7_gram214_checked box12133_7_gram215_checked

def box12133_7_gram209 : Tree 12 := .split 7 0xb580b0844310b498a9844081a841 1 10 (137144582048527) box12133_7_gram210 box12133_7_gram213
private theorem box12133_7_gram209_checked : box12133_7_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram208_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram209_run box12133_7_gram209_left_eq box12133_7_gram209_right_eq box12133_7_gram210_checked box12133_7_gram213_checked

private def box12133_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram208_right.bind (run row12133Orientation.signs 31 0xb062b27121b0b280b076b084608472b186718041873170314031b280431064b7b08471b361b374838041b7314031431064b9b498b1989184438170814081))).map Grid.toRows)
private def box12133_7_gram216_run0 : Option (Grid 12) := box12133_7_gram216_run0Rows.map Grid.ofRows
private theorem box12133_7_gram216_run0_eq : (box12133_7_gram208_right.bind (run row12133Orientation.signs 31 0xb062b27121b0b280b076b084608472b186718041873170314031b280431064b7b08471b361b374838041b7314031431064b9b498b1989184438170814081)) = box12133_7_gram216_run0 := by decide +kernel

private theorem box12133_7_gram216_run : box12133_7_gram208_right.bind (run row12133Orientation.signs 31 0xb062b27121b0b280b076b084608472b186718041873170314031b280431064b7b08471b361b374838041b7314031431064b9b498b1989184438170814081) = box12133_7_gram216_run0 :=
  box12133_7_gram216_run0_eq

def box12133_7_gram216 : Tree 12 := .close 31 0xb062b27121b0b280b076b084608472b186718041873170314031b280431064b7b08471b361b374838041b7314031431064b9b498b1989184438170814081
private theorem box12133_7_gram216_checked : box12133_7_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram216_run (by decide +kernel)

def box12133_7_gram208 : Tree 12 := .split 5 0x96b88671618343818731 4 8 (59749611115153) box12133_7_gram209 box12133_7_gram216
private theorem box12133_7_gram208_checked : box12133_7_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram207_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram208_run box12133_7_gram208_left_eq box12133_7_gram208_right_eq box12133_7_gram209_checked box12133_7_gram216_checked

private def box12133_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram207_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_7_gram217_run0 : Option (Grid 12) := box12133_7_gram217_run0Rows.map Grid.ofRows
private theorem box12133_7_gram217_run0_eq : (box12133_7_gram207_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_7_gram217_run0 := by decide +kernel

private theorem box12133_7_gram217_run : box12133_7_gram207_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_7_gram217_run0 :=
  box12133_7_gram217_run0_eq

private def box12133_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram217_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram217_left : Option (Grid 12) := box12133_7_gram217_leftRows.map Grid.ofRows
private theorem box12133_7_gram217_left_eq : splitChild? row12133Orientation.signs box12133_7_gram217_run0 0 0 4 8 (59749611115153) false = box12133_7_gram217_left := by decide +kernel

private def box12133_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram217_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram217_right : Option (Grid 12) := box12133_7_gram217_rightRows.map Grid.ofRows
private theorem box12133_7_gram217_right_eq : splitChild? row12133Orientation.signs box12133_7_gram217_run0 0 0 4 8 (59749611115153) true = box12133_7_gram217_right := by decide +kernel

private def box12133_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram217_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_7_gram218_run0 : Option (Grid 12) := box12133_7_gram218_run0Rows.map Grid.ofRows
private theorem box12133_7_gram218_run0_eq : (box12133_7_gram217_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_7_gram218_run0 := by decide +kernel

private theorem box12133_7_gram218_run : box12133_7_gram217_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_7_gram218_run0 :=
  box12133_7_gram218_run0_eq

private def box12133_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram218_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram218_left : Option (Grid 12) := box12133_7_gram218_leftRows.map Grid.ofRows
private theorem box12133_7_gram218_left_eq : splitChild? row12133Orientation.signs box12133_7_gram218_run0 0 0 1 10 (137144582048527) false = box12133_7_gram218_left := by decide +kernel

private def box12133_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram218_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram218_right : Option (Grid 12) := box12133_7_gram218_rightRows.map Grid.ofRows
private theorem box12133_7_gram218_right_eq : splitChild? row12133Orientation.signs box12133_7_gram218_run0 0 0 1 10 (137144582048527) true = box12133_7_gram218_right := by decide +kernel

private theorem box12133_7_gram219_run : box12133_7_gram218_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram218_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram218_left

private def box12133_7_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram218_left 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram219_left : Option (Grid 12) := box12133_7_gram219_leftRows.map Grid.ofRows
private theorem box12133_7_gram219_left_eq : splitChild? row12133Orientation.signs box12133_7_gram218_left 0 0 1 8 (93488898500248) false = box12133_7_gram219_left := by decide +kernel

private def box12133_7_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram218_left 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram219_right : Option (Grid 12) := box12133_7_gram219_rightRows.map Grid.ofRows
private theorem box12133_7_gram219_right_eq : splitChild? row12133Orientation.signs box12133_7_gram218_left 0 0 1 8 (93488898500248) true = box12133_7_gram219_right := by decide +kernel

private def box12133_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram219_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031))).map Grid.toRows)
private def box12133_7_gram220_run0 : Option (Grid 12) := box12133_7_gram220_run0Rows.map Grid.ofRows
private theorem box12133_7_gram220_run0_eq : (box12133_7_gram219_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031)) = box12133_7_gram220_run0 := by decide +kernel

private theorem box12133_7_gram220_run : box12133_7_gram219_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031) = box12133_7_gram220_run0 :=
  box12133_7_gram220_run0_eq

private def box12133_7_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram220_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram220_left : Option (Grid 12) := box12133_7_gram220_leftRows.map Grid.ofRows
private theorem box12133_7_gram220_left_eq : splitChild? row12133Orientation.signs box12133_7_gram220_run0 0 0 4 8 (40448106293966) false = box12133_7_gram220_left := by decide +kernel

private def box12133_7_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram220_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram220_right : Option (Grid 12) := box12133_7_gram220_rightRows.map Grid.ofRows
private theorem box12133_7_gram220_right_eq : splitChild? row12133Orientation.signs box12133_7_gram220_run0 0 0 4 8 (40448106293966) true = box12133_7_gram220_right := by decide +kernel

private def box12133_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram220_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285b580a840824042a550a954b8b084b580a94050a9b498b098a9849084ba81a841))).map Grid.toRows)
private def box12133_7_gram221_run0 : Option (Grid 12) := box12133_7_gram221_run0Rows.map Grid.ofRows
private theorem box12133_7_gram221_run0_eq : (box12133_7_gram220_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285b580a840824042a550a954b8b084b580a94050a9b498b098a9849084ba81a841)) = box12133_7_gram221_run0 := by decide +kernel

private theorem box12133_7_gram221_run : box12133_7_gram220_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285b580a840824042a550a954b8b084b580a94050a9b498b098a9849084ba81a841) = box12133_7_gram221_run0 :=
  box12133_7_gram221_run0_eq

def box12133_7_gram221 : Tree 12 := .close 22 0xba212130321021baba85a285b580a840824042a550a954b8b084b580a94050a9b498b098a9849084ba81a841
private theorem box12133_7_gram221_checked : box12133_7_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram220_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram221_run (by decide +kernel)

private def box12133_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram220_right.bind (run row12133Orientation.signs 24 0xb2a0a25050a9a095ba85a085b5a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840))).map Grid.toRows)
private def box12133_7_gram222_run0 : Option (Grid 12) := box12133_7_gram222_run0Rows.map Grid.ofRows
private theorem box12133_7_gram222_run0_eq : (box12133_7_gram220_right.bind (run row12133Orientation.signs 24 0xb2a0a25050a9a095ba85a085b5a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840)) = box12133_7_gram222_run0 := by decide +kernel

private theorem box12133_7_gram222_run : box12133_7_gram220_right.bind (run row12133Orientation.signs 24 0xb2a0a25050a9a095ba85a085b5a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840) = box12133_7_gram222_run0 :=
  box12133_7_gram222_run0_eq

def box12133_7_gram222 : Tree 12 := .close 24 0xb2a0a25050a9a095ba85a085b5a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840
private theorem box12133_7_gram222_checked : box12133_7_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram220_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram222_run (by decide +kernel)

def box12133_7_gram220 : Tree 12 := .split 8 0xa041b5804210b198b084908140818031 4 8 (40448106293966) box12133_7_gram221 box12133_7_gram222
private theorem box12133_7_gram220_checked : box12133_7_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram220_run box12133_7_gram220_left_eq box12133_7_gram220_right_eq box12133_7_gram221_checked box12133_7_gram222_checked

private def box12133_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram219_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031))).map Grid.toRows)
private def box12133_7_gram223_run0 : Option (Grid 12) := box12133_7_gram223_run0Rows.map Grid.ofRows
private theorem box12133_7_gram223_run0_eq : (box12133_7_gram219_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031)) = box12133_7_gram223_run0 := by decide +kernel

private theorem box12133_7_gram223_run : box12133_7_gram219_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031) = box12133_7_gram223_run0 :=
  box12133_7_gram223_run0_eq

private def box12133_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram223_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram223_left : Option (Grid 12) := box12133_7_gram223_leftRows.map Grid.ofRows
private theorem box12133_7_gram223_left_eq : splitChild? row12133Orientation.signs box12133_7_gram223_run0 0 0 4 8 (40448106293966) false = box12133_7_gram223_left := by decide +kernel

private def box12133_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram223_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram223_right : Option (Grid 12) := box12133_7_gram223_rightRows.map Grid.ofRows
private theorem box12133_7_gram223_right_eq : splitChild? row12133Orientation.signs box12133_7_gram223_run0 0 0 4 8 (40448106293966) true = box12133_7_gram223_right := by decide +kernel

private def box12133_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram223_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084))).map Grid.toRows)
private def box12133_7_gram224_run0 : Option (Grid 12) := box12133_7_gram224_run0Rows.map Grid.ofRows
private theorem box12133_7_gram224_run0_eq : (box12133_7_gram223_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084)) = box12133_7_gram224_run0 := by decide +kernel

private theorem box12133_7_gram224_run : box12133_7_gram223_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084) = box12133_7_gram224_run0 :=
  box12133_7_gram224_run0_eq

def box12133_7_gram224 : Tree 12 := .close 10 0x108551a454b8b58050a9a941b498b09891849084
private theorem box12133_7_gram224_checked : box12133_7_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram223_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram224_run (by decide +kernel)

private def box12133_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram223_right.bind (run row12133Orientation.signs 25 0xb43242a032a0a250a31050a990a5a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840))).map Grid.toRows)
private def box12133_7_gram225_run0 : Option (Grid 12) := box12133_7_gram225_run0Rows.map Grid.ofRows
private theorem box12133_7_gram225_run0_eq : (box12133_7_gram223_right.bind (run row12133Orientation.signs 25 0xb43242a032a0a250a31050a990a5a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840)) = box12133_7_gram225_run0 := by decide +kernel

private theorem box12133_7_gram225_run : box12133_7_gram223_right.bind (run row12133Orientation.signs 25 0xb43242a032a0a250a31050a990a5a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840) = box12133_7_gram225_run0 :=
  box12133_7_gram225_run0_eq

def box12133_7_gram225 : Tree 12 := .close 25 0xb43242a032a0a250a31050a990a5a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840
private theorem box12133_7_gram225_checked : box12133_7_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram225_run (by decide +kernel)

def box12133_7_gram223 : Tree 12 := .split 8 0xa041b580b198b0989084908140818031 4 8 (40448106293966) box12133_7_gram224 box12133_7_gram225
private theorem box12133_7_gram223_checked : box12133_7_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram219_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram223_run box12133_7_gram223_left_eq box12133_7_gram223_right_eq box12133_7_gram224_checked box12133_7_gram225_checked

def box12133_7_gram219 : Tree 12 := .split 0 0x0 1 8 (93488898500248) box12133_7_gram220 box12133_7_gram223
private theorem box12133_7_gram219_checked : box12133_7_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram218_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram219_run box12133_7_gram219_left_eq box12133_7_gram219_right_eq box12133_7_gram220_checked box12133_7_gram223_checked

private def box12133_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram218_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_7_gram226_run0 : Option (Grid 12) := box12133_7_gram226_run0Rows.map Grid.ofRows
private theorem box12133_7_gram226_run0_eq : (box12133_7_gram218_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_7_gram226_run0 := by decide +kernel

private theorem box12133_7_gram226_run : box12133_7_gram218_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_7_gram226_run0 :=
  box12133_7_gram226_run0_eq

private def box12133_7_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram226_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram226_left : Option (Grid 12) := box12133_7_gram226_leftRows.map Grid.ofRows
private theorem box12133_7_gram226_left_eq : splitChild? row12133Orientation.signs box12133_7_gram226_run0 0 0 1 8 (93488898500248) false = box12133_7_gram226_left := by decide +kernel

private def box12133_7_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram226_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram226_right : Option (Grid 12) := box12133_7_gram226_rightRows.map Grid.ofRows
private theorem box12133_7_gram226_right_eq : splitChild? row12133Orientation.signs box12133_7_gram226_run0 0 0 1 8 (93488898500248) true = box12133_7_gram226_right := by decide +kernel

private def box12133_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram226_left.bind (run row12133Orientation.signs 26 0xb09890a5a0959085b052b58150a951a4b243a0515490324042a551a450a4a0415490421051b8b198509890844381908140818031))).map Grid.toRows)
private def box12133_7_gram227_run0 : Option (Grid 12) := box12133_7_gram227_run0Rows.map Grid.ofRows
private theorem box12133_7_gram227_run0_eq : (box12133_7_gram226_left.bind (run row12133Orientation.signs 26 0xb09890a5a0959085b052b58150a951a4b243a0515490324042a551a450a4a0415490421051b8b198509890844381908140818031)) = box12133_7_gram227_run0 := by decide +kernel

private theorem box12133_7_gram227_run : box12133_7_gram226_left.bind (run row12133Orientation.signs 26 0xb09890a5a0959085b052b58150a951a4b243a0515490324042a551a450a4a0415490421051b8b198509890844381908140818031) = box12133_7_gram227_run0 :=
  box12133_7_gram227_run0_eq

def box12133_7_gram227 : Tree 12 := .close 26 0xb09890a5a0959085b052b58150a951a4b243a0515490324042a551a450a4a0415490421051b8b198509890844381908140818031
private theorem box12133_7_gram227_checked : box12133_7_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram226_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram227_run (by decide +kernel)

private def box12133_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram226_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151a951b8b198ba8551a4a941b5805480b0985098918490849081a8418031))).map Grid.toRows)
private def box12133_7_gram228_run0 : Option (Grid 12) := box12133_7_gram228_run0Rows.map Grid.ofRows
private theorem box12133_7_gram228_run0_eq : (box12133_7_gram226_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151a951b8b198ba8551a4a941b5805480b0985098918490849081a8418031)) = box12133_7_gram228_run0 := by decide +kernel

private theorem box12133_7_gram228_run : box12133_7_gram226_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151a951b8b198ba8551a4a941b5805480b0985098918490849081a8418031) = box12133_7_gram228_run0 :=
  box12133_7_gram228_run0_eq

def box12133_7_gram228 : Tree 12 := .close 21 0xb052b2a1ba81b5815081a25151a951b8b198ba8551a4a941b5805480b0985098918490849081a8418031
private theorem box12133_7_gram228_checked : box12133_7_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram226_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram228_run (by decide +kernel)

def box12133_7_gram226 : Tree 12 := .split 2 0xa94191a4 1 8 (93488898500248) box12133_7_gram227 box12133_7_gram228
private theorem box12133_7_gram226_checked : box12133_7_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram218_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram226_run box12133_7_gram226_left_eq box12133_7_gram226_right_eq box12133_7_gram227_checked box12133_7_gram228_checked

def box12133_7_gram218 : Tree 12 := .split 2 0xb4989184 1 10 (137144582048527) box12133_7_gram219 box12133_7_gram226
private theorem box12133_7_gram218_checked : box12133_7_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram217_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram218_run box12133_7_gram218_left_eq box12133_7_gram218_right_eq box12133_7_gram219_checked box12133_7_gram226_checked

private def box12133_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram217_right.bind (run row12133Orientation.signs 17 0xb1a454b85198ba85b5809580a8405098ba84b0849084a0419041b49891844081a841))).map Grid.toRows)
private def box12133_7_gram229_run0 : Option (Grid 12) := box12133_7_gram229_run0Rows.map Grid.ofRows
private theorem box12133_7_gram229_run0_eq : (box12133_7_gram217_right.bind (run row12133Orientation.signs 17 0xb1a454b85198ba85b5809580a8405098ba84b0849084a0419041b49891844081a841)) = box12133_7_gram229_run0 := by decide +kernel

private theorem box12133_7_gram229_run : box12133_7_gram217_right.bind (run row12133Orientation.signs 17 0xb1a454b85198ba85b5809580a8405098ba84b0849084a0419041b49891844081a841) = box12133_7_gram229_run0 :=
  box12133_7_gram229_run0_eq

private def box12133_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram229_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram229_left : Option (Grid 12) := box12133_7_gram229_leftRows.map Grid.ofRows
private theorem box12133_7_gram229_left_eq : splitChild? row12133Orientation.signs box12133_7_gram229_run0 0 0 1 10 (137144582048527) false = box12133_7_gram229_left := by decide +kernel

private def box12133_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram229_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram229_right : Option (Grid 12) := box12133_7_gram229_rightRows.map Grid.ofRows
private theorem box12133_7_gram229_right_eq : splitChild? row12133Orientation.signs box12133_7_gram229_run0 0 0 1 10 (137144582048527) true = box12133_7_gram229_right := by decide +kernel

private def box12133_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram229_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85a941a841))).map Grid.toRows)
private def box12133_7_gram230_run0 : Option (Grid 12) := box12133_7_gram230_run0Rows.map Grid.ofRows
private theorem box12133_7_gram230_run0_eq : (box12133_7_gram229_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85a941a841)) = box12133_7_gram230_run0 := by decide +kernel

private theorem box12133_7_gram230_run : box12133_7_gram229_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85a941a841) = box12133_7_gram230_run0 :=
  box12133_7_gram230_run0_eq

private def box12133_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram230_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram230_left : Option (Grid 12) := box12133_7_gram230_leftRows.map Grid.ofRows
private theorem box12133_7_gram230_left_eq : splitChild? row12133Orientation.signs box12133_7_gram230_run0 0 0 1 8 (93488898500248) false = box12133_7_gram230_left := by decide +kernel

private def box12133_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram230_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram230_right : Option (Grid 12) := box12133_7_gram230_rightRows.map Grid.ofRows
private theorem box12133_7_gram230_right_eq : splitChild? row12133Orientation.signs box12133_7_gram230_run0 0 0 1 8 (93488898500248) true = box12133_7_gram230_right := by decide +kernel

private def box12133_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram230_left.bind (run row12133Orientation.signs 22 0xa95454a09580a95054b8b5985098a0b4905454a0b5809580a9405098ba85a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_7_gram231_run0 : Option (Grid 12) := box12133_7_gram231_run0Rows.map Grid.ofRows
private theorem box12133_7_gram231_run0_eq : (box12133_7_gram230_left.bind (run row12133Orientation.signs 22 0xa95454a09580a95054b8b5985098a0b4905454a0b5809580a9405098ba85a0b4b0849084a0814081a8418031)) = box12133_7_gram231_run0 := by decide +kernel

private theorem box12133_7_gram231_run : box12133_7_gram230_left.bind (run row12133Orientation.signs 22 0xa95454a09580a95054b8b5985098a0b4905454a0b5809580a9405098ba85a0b4b0849084a0814081a8418031) = box12133_7_gram231_run0 :=
  box12133_7_gram231_run0_eq

def box12133_7_gram231 : Tree 12 := .close 22 0xa95454a09580a95054b8b5985098a0b4905454a0b5809580a9405098ba85a0b4b0849084a0814081a8418031
private theorem box12133_7_gram231_checked : box12133_7_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram231_run (by decide +kernel)

private def box12133_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram230_right.bind (run row12133Orientation.signs 11 0x918551a454b8b5985198b5809580b084908440818031))).map Grid.toRows)
private def box12133_7_gram232_run0 : Option (Grid 12) := box12133_7_gram232_run0Rows.map Grid.ofRows
private theorem box12133_7_gram232_run0_eq : (box12133_7_gram230_right.bind (run row12133Orientation.signs 11 0x918551a454b8b5985198b5809580b084908440818031)) = box12133_7_gram232_run0 := by decide +kernel

private theorem box12133_7_gram232_run : box12133_7_gram230_right.bind (run row12133Orientation.signs 11 0x918551a454b8b5985198b5809580b084908440818031) = box12133_7_gram232_run0 :=
  box12133_7_gram232_run0_eq

def box12133_7_gram232 : Tree 12 := .close 11 0x918551a454b8b5985198b5809580b084908440818031
private theorem box12133_7_gram232_checked : box12133_7_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram232_run (by decide +kernel)

def box12133_7_gram230 : Tree 12 := .split 6 0xba41ba81b1a4ba85a941a841 1 8 (93488898500248) box12133_7_gram231 box12133_7_gram232
private theorem box12133_7_gram230_checked : box12133_7_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram229_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram230_run box12133_7_gram230_left_eq box12133_7_gram230_right_eq box12133_7_gram231_checked box12133_7_gram232_checked

private def box12133_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram229_right.bind (run row12133Orientation.signs 20 0xb052b2a1b0a150a1b581a25151b8b1a451a454b8ba85b5a1ba41a840ba85b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_7_gram233_run0 : Option (Grid 12) := box12133_7_gram233_run0Rows.map Grid.ofRows
private theorem box12133_7_gram233_run0_eq : (box12133_7_gram229_right.bind (run row12133Orientation.signs 20 0xb052b2a1b0a150a1b581a25151b8b1a451a454b8ba85b5a1ba41a840ba85b1a451a4ba81a841a041)) = box12133_7_gram233_run0 := by decide +kernel

private theorem box12133_7_gram233_run : box12133_7_gram229_right.bind (run row12133Orientation.signs 20 0xb052b2a1b0a150a1b581a25151b8b1a451a454b8ba85b5a1ba41a840ba85b1a451a4ba81a841a041) = box12133_7_gram233_run0 :=
  box12133_7_gram233_run0_eq

def box12133_7_gram233 : Tree 12 := .close 20 0xb052b2a1b0a150a1b581a25151b8b1a451a454b8ba85b5a1ba41a840ba85b1a451a4ba81a841a041
private theorem box12133_7_gram233_checked : box12133_7_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram229_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram233_run (by decide +kernel)

def box12133_7_gram229 : Tree 12 := .split 17 0xb1a454b85198ba85b5809580a8405098ba84b0849084a0419041b49891844081a841 1 10 (137144582048527) box12133_7_gram230 box12133_7_gram233
private theorem box12133_7_gram229_checked : box12133_7_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram217_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram229_run box12133_7_gram229_left_eq box12133_7_gram229_right_eq box12133_7_gram230_checked box12133_7_gram233_checked

def box12133_7_gram217 : Tree 12 := .split 3 0x904140818031 4 8 (59749611115153) box12133_7_gram218 box12133_7_gram229
private theorem box12133_7_gram217_checked : box12133_7_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram207_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram217_run box12133_7_gram217_left_eq box12133_7_gram217_right_eq box12133_7_gram218_checked box12133_7_gram229_checked

def box12133_7_gram207 : Tree 12 := .split 0 0x0 1 8 (70838004121503) box12133_7_gram208 box12133_7_gram217
private theorem box12133_7_gram207_checked : box12133_7_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram207_run box12133_7_gram207_left_eq box12133_7_gram207_right_eq box12133_7_gram208_checked box12133_7_gram217_checked

private def box12133_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram206_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_7_gram234_run0 : Option (Grid 12) := box12133_7_gram234_run0Rows.map Grid.ofRows
private theorem box12133_7_gram234_run0_eq : (box12133_7_gram206_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_7_gram234_run0 := by decide +kernel

private theorem box12133_7_gram234_run : box12133_7_gram206_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_7_gram234_run0 :=
  box12133_7_gram234_run0_eq

private def box12133_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram234_run0 0 0 1 8 (70838004121503) false).map Grid.toRows)
private def box12133_7_gram234_left : Option (Grid 12) := box12133_7_gram234_leftRows.map Grid.ofRows
private theorem box12133_7_gram234_left_eq : splitChild? row12133Orientation.signs box12133_7_gram234_run0 0 0 1 8 (70838004121503) false = box12133_7_gram234_left := by decide +kernel

private def box12133_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram234_run0 0 0 1 8 (70838004121503) true).map Grid.toRows)
private def box12133_7_gram234_right : Option (Grid 12) := box12133_7_gram234_rightRows.map Grid.ofRows
private theorem box12133_7_gram234_right_eq : splitChild? row12133Orientation.signs box12133_7_gram234_run0 0 0 1 8 (70838004121503) true = box12133_7_gram234_right := by decide +kernel

private def box12133_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram234_left.bind (run row12133Orientation.signs 7 0xb781904191a44310438140818731))).map Grid.toRows)
private def box12133_7_gram235_run0 : Option (Grid 12) := box12133_7_gram235_run0Rows.map Grid.ofRows
private theorem box12133_7_gram235_run0_eq : (box12133_7_gram234_left.bind (run row12133Orientation.signs 7 0xb781904191a44310438140818731)) = box12133_7_gram235_run0 := by decide +kernel

private theorem box12133_7_gram235_run : box12133_7_gram234_left.bind (run row12133Orientation.signs 7 0xb781904191a44310438140818731) = box12133_7_gram235_run0 :=
  box12133_7_gram235_run0_eq

private def box12133_7_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram235_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram235_left : Option (Grid 12) := box12133_7_gram235_leftRows.map Grid.ofRows
private theorem box12133_7_gram235_left_eq : splitChild? row12133Orientation.signs box12133_7_gram235_run0 0 0 4 8 (59749611115153) false = box12133_7_gram235_left := by decide +kernel

private def box12133_7_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram235_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram235_right : Option (Grid 12) := box12133_7_gram235_rightRows.map Grid.ofRows
private theorem box12133_7_gram235_right_eq : splitChild? row12133Orientation.signs box12133_7_gram235_run0 0 0 4 8 (59749611115153) true = box12133_7_gram235_right := by decide +kernel

private def box12133_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram235_left.bind (run row12133Orientation.signs 32 0x908590a450a440815490a9505098908550a480737081904154905098908591a470a450a4a043a34190415490a9404310509891a490a4a9849084a0434081a841))).map Grid.toRows)
private def box12133_7_gram236_run0 : Option (Grid 12) := box12133_7_gram236_run0Rows.map Grid.ofRows
private theorem box12133_7_gram236_run0_eq : (box12133_7_gram235_left.bind (run row12133Orientation.signs 32 0x908590a450a440815490a9505098908550a480737081904154905098908591a470a450a4a043a34190415490a9404310509891a490a4a9849084a0434081a841)) = box12133_7_gram236_run0 := by decide +kernel

private theorem box12133_7_gram236_run : box12133_7_gram235_left.bind (run row12133Orientation.signs 32 0x908590a450a440815490a9505098908550a480737081904154905098908591a470a450a4a043a34190415490a9404310509891a490a4a9849084a0434081a841) = box12133_7_gram236_run0 :=
  box12133_7_gram236_run0_eq

def box12133_7_gram236 : Tree 12 := .close 32 0x908590a450a440815490a9505098908550a480737081904154905098908591a470a450a4a043a34190415490a9404310509891a490a4a9849084a0434081a841
private theorem box12133_7_gram236_checked : box12133_7_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram235_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram236_run (by decide +kernel)

private def box12133_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram235_right.bind (run row12133Orientation.signs 28 0x431040baba85a0b4b0a4b5a3ba73ba43a043a341ba314031a840b5405340431054b8b498b1985098b07691849084a0434381708140818041))).map Grid.toRows)
private def box12133_7_gram237_run0 : Option (Grid 12) := box12133_7_gram237_run0Rows.map Grid.ofRows
private theorem box12133_7_gram237_run0_eq : (box12133_7_gram235_right.bind (run row12133Orientation.signs 28 0x431040baba85a0b4b0a4b5a3ba73ba43a043a341ba314031a840b5405340431054b8b498b1985098b07691849084a0434381708140818041)) = box12133_7_gram237_run0 := by decide +kernel

private theorem box12133_7_gram237_run : box12133_7_gram235_right.bind (run row12133Orientation.signs 28 0x431040baba85a0b4b0a4b5a3ba73ba43a043a341ba314031a840b5405340431054b8b498b1985098b07691849084a0434381708140818041) = box12133_7_gram237_run0 :=
  box12133_7_gram237_run0_eq

def box12133_7_gram237 : Tree 12 := .close 28 0x431040baba85a0b4b0a4b5a3ba73ba43a043a341ba314031a840b5405340431054b8b498b1985098b07691849084a0434381708140818041
private theorem box12133_7_gram237_checked : box12133_7_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram235_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram237_run (by decide +kernel)

def box12133_7_gram235 : Tree 12 := .split 7 0xb781904191a44310438140818731 4 8 (59749611115153) box12133_7_gram236 box12133_7_gram237
private theorem box12133_7_gram235_checked : box12133_7_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram235_run box12133_7_gram235_left_eq box12133_7_gram235_right_eq box12133_7_gram236_checked box12133_7_gram237_checked

private def box12133_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram234_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_7_gram238_run0 : Option (Grid 12) := box12133_7_gram238_run0Rows.map Grid.ofRows
private theorem box12133_7_gram238_run0_eq : (box12133_7_gram234_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_7_gram238_run0 := by decide +kernel

private theorem box12133_7_gram238_run : box12133_7_gram234_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_7_gram238_run0 :=
  box12133_7_gram238_run0_eq

private def box12133_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram238_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram238_left : Option (Grid 12) := box12133_7_gram238_leftRows.map Grid.ofRows
private theorem box12133_7_gram238_left_eq : splitChild? row12133Orientation.signs box12133_7_gram238_run0 0 0 4 8 (59749611115153) false = box12133_7_gram238_left := by decide +kernel

private def box12133_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram238_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram238_right : Option (Grid 12) := box12133_7_gram238_rightRows.map Grid.ofRows
private theorem box12133_7_gram238_right_eq : splitChild? row12133Orientation.signs box12133_7_gram238_run0 0 0 4 8 (59749611115153) true = box12133_7_gram238_right := by decide +kernel

private def box12133_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram238_left.bind (run row12133Orientation.signs 29 0x95b8519851a450a454a1b581a05154b891a451a4b581a94154b851a454a1b58151a45490b19851985098908191a4a94191a4a941b49891849084))).map Grid.toRows)
private def box12133_7_gram239_run0 : Option (Grid 12) := box12133_7_gram239_run0Rows.map Grid.ofRows
private theorem box12133_7_gram239_run0_eq : (box12133_7_gram238_left.bind (run row12133Orientation.signs 29 0x95b8519851a450a454a1b581a05154b891a451a4b581a94154b851a454a1b58151a45490b19851985098908191a4a94191a4a941b49891849084)) = box12133_7_gram239_run0 := by decide +kernel

private theorem box12133_7_gram239_run : box12133_7_gram238_left.bind (run row12133Orientation.signs 29 0x95b8519851a450a454a1b581a05154b891a451a4b581a94154b851a454a1b58151a45490b19851985098908191a4a94191a4a941b49891849084) = box12133_7_gram239_run0 :=
  box12133_7_gram239_run0_eq

private def box12133_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram239_run0 0 0 1 10 (183543774278826) false).map Grid.toRows)
private def box12133_7_gram239_left : Option (Grid 12) := box12133_7_gram239_leftRows.map Grid.ofRows
private theorem box12133_7_gram239_left_eq : splitChild? row12133Orientation.signs box12133_7_gram239_run0 0 0 1 10 (183543774278826) false = box12133_7_gram239_left := by decide +kernel

private def box12133_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram239_run0 0 0 1 10 (183543774278826) true).map Grid.toRows)
private def box12133_7_gram239_right : Option (Grid 12) := box12133_7_gram239_rightRows.map Grid.ofRows
private theorem box12133_7_gram239_right_eq : splitChild? row12133Orientation.signs box12133_7_gram239_run0 0 0 1 10 (183543774278826) true = box12133_7_gram239_right := by decide +kernel

private def box12133_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram239_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941))).map Grid.toRows)
private def box12133_7_gram240_run0 : Option (Grid 12) := box12133_7_gram240_run0Rows.map Grid.ofRows
private theorem box12133_7_gram240_run0_eq : (box12133_7_gram239_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941)) = box12133_7_gram240_run0 := by decide +kernel

private theorem box12133_7_gram240_run : box12133_7_gram239_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941) = box12133_7_gram240_run0 :=
  box12133_7_gram240_run0_eq

def box12133_7_gram240 : Tree 12 := .close 5 0xa095908550a4a051a941
private theorem box12133_7_gram240_checked : box12133_7_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram239_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram240_run (by decide +kernel)

private def box12133_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram239_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_7_gram241_run0 : Option (Grid 12) := box12133_7_gram241_run0Rows.map Grid.ofRows
private theorem box12133_7_gram241_run0_eq : (box12133_7_gram239_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_7_gram241_run0 := by decide +kernel

private theorem box12133_7_gram241_run : box12133_7_gram239_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_7_gram241_run0 :=
  box12133_7_gram241_run0_eq

def box12133_7_gram241 : Tree 12 := .close 1 0xa031
private theorem box12133_7_gram241_checked : box12133_7_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram239_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram241_run (by decide +kernel)

def box12133_7_gram239 : Tree 12 := .split 29 0x95b8519851a450a454a1b581a05154b891a451a4b581a94154b851a454a1b58151a45490b19851985098908191a4a94191a4a941b49891849084 1 10 (183543774278826) box12133_7_gram240 box12133_7_gram241
private theorem box12133_7_gram239_checked : box12133_7_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram238_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram239_run box12133_7_gram239_left_eq box12133_7_gram239_right_eq box12133_7_gram240_checked box12133_7_gram241_checked

private def box12133_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram238_right.bind (run row12133Orientation.signs 15 0x108551a454b8b58151a454b8b58151a454b8b580b184b084b498b1984081))).map Grid.toRows)
private def box12133_7_gram242_run0 : Option (Grid 12) := box12133_7_gram242_run0Rows.map Grid.ofRows
private theorem box12133_7_gram242_run0_eq : (box12133_7_gram238_right.bind (run row12133Orientation.signs 15 0x108551a454b8b58151a454b8b58151a454b8b580b184b084b498b1984081)) = box12133_7_gram242_run0 := by decide +kernel

private theorem box12133_7_gram242_run : box12133_7_gram238_right.bind (run row12133Orientation.signs 15 0x108551a454b8b58151a454b8b58151a454b8b580b184b084b498b1984081) = box12133_7_gram242_run0 :=
  box12133_7_gram242_run0_eq

def box12133_7_gram242 : Tree 12 := .close 15 0x108551a454b8b58151a454b8b58151a454b8b580b184b084b498b1984081
private theorem box12133_7_gram242_checked : box12133_7_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram238_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram242_run (by decide +kernel)

def box12133_7_gram238 : Tree 12 := .split 3 0x904140818031 4 8 (59749611115153) box12133_7_gram239 box12133_7_gram242
private theorem box12133_7_gram238_checked : box12133_7_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram234_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram238_run box12133_7_gram238_left_eq box12133_7_gram238_right_eq box12133_7_gram239_checked box12133_7_gram242_checked

def box12133_7_gram234 : Tree 12 := .split 1 0xa041 1 8 (70838004121503) box12133_7_gram235 box12133_7_gram238
private theorem box12133_7_gram234_checked : box12133_7_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram206_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram234_run box12133_7_gram234_left_eq box12133_7_gram234_right_eq box12133_7_gram235_checked box12133_7_gram238_checked

def box12133_7_gram206 : Tree 12 := .split 0 0x0 1 10 (160344178163677) box12133_7_gram207 box12133_7_gram234
private theorem box12133_7_gram206_checked : box12133_7_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram205_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram206_run box12133_7_gram206_left_eq box12133_7_gram206_right_eq box12133_7_gram207_checked box12133_7_gram234_checked

private def box12133_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram205_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_7_gram243_run0 : Option (Grid 12) := box12133_7_gram243_run0Rows.map Grid.ofRows
private theorem box12133_7_gram243_run0_eq : (box12133_7_gram205_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381)) = box12133_7_gram243_run0 := by decide +kernel

private def box12133_7_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram243_run0.bind (run row12133Orientation.signs 1 0xa195))).map Grid.toRows)
private def box12133_7_gram243_run32 : Option (Grid 12) := box12133_7_gram243_run32Rows.map Grid.ofRows
private theorem box12133_7_gram243_run32_eq : (box12133_7_gram243_run0.bind (run row12133Orientation.signs 1 0xa195)) = box12133_7_gram243_run32 := by decide +kernel

private theorem box12133_7_gram243_run : box12133_7_gram205_right.bind (run row12133Orientation.signs 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381) = box12133_7_gram243_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381 box12133_7_gram243_run0_eq (box12133_7_gram243_run32_eq)

def box12133_7_gram243 : Tree 12 := .close 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381
private theorem box12133_7_gram243_checked : box12133_7_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram243_run (by decide +kernel)

def box12133_7_gram205 : Tree 12 := .split 0 0x0 4 8 (98352620757526) box12133_7_gram206 box12133_7_gram243
theorem box12133_7_gram205_checked : box12133_7_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram204_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram205_run box12133_7_gram205_left_eq box12133_7_gram205_right_eq box12133_7_gram206_checked box12133_7_gram243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
