module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_8_gram215_run : box12133_8_gram214_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram214_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram214_left

private def box12133_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_left 0 0 4 8 (99142224510928) false).map Grid.toRows)
private def box12133_8_gram215_left : Option (Grid 12) := box12133_8_gram215_leftRows.map Grid.ofRows
private theorem box12133_8_gram215_left_eq : splitChild? row12133Orientation.signs box12133_8_gram214_left 0 0 4 8 (99142224510928) false = box12133_8_gram215_left := by decide +kernel

private def box12133_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_left 0 0 4 8 (99142224510928) true).map Grid.toRows)
private def box12133_8_gram215_right : Option (Grid 12) := box12133_8_gram215_rightRows.map Grid.ofRows
private theorem box12133_8_gram215_right_eq : splitChild? row12133Orientation.signs box12133_8_gram214_left 0 0 4 8 (99142224510928) true = box12133_8_gram215_right := by decide +kernel

private theorem box12133_8_gram216_run : box12133_8_gram215_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram215_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram215_left

private def box12133_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram215_left 0 0 1 10 (160892363325204) false).map Grid.toRows)
private def box12133_8_gram216_left : Option (Grid 12) := box12133_8_gram216_leftRows.map Grid.ofRows
private theorem box12133_8_gram216_left_eq : splitChild? row12133Orientation.signs box12133_8_gram215_left 0 0 1 10 (160892363325204) false = box12133_8_gram216_left := by decide +kernel

private def box12133_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram215_left 0 0 1 10 (160892363325204) true).map Grid.toRows)
private def box12133_8_gram216_right : Option (Grid 12) := box12133_8_gram216_rightRows.map Grid.ofRows
private theorem box12133_8_gram216_right_eq : splitChild? row12133Orientation.signs box12133_8_gram215_left 0 0 1 10 (160892363325204) true = box12133_8_gram216_right := by decide +kernel

private theorem box12133_8_gram217_run : box12133_8_gram216_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram216_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram216_left

private def box12133_8_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram216_left 0 0 1 8 (71693881273668) false).map Grid.toRows)
private def box12133_8_gram217_left : Option (Grid 12) := box12133_8_gram217_leftRows.map Grid.ofRows
private theorem box12133_8_gram217_left_eq : splitChild? row12133Orientation.signs box12133_8_gram216_left 0 0 1 8 (71693881273668) false = box12133_8_gram217_left := by decide +kernel

private def box12133_8_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram216_left 0 0 1 8 (71693881273668) true).map Grid.toRows)
private def box12133_8_gram217_right : Option (Grid 12) := box12133_8_gram217_rightRows.map Grid.ofRows
private theorem box12133_8_gram217_right_eq : splitChild? row12133Orientation.signs box12133_8_gram216_left 0 0 1 8 (71693881273668) true = box12133_8_gram217_right := by decide +kernel

private def box12133_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram217_left.bind (run row12133Orientation.signs 8 0x96b88671a04143106183438140818731))).map Grid.toRows)
private def box12133_8_gram218_run0 : Option (Grid 12) := box12133_8_gram218_run0Rows.map Grid.ofRows
private theorem box12133_8_gram218_run0_eq : (box12133_8_gram217_left.bind (run row12133Orientation.signs 8 0x96b88671a04143106183438140818731)) = box12133_8_gram218_run0 := by decide +kernel

private theorem box12133_8_gram218_run : box12133_8_gram217_left.bind (run row12133Orientation.signs 8 0x96b88671a04143106183438140818731) = box12133_8_gram218_run0 :=
  box12133_8_gram218_run0_eq

private def box12133_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram218_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram218_left : Option (Grid 12) := box12133_8_gram218_leftRows.map Grid.ofRows
private theorem box12133_8_gram218_left_eq : splitChild? row12133Orientation.signs box12133_8_gram218_run0 0 0 4 8 (60686629454510) false = box12133_8_gram218_left := by decide +kernel

private def box12133_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram218_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram218_right : Option (Grid 12) := box12133_8_gram218_rightRows.map Grid.ofRows
private theorem box12133_8_gram218_right_eq : splitChild? row12133Orientation.signs box12133_8_gram218_run0 0 0 4 8 (60686629454510) true = box12133_8_gram218_right := by decide +kernel

private def box12133_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram218_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081))).map Grid.toRows)
private def box12133_8_gram219_run0 : Option (Grid 12) := box12133_8_gram219_run0Rows.map Grid.ofRows
private theorem box12133_8_gram219_run0_eq : (box12133_8_gram218_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081)) = box12133_8_gram219_run0 := by decide +kernel

private theorem box12133_8_gram219_run : box12133_8_gram218_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081) = box12133_8_gram219_run0 :=
  box12133_8_gram219_run0_eq

private def box12133_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram219_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram219_left : Option (Grid 12) := box12133_8_gram219_leftRows.map Grid.ofRows
private theorem box12133_8_gram219_left_eq : splitChild? row12133Orientation.signs box12133_8_gram219_run0 0 0 1 10 (137782141837352) false = box12133_8_gram219_left := by decide +kernel

private def box12133_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram219_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram219_right : Option (Grid 12) := box12133_8_gram219_rightRows.map Grid.ofRows
private theorem box12133_8_gram219_right_eq : splitChild? row12133Orientation.signs box12133_8_gram219_run0 0 0 1 10 (137782141837352) true = box12133_8_gram219_right := by decide +kernel

private def box12133_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram219_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_8_gram220_run0 : Option (Grid 12) := box12133_8_gram220_run0Rows.map Grid.ofRows
private theorem box12133_8_gram220_run0_eq : (box12133_8_gram219_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_8_gram220_run0 := by decide +kernel

private theorem box12133_8_gram220_run : box12133_8_gram219_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_8_gram220_run0 :=
  box12133_8_gram220_run0_eq

private def box12133_8_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram220_run0 0 0 1 8 (49124060435795) false).map Grid.toRows)
private def box12133_8_gram220_left : Option (Grid 12) := box12133_8_gram220_leftRows.map Grid.ofRows
private theorem box12133_8_gram220_left_eq : splitChild? row12133Orientation.signs box12133_8_gram220_run0 0 0 1 8 (49124060435795) false = box12133_8_gram220_left := by decide +kernel

private def box12133_8_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram220_run0 0 0 1 8 (49124060435795) true).map Grid.toRows)
private def box12133_8_gram220_right : Option (Grid 12) := box12133_8_gram220_rightRows.map Grid.ofRows
private theorem box12133_8_gram220_right_eq : splitChild? row12133Orientation.signs box12133_8_gram220_run0 0 0 1 8 (49124060435795) true = box12133_8_gram220_right := by decide +kernel

private def box12133_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram220_left.bind (run row12133Orientation.signs 15 0x40b3b062b2712130321021a06084b783b183a08140818671a84180418731))).map Grid.toRows)
private def box12133_8_gram221_run0 : Option (Grid 12) := box12133_8_gram221_run0Rows.map Grid.ofRows
private theorem box12133_8_gram221_run0_eq : (box12133_8_gram220_left.bind (run row12133Orientation.signs 15 0x40b3b062b2712130321021a06084b783b183a08140818671a84180418731)) = box12133_8_gram221_run0 := by decide +kernel

private theorem box12133_8_gram221_run : box12133_8_gram220_left.bind (run row12133Orientation.signs 15 0x40b3b062b2712130321021a06084b783b183a08140818671a84180418731) = box12133_8_gram221_run0 :=
  box12133_8_gram221_run0_eq

def box12133_8_gram221 : Tree 12 := .close 15 0x40b3b062b2712130321021a06084b783b183a08140818671a84180418731
private theorem box12133_8_gram221_checked : box12133_8_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram220_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram221_run (by decide +kernel)

private def box12133_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram220_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084b062b2a121306420ba85a28560848671b580824032406420612050a942a0ba40a940a840ba81a041904143104210b19882a59184b08490844081a84187318031))).map Grid.toRows)
private def box12133_8_gram222_run0 : Option (Grid 12) := box12133_8_gram222_run0Rows.map Grid.ofRows
private theorem box12133_8_gram222_run0_eq : (box12133_8_gram220_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084b062b2a121306420ba85a28560848671b580824032406420612050a942a0ba40a940a840ba81a041904143104210b19882a59184b08490844081a84187318031)) = box12133_8_gram222_run0 := by decide +kernel

private def box12133_8_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram222_run0.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084))).map Grid.toRows)
private def box12133_8_gram222_run32 : Option (Grid 12) := box12133_8_gram222_run32Rows.map Grid.ofRows
private theorem box12133_8_gram222_run32_eq : (box12133_8_gram222_run0.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084)) = box12133_8_gram222_run32 := by decide +kernel

private def box12133_8_gram222_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram222_run32.bind (run row12133Orientation.signs 6 0x31b0b180b340b140b430b0a2))).map Grid.toRows)
private def box12133_8_gram222_run64 : Option (Grid 12) := box12133_8_gram222_run64Rows.map Grid.ofRows
private theorem box12133_8_gram222_run64_eq : (box12133_8_gram222_run32.bind (run row12133Orientation.signs 6 0x31b0b180b340b140b430b0a2)) = box12133_8_gram222_run64 := by decide +kernel

private theorem box12133_8_gram222_run : box12133_8_gram220_right.bind (run row12133Orientation.signs 70 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084b062b2a121306420ba85a28560848671b580824032406420612050a942a0ba40a940a840ba81a041904143104210b19882a59184b08490844081a84187318031) = box12133_8_gram222_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084b062b2a121306420ba85a28560848671b580824032406420612050a942a0ba40a940a840ba81a041904143104210b19882a59184b08490844081a84187318031 box12133_8_gram222_run0_eq (run_from_eq row12133Orientation.signs 32 6 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084 box12133_8_gram222_run32_eq (box12133_8_gram222_run64_eq))

def box12133_8_gram222 : Tree 12 := .close 70 0x31b0b180b340b140b430b0a2b062b2a0ba40a295a0b2b06292a1b2a0ba4092b8a2856084b0628671b2a0ba408295b062b2a192a1ba4021306420a28592a46084824032406420612042106084b062b2a121306420ba85a28560848671b580824032406420612050a942a0ba40a940a840ba81a041904143104210b19882a59184b08490844081a84187318031
private theorem box12133_8_gram222_checked : box12133_8_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram220_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram222_run (by decide +kernel)

def box12133_8_gram220 : Tree 12 := .split 1 0xa041 1 8 (49124060435795) box12133_8_gram221 box12133_8_gram222
private theorem box12133_8_gram220_checked : box12133_8_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram220_run box12133_8_gram220_left_eq box12133_8_gram220_right_eq box12133_8_gram221_checked box12133_8_gram222_checked

private def box12133_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram219_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041))).map Grid.toRows)
private def box12133_8_gram223_run0 : Option (Grid 12) := box12133_8_gram223_run0Rows.map Grid.ofRows
private theorem box12133_8_gram223_run0_eq : (box12133_8_gram219_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041)) = box12133_8_gram223_run0 := by decide +kernel

private theorem box12133_8_gram223_run : box12133_8_gram219_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041) = box12133_8_gram223_run0 :=
  box12133_8_gram223_run0_eq

private def box12133_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram223_run0 0 0 1 8 (49124060435795) false).map Grid.toRows)
private def box12133_8_gram223_left : Option (Grid 12) := box12133_8_gram223_leftRows.map Grid.ofRows
private theorem box12133_8_gram223_left_eq : splitChild? row12133Orientation.signs box12133_8_gram223_run0 0 0 1 8 (49124060435795) false = box12133_8_gram223_left := by decide +kernel

private def box12133_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram223_run0 0 0 1 8 (49124060435795) true).map Grid.toRows)
private def box12133_8_gram223_right : Option (Grid 12) := box12133_8_gram223_rightRows.map Grid.ofRows
private theorem box12133_8_gram223_right_eq : splitChild? row12133Orientation.signs box12133_8_gram223_run0 0 0 1 8 (49124060435795) true = box12133_8_gram223_right := by decide +kernel

private def box12133_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram223_left.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a081708140818671a841a3419041873184316480ba40a840642061204310421053a8b076ba85608471b342a3b1836183ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_8_gram224_run0 : Option (Grid 12) := box12133_8_gram224_run0Rows.map Grid.ofRows
private theorem box12133_8_gram224_run0_eq : (box12133_8_gram223_left.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a081708140818671a841a3419041873184316480ba40a840642061204310421053a8b076ba85608471b342a3b1836183ba81b7814381a081708140818671a84180418731)) = box12133_8_gram224_run0 := by decide +kernel

private def box12133_8_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram224_run0.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a0817081))).map Grid.toRows)
private def box12133_8_gram224_run32 : Option (Grid 12) := box12133_8_gram224_run32Rows.map Grid.ofRows
private theorem box12133_8_gram224_run32_eq : (box12133_8_gram224_run0.bind (run row12133Orientation.signs 32 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a0817081)) = box12133_8_gram224_run32 := by decide +kernel

private def box12133_8_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram224_run32.bind (run row12133Orientation.signs 19 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584))).map Grid.toRows)
private def box12133_8_gram224_run64 : Option (Grid 12) := box12133_8_gram224_run64Rows.map Grid.ofRows
private theorem box12133_8_gram224_run64_eq : (box12133_8_gram224_run32.bind (run row12133Orientation.signs 19 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584)) = box12133_8_gram224_run64 := by decide +kernel

private theorem box12133_8_gram224_run : box12133_8_gram223_left.bind (run row12133Orientation.signs 83 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a081708140818671a841a3419041873184316480ba40a840642061204310421053a8b076ba85608471b342a3b1836183ba81b7814381a081708140818671a84180418731) = box12133_8_gram224_run64 :=
  run_from_eq row12133Orientation.signs 32 51 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a081708140818671a841a3419041873184316480ba40a840642061204310421053a8b076ba85608471b342a3b1836183ba81b7814381a081708140818671a84180418731 box12133_8_gram224_run0_eq (run_from_eq row12133Orientation.signs 32 19 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a0817081 box12133_8_gram224_run32_eq (box12133_8_gram224_run64_eq))

def box12133_8_gram224 : Tree 12 := .close 83 0x42b0b4a0b2a042a0a290a2504250ba40a94090ba50a9b498509892b690a5a095ba8592a4b584b084b5a354a3b062b2a1968140818671a34190418431b4a054a06180ba40a940a840431096b854b853a8b4985098b076ba85a285618490846084b5a3a081708140818671a841a3419041873184316480ba40a840642061204310421053a8b076ba85608471b342a3b1836183ba81b7814381a081708140818671a84180418731
private theorem box12133_8_gram224_checked : box12133_8_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram223_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram224_run (by decide +kernel)

private def box12133_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram223_right.bind (run row12133Orientation.signs 30 0x80b990b8b052b2a121a0b580a250ba4050a9b09890a5a095ba85b5a3a940a095ba85908550a9a940a84053a85098ba81a041904190844081a8418031))).map Grid.toRows)
private def box12133_8_gram225_run0 : Option (Grid 12) := box12133_8_gram225_run0Rows.map Grid.ofRows
private theorem box12133_8_gram225_run0_eq : (box12133_8_gram223_right.bind (run row12133Orientation.signs 30 0x80b990b8b052b2a121a0b580a250ba4050a9b09890a5a095ba85b5a3a940a095ba85908550a9a940a84053a85098ba81a041904190844081a8418031)) = box12133_8_gram225_run0 := by decide +kernel

private theorem box12133_8_gram225_run : box12133_8_gram223_right.bind (run row12133Orientation.signs 30 0x80b990b8b052b2a121a0b580a250ba4050a9b09890a5a095ba85b5a3a940a095ba85908550a9a940a84053a85098ba81a041904190844081a8418031) = box12133_8_gram225_run0 :=
  box12133_8_gram225_run0_eq

def box12133_8_gram225 : Tree 12 := .close 30 0x80b990b8b052b2a121a0b580a250ba4050a9b09890a5a095ba85b5a3a940a095ba85908550a9a940a84053a85098ba81a041904190844081a8418031
private theorem box12133_8_gram225_checked : box12133_8_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram225_run (by decide +kernel)

def box12133_8_gram223 : Tree 12 := .split 5 0xa840b19891a4a341a041 1 8 (49124060435795) box12133_8_gram224 box12133_8_gram225
private theorem box12133_8_gram223_checked : box12133_8_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram219_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram223_run box12133_8_gram223_left_eq box12133_8_gram223_right_eq box12133_8_gram224_checked box12133_8_gram225_checked

def box12133_8_gram219 : Tree 12 := .split 6 0xb580b0844310b49864a74081 1 10 (137782141837352) box12133_8_gram220 box12133_8_gram223
private theorem box12133_8_gram219_checked : box12133_8_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram218_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram219_run box12133_8_gram219_left_eq box12133_8_gram219_right_eq box12133_8_gram220_checked box12133_8_gram223_checked

private def box12133_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram218_right.bind (run row12133Orientation.signs 32 0xb062b2a1a27121b0ba40b198b076ba85b0846084814372b1ba81a0818671b27170314031b580b280a840431064b7b08471b361b374b18041b7314031431064b9b498b19891847483a0434381708140818041))).map Grid.toRows)
private def box12133_8_gram226_run0 : Option (Grid 12) := box12133_8_gram226_run0Rows.map Grid.ofRows
private theorem box12133_8_gram226_run0_eq : (box12133_8_gram218_right.bind (run row12133Orientation.signs 32 0xb062b2a1a27121b0ba40b198b076ba85b0846084814372b1ba81a0818671b27170314031b580b280a840431064b7b08471b361b374b18041b7314031431064b9b498b19891847483a0434381708140818041)) = box12133_8_gram226_run0 := by decide +kernel

private def box12133_8_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram226_run0.bind (run row12133Orientation.signs 9 0xb062b2a1a27121b0ba40b198b076ba85b084))).map Grid.toRows)
private def box12133_8_gram226_run32 : Option (Grid 12) := box12133_8_gram226_run32Rows.map Grid.ofRows
private theorem box12133_8_gram226_run32_eq : (box12133_8_gram226_run0.bind (run row12133Orientation.signs 9 0xb062b2a1a27121b0ba40b198b076ba85b084)) = box12133_8_gram226_run32 := by decide +kernel

private theorem box12133_8_gram226_run : box12133_8_gram218_right.bind (run row12133Orientation.signs 41 0xb062b2a1a27121b0ba40b198b076ba85b0846084814372b1ba81a0818671b27170314031b580b280a840431064b7b08471b361b374b18041b7314031431064b9b498b19891847483a0434381708140818041) = box12133_8_gram226_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb062b2a1a27121b0ba40b198b076ba85b0846084814372b1ba81a0818671b27170314031b580b280a840431064b7b08471b361b374b18041b7314031431064b9b498b19891847483a0434381708140818041 box12133_8_gram226_run0_eq (box12133_8_gram226_run32_eq)

def box12133_8_gram226 : Tree 12 := .close 41 0xb062b2a1a27121b0ba40b198b076ba85b0846084814372b1ba81a0818671b27170314031b580b280a840431064b7b08471b361b374b18041b7314031431064b9b498b19891847483a0434381708140818041
private theorem box12133_8_gram226_checked : box12133_8_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram226_run (by decide +kernel)

def box12133_8_gram218 : Tree 12 := .split 8 0x96b88671a04143106183438140818731 4 8 (60686629454510) box12133_8_gram219 box12133_8_gram226
private theorem box12133_8_gram218_checked : box12133_8_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram217_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram218_run box12133_8_gram218_left_eq box12133_8_gram218_right_eq box12133_8_gram219_checked box12133_8_gram226_checked

private def box12133_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram217_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_8_gram227_run0 : Option (Grid 12) := box12133_8_gram227_run0Rows.map Grid.ofRows
private theorem box12133_8_gram227_run0_eq : (box12133_8_gram217_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_8_gram227_run0 := by decide +kernel

private theorem box12133_8_gram227_run : box12133_8_gram217_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_8_gram227_run0 :=
  box12133_8_gram227_run0_eq

private def box12133_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram227_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram227_left : Option (Grid 12) := box12133_8_gram227_leftRows.map Grid.ofRows
private theorem box12133_8_gram227_left_eq : splitChild? row12133Orientation.signs box12133_8_gram227_run0 0 0 4 8 (60686629454510) false = box12133_8_gram227_left := by decide +kernel

private def box12133_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram227_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram227_right : Option (Grid 12) := box12133_8_gram227_rightRows.map Grid.ofRows
private theorem box12133_8_gram227_right_eq : splitChild? row12133Orientation.signs box12133_8_gram227_run0 0 0 4 8 (60686629454510) true = box12133_8_gram227_right := by decide +kernel

private def box12133_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram227_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_8_gram228_run0 : Option (Grid 12) := box12133_8_gram228_run0Rows.map Grid.ofRows
private theorem box12133_8_gram228_run0_eq : (box12133_8_gram227_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_8_gram228_run0 := by decide +kernel

private theorem box12133_8_gram228_run : box12133_8_gram227_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_8_gram228_run0 :=
  box12133_8_gram228_run0_eq

private def box12133_8_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram228_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram228_left : Option (Grid 12) := box12133_8_gram228_leftRows.map Grid.ofRows
private theorem box12133_8_gram228_left_eq : splitChild? row12133Orientation.signs box12133_8_gram228_run0 0 0 1 10 (137782141837352) false = box12133_8_gram228_left := by decide +kernel

private def box12133_8_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram228_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram228_right : Option (Grid 12) := box12133_8_gram228_rightRows.map Grid.ofRows
private theorem box12133_8_gram228_right_eq : splitChild? row12133Orientation.signs box12133_8_gram228_run0 0 0 1 10 (137782141837352) true = box12133_8_gram228_right := by decide +kernel

private theorem box12133_8_gram229_run : box12133_8_gram228_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram228_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram228_left

private def box12133_8_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram228_left 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram229_left : Option (Grid 12) := box12133_8_gram229_leftRows.map Grid.ofRows
private theorem box12133_8_gram229_left_eq : splitChild? row12133Orientation.signs box12133_8_gram228_left 0 0 1 8 (94263702111541) false = box12133_8_gram229_left := by decide +kernel

private def box12133_8_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram228_left 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram229_right : Option (Grid 12) := box12133_8_gram229_rightRows.map Grid.ofRows
private theorem box12133_8_gram229_right_eq : splitChild? row12133Orientation.signs box12133_8_gram228_left 0 0 1 8 (94263702111541) true = box12133_8_gram229_right := by decide +kernel

private def box12133_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram229_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031))).map Grid.toRows)
private def box12133_8_gram230_run0 : Option (Grid 12) := box12133_8_gram230_run0Rows.map Grid.ofRows
private theorem box12133_8_gram230_run0_eq : (box12133_8_gram229_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031)) = box12133_8_gram230_run0 := by decide +kernel

private theorem box12133_8_gram230_run : box12133_8_gram229_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031) = box12133_8_gram230_run0 :=
  box12133_8_gram230_run0_eq

private def box12133_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram230_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram230_left : Option (Grid 12) := box12133_8_gram230_leftRows.map Grid.ofRows
private theorem box12133_8_gram230_left_eq : splitChild? row12133Orientation.signs box12133_8_gram230_run0 0 0 4 8 (41458831926301) false = box12133_8_gram230_left := by decide +kernel

private def box12133_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram230_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram230_right : Option (Grid 12) := box12133_8_gram230_rightRows.map Grid.ofRows
private theorem box12133_8_gram230_right_eq : splitChild? row12133Orientation.signs box12133_8_gram230_run0 0 0 4 8 (41458831926301) true = box12133_8_gram230_right := by decide +kernel

private def box12133_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram230_left.bind (run row12133Orientation.signs 25 0xb43242a121304210321021baa285824042a5ba85b58050a954b8b084b580a94050a9b498b098a9849084ba814381a841a840))).map Grid.toRows)
private def box12133_8_gram231_run0 : Option (Grid 12) := box12133_8_gram231_run0Rows.map Grid.ofRows
private theorem box12133_8_gram231_run0_eq : (box12133_8_gram230_left.bind (run row12133Orientation.signs 25 0xb43242a121304210321021baa285824042a5ba85b58050a954b8b084b580a94050a9b498b098a9849084ba814381a841a840)) = box12133_8_gram231_run0 := by decide +kernel

private theorem box12133_8_gram231_run : box12133_8_gram230_left.bind (run row12133Orientation.signs 25 0xb43242a121304210321021baa285824042a5ba85b58050a954b8b084b580a94050a9b498b098a9849084ba814381a841a840) = box12133_8_gram231_run0 :=
  box12133_8_gram231_run0_eq

def box12133_8_gram231 : Tree 12 := .close 25 0xb43242a121304210321021baa285824042a5ba85b58050a954b8b084b580a94050a9b498b098a9849084ba814381a841a840
private theorem box12133_8_gram231_checked : box12133_8_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram231_run (by decide +kernel)

private def box12133_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram230_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a990a5a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840))).map Grid.toRows)
private def box12133_8_gram232_run0 : Option (Grid 12) := box12133_8_gram232_run0Rows.map Grid.ofRows
private theorem box12133_8_gram232_run0_eq : (box12133_8_gram230_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a990a5a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840)) = box12133_8_gram232_run0 := by decide +kernel

private theorem box12133_8_gram232_run : box12133_8_gram230_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a990a5a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840) = box12133_8_gram232_run0 :=
  box12133_8_gram232_run0_eq

def box12133_8_gram232 : Tree 12 := .close 25 0xb2a0a25050a990a5a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841a840
private theorem box12133_8_gram232_checked : box12133_8_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram232_run (by decide +kernel)

def box12133_8_gram230 : Tree 12 := .split 8 0xa041b5804210b198b084908140818031 4 8 (41458831926301) box12133_8_gram231 box12133_8_gram232
private theorem box12133_8_gram230_checked : box12133_8_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram229_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram230_run box12133_8_gram230_left_eq box12133_8_gram230_right_eq box12133_8_gram231_checked box12133_8_gram232_checked

private def box12133_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram229_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031))).map Grid.toRows)
private def box12133_8_gram233_run0 : Option (Grid 12) := box12133_8_gram233_run0Rows.map Grid.ofRows
private theorem box12133_8_gram233_run0_eq : (box12133_8_gram229_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031)) = box12133_8_gram233_run0 := by decide +kernel

private theorem box12133_8_gram233_run : box12133_8_gram229_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031) = box12133_8_gram233_run0 :=
  box12133_8_gram233_run0_eq

private def box12133_8_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram233_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram233_left : Option (Grid 12) := box12133_8_gram233_leftRows.map Grid.ofRows
private theorem box12133_8_gram233_left_eq : splitChild? row12133Orientation.signs box12133_8_gram233_run0 0 0 4 8 (41458831926301) false = box12133_8_gram233_left := by decide +kernel

private def box12133_8_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram233_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram233_right : Option (Grid 12) := box12133_8_gram233_rightRows.map Grid.ofRows
private theorem box12133_8_gram233_right_eq : splitChild? row12133Orientation.signs box12133_8_gram233_run0 0 0 4 8 (41458831926301) true = box12133_8_gram233_right := by decide +kernel

private def box12133_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram233_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084))).map Grid.toRows)
private def box12133_8_gram234_run0 : Option (Grid 12) := box12133_8_gram234_run0Rows.map Grid.ofRows
private theorem box12133_8_gram234_run0_eq : (box12133_8_gram233_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084)) = box12133_8_gram234_run0 := by decide +kernel

private theorem box12133_8_gram234_run : box12133_8_gram233_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58050a9a941b498b09891849084) = box12133_8_gram234_run0 :=
  box12133_8_gram234_run0_eq

def box12133_8_gram234 : Tree 12 := .close 10 0x108551a454b8b58050a9a941b498b09891849084
private theorem box12133_8_gram234_checked : box12133_8_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram233_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram234_run (by decide +kernel)

private def box12133_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram233_right.bind (run row12133Orientation.signs 32 0xb43243b1b2a1425154a042a032a021a05180a2503240a31050a9b19842a590a5a095a3859185a0b4b1a451a450a4b384b0845183ba41a941a041421054b8b4985398b1985098ba85938491849084ba8143814081a841a840))).map Grid.toRows)
private def box12133_8_gram235_run0 : Option (Grid 12) := box12133_8_gram235_run0Rows.map Grid.ofRows
private theorem box12133_8_gram235_run0_eq : (box12133_8_gram233_right.bind (run row12133Orientation.signs 32 0xb43243b1b2a1425154a042a032a021a05180a2503240a31050a9b19842a590a5a095a3859185a0b4b1a451a450a4b384b0845183ba41a941a041421054b8b4985398b1985098ba85938491849084ba8143814081a841a840)) = box12133_8_gram235_run0 := by decide +kernel

private def box12133_8_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram235_run0.bind (run row12133Orientation.signs 12 0xb43243b1b2a1425154a042a032a021a05180a2503240a310))).map Grid.toRows)
private def box12133_8_gram235_run32 : Option (Grid 12) := box12133_8_gram235_run32Rows.map Grid.ofRows
private theorem box12133_8_gram235_run32_eq : (box12133_8_gram235_run0.bind (run row12133Orientation.signs 12 0xb43243b1b2a1425154a042a032a021a05180a2503240a310)) = box12133_8_gram235_run32 := by decide +kernel

private theorem box12133_8_gram235_run : box12133_8_gram233_right.bind (run row12133Orientation.signs 44 0xb43243b1b2a1425154a042a032a021a05180a2503240a31050a9b19842a590a5a095a3859185a0b4b1a451a450a4b384b0845183ba41a941a041421054b8b4985398b1985098ba85938491849084ba8143814081a841a840) = box12133_8_gram235_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb43243b1b2a1425154a042a032a021a05180a2503240a31050a9b19842a590a5a095a3859185a0b4b1a451a450a4b384b0845183ba41a941a041421054b8b4985398b1985098ba85938491849084ba8143814081a841a840 box12133_8_gram235_run0_eq (box12133_8_gram235_run32_eq)

def box12133_8_gram235 : Tree 12 := .close 44 0xb43243b1b2a1425154a042a032a021a05180a2503240a31050a9b19842a590a5a095a3859185a0b4b1a451a450a4b384b0845183ba41a941a041421054b8b4985398b1985098ba85938491849084ba8143814081a841a840
private theorem box12133_8_gram235_checked : box12133_8_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram233_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram235_run (by decide +kernel)

def box12133_8_gram233 : Tree 12 := .split 8 0xa041b580b198b0989084908140818031 4 8 (41458831926301) box12133_8_gram234 box12133_8_gram235
private theorem box12133_8_gram233_checked : box12133_8_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram229_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram233_run box12133_8_gram233_left_eq box12133_8_gram233_right_eq box12133_8_gram234_checked box12133_8_gram235_checked

def box12133_8_gram229 : Tree 12 := .split 0 0x0 1 8 (94263702111541) box12133_8_gram230 box12133_8_gram233
private theorem box12133_8_gram229_checked : box12133_8_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram228_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram229_run box12133_8_gram229_left_eq box12133_8_gram229_right_eq box12133_8_gram230_checked box12133_8_gram233_checked

private def box12133_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram228_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_8_gram236_run0 : Option (Grid 12) := box12133_8_gram236_run0Rows.map Grid.ofRows
private theorem box12133_8_gram236_run0_eq : (box12133_8_gram228_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_8_gram236_run0 := by decide +kernel

private theorem box12133_8_gram236_run : box12133_8_gram228_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_8_gram236_run0 :=
  box12133_8_gram236_run0_eq

private def box12133_8_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram236_run0 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram236_left : Option (Grid 12) := box12133_8_gram236_leftRows.map Grid.ofRows
private theorem box12133_8_gram236_left_eq : splitChild? row12133Orientation.signs box12133_8_gram236_run0 0 0 1 8 (94263702111541) false = box12133_8_gram236_left := by decide +kernel

private def box12133_8_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram236_run0 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram236_right : Option (Grid 12) := box12133_8_gram236_rightRows.map Grid.ofRows
private theorem box12133_8_gram236_right_eq : splitChild? row12133Orientation.signs box12133_8_gram236_run0 0 0 1 8 (94263702111541) true = box12133_8_gram236_right := by decide +kernel

private def box12133_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram236_left.bind (run row12133Orientation.signs 23 0x813080b990b8b052b58151a450a4b2435490324042a550a4a04154904210b198b098509890844381908140818031))).map Grid.toRows)
private def box12133_8_gram237_run0 : Option (Grid 12) := box12133_8_gram237_run0Rows.map Grid.ofRows
private theorem box12133_8_gram237_run0_eq : (box12133_8_gram236_left.bind (run row12133Orientation.signs 23 0x813080b990b8b052b58151a450a4b2435490324042a550a4a04154904210b198b098509890844381908140818031)) = box12133_8_gram237_run0 := by decide +kernel

private theorem box12133_8_gram237_run : box12133_8_gram236_left.bind (run row12133Orientation.signs 23 0x813080b990b8b052b58151a450a4b2435490324042a550a4a04154904210b198b098509890844381908140818031) = box12133_8_gram237_run0 :=
  box12133_8_gram237_run0_eq

def box12133_8_gram237 : Tree 12 := .close 23 0x813080b990b8b052b58151a450a4b2435490324042a550a4a04154904210b198b098509890844381908140818031
private theorem box12133_8_gram237_checked : box12133_8_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram236_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram237_run (by decide +kernel)

private def box12133_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram236_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031))).map Grid.toRows)
private def box12133_8_gram238_run0 : Option (Grid 12) := box12133_8_gram238_run0Rows.map Grid.ofRows
private theorem box12133_8_gram238_run0_eq : (box12133_8_gram236_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031)) = box12133_8_gram238_run0 := by decide +kernel

private theorem box12133_8_gram238_run : box12133_8_gram236_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031) = box12133_8_gram238_run0 :=
  box12133_8_gram238_run0_eq

def box12133_8_gram238 : Tree 12 := .close 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031
private theorem box12133_8_gram238_checked : box12133_8_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram236_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram238_run (by decide +kernel)

def box12133_8_gram236 : Tree 12 := .split 1 0x91a4 1 8 (94263702111541) box12133_8_gram237 box12133_8_gram238
private theorem box12133_8_gram236_checked : box12133_8_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram228_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram236_run box12133_8_gram236_left_eq box12133_8_gram236_right_eq box12133_8_gram237_checked box12133_8_gram238_checked

def box12133_8_gram228 : Tree 12 := .split 2 0xb4989184 1 10 (137782141837352) box12133_8_gram229 box12133_8_gram236
private theorem box12133_8_gram228_checked : box12133_8_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram227_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram228_run box12133_8_gram228_left_eq box12133_8_gram228_right_eq box12133_8_gram229_checked box12133_8_gram236_checked

private def box12133_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram227_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841))).map Grid.toRows)
private def box12133_8_gram239_run0 : Option (Grid 12) := box12133_8_gram239_run0Rows.map Grid.ofRows
private theorem box12133_8_gram239_run0_eq : (box12133_8_gram227_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841)) = box12133_8_gram239_run0 := by decide +kernel

private theorem box12133_8_gram239_run : box12133_8_gram227_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841) = box12133_8_gram239_run0 :=
  box12133_8_gram239_run0_eq

private def box12133_8_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram239_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram239_left : Option (Grid 12) := box12133_8_gram239_leftRows.map Grid.ofRows
private theorem box12133_8_gram239_left_eq : splitChild? row12133Orientation.signs box12133_8_gram239_run0 0 0 1 10 (137782141837352) false = box12133_8_gram239_left := by decide +kernel

private def box12133_8_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram239_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram239_right : Option (Grid 12) := box12133_8_gram239_rightRows.map Grid.ofRows
private theorem box12133_8_gram239_right_eq : splitChild? row12133Orientation.signs box12133_8_gram239_run0 0 0 1 10 (137782141837352) true = box12133_8_gram239_right := by decide +kernel

private def box12133_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram239_left.bind (run row12133Orientation.signs 10 0xba41b1a4ba81ba85b1a4a840ba85ba84a841a041))).map Grid.toRows)
private def box12133_8_gram240_run0 : Option (Grid 12) := box12133_8_gram240_run0Rows.map Grid.ofRows
private theorem box12133_8_gram240_run0_eq : (box12133_8_gram239_left.bind (run row12133Orientation.signs 10 0xba41b1a4ba81ba85b1a4a840ba85ba84a841a041)) = box12133_8_gram240_run0 := by decide +kernel

private theorem box12133_8_gram240_run : box12133_8_gram239_left.bind (run row12133Orientation.signs 10 0xba41b1a4ba81ba85b1a4a840ba85ba84a841a041) = box12133_8_gram240_run0 :=
  box12133_8_gram240_run0_eq

private def box12133_8_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram240_run0 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram240_left : Option (Grid 12) := box12133_8_gram240_leftRows.map Grid.ofRows
private theorem box12133_8_gram240_left_eq : splitChild? row12133Orientation.signs box12133_8_gram240_run0 0 0 1 8 (94263702111541) false = box12133_8_gram240_left := by decide +kernel

private def box12133_8_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram240_run0 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram240_right : Option (Grid 12) := box12133_8_gram240_rightRows.map Grid.ofRows
private theorem box12133_8_gram240_right_eq : splitChild? row12133Orientation.signs box12133_8_gram240_run0 0 0 1 8 (94263702111541) true = box12133_8_gram240_right := by decide +kernel

private def box12133_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram240_left.bind (run row12133Orientation.signs 25 0x50a450949084408184a054a0a85054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_8_gram241_run0 : Option (Grid 12) := box12133_8_gram241_run0Rows.map Grid.ofRows
private theorem box12133_8_gram241_run0_eq : (box12133_8_gram240_left.bind (run row12133Orientation.signs 25 0x50a450949084408184a054a0a85054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031)) = box12133_8_gram241_run0 := by decide +kernel

private theorem box12133_8_gram241_run : box12133_8_gram240_left.bind (run row12133Orientation.signs 25 0x50a450949084408184a054a0a85054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031) = box12133_8_gram241_run0 :=
  box12133_8_gram241_run0_eq

def box12133_8_gram241 : Tree 12 := .close 25 0x50a450949084408184a054a0a85054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031
private theorem box12133_8_gram241_checked : box12133_8_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram240_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram241_run (by decide +kernel)

private def box12133_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram240_right.bind (run row12133Orientation.signs 17 0xb185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031))).map Grid.toRows)
private def box12133_8_gram242_run0 : Option (Grid 12) := box12133_8_gram242_run0Rows.map Grid.ofRows
private theorem box12133_8_gram242_run0_eq : (box12133_8_gram240_right.bind (run row12133Orientation.signs 17 0xb185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031)) = box12133_8_gram242_run0 := by decide +kernel

private theorem box12133_8_gram242_run : box12133_8_gram240_right.bind (run row12133Orientation.signs 17 0xb185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031) = box12133_8_gram242_run0 :=
  box12133_8_gram242_run0_eq

def box12133_8_gram242 : Tree 12 := .close 17 0xb185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031
private theorem box12133_8_gram242_checked : box12133_8_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram240_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram242_run (by decide +kernel)

def box12133_8_gram240 : Tree 12 := .split 10 0xba41b1a4ba81ba85b1a4a840ba85ba84a841a041 1 8 (94263702111541) box12133_8_gram241 box12133_8_gram242
private theorem box12133_8_gram240_checked : box12133_8_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram239_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram240_run box12133_8_gram240_left_eq box12133_8_gram240_right_eq box12133_8_gram241_checked box12133_8_gram242_checked

private def box12133_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram239_right.bind (run row12133Orientation.signs 32 0x321032ba21ba21b772b6b276ba8571b3a3b172b1b2a1b581b371a271ba41b731b1a471b372b1b731ba85b1a471b3b5a1ba41a840ba85b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_8_gram243_run0 : Option (Grid 12) := box12133_8_gram243_run0Rows.map Grid.ofRows
private theorem box12133_8_gram243_run0_eq : (box12133_8_gram239_right.bind (run row12133Orientation.signs 32 0x321032ba21ba21b772b6b276ba8571b3a3b172b1b2a1b581b371a271ba41b731b1a471b372b1b731ba85b1a471b3b5a1ba41a840ba85b1a451a4ba81a841a041)) = box12133_8_gram243_run0 := by decide +kernel

private theorem box12133_8_gram243_run : box12133_8_gram239_right.bind (run row12133Orientation.signs 32 0x321032ba21ba21b772b6b276ba8571b3a3b172b1b2a1b581b371a271ba41b731b1a471b372b1b731ba85b1a471b3b5a1ba41a840ba85b1a451a4ba81a841a041) = box12133_8_gram243_run0 :=
  box12133_8_gram243_run0_eq

def box12133_8_gram243 : Tree 12 := .close 32 0x321032ba21ba21b772b6b276ba8571b3a3b172b1b2a1b581b371a271ba41b731b1a471b372b1b731ba85b1a471b3b5a1ba41a840ba85b1a451a4ba81a841a041
private theorem box12133_8_gram243_checked : box12133_8_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram239_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram243_run (by decide +kernel)

def box12133_8_gram239 : Tree 12 := .split 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841 1 10 (137782141837352) box12133_8_gram240 box12133_8_gram243
private theorem box12133_8_gram239_checked : box12133_8_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram227_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram239_run box12133_8_gram239_left_eq box12133_8_gram239_right_eq box12133_8_gram240_checked box12133_8_gram243_checked

def box12133_8_gram227 : Tree 12 := .split 3 0x904140818031 4 8 (60686629454510) box12133_8_gram228 box12133_8_gram239
private theorem box12133_8_gram227_checked : box12133_8_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram217_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram227_run box12133_8_gram227_left_eq box12133_8_gram227_right_eq box12133_8_gram228_checked box12133_8_gram239_checked

def box12133_8_gram217 : Tree 12 := .split 0 0x0 1 8 (71693881273668) box12133_8_gram218 box12133_8_gram227
private theorem box12133_8_gram217_checked : box12133_8_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram217_run box12133_8_gram217_left_eq box12133_8_gram217_right_eq box12133_8_gram218_checked box12133_8_gram227_checked

private def box12133_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram216_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_8_gram244_run0 : Option (Grid 12) := box12133_8_gram244_run0Rows.map Grid.ofRows
private theorem box12133_8_gram244_run0_eq : (box12133_8_gram216_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_8_gram244_run0 := by decide +kernel

private theorem box12133_8_gram244_run : box12133_8_gram216_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_8_gram244_run0 :=
  box12133_8_gram244_run0_eq

private def box12133_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram244_run0 0 0 1 8 (71693881273668) false).map Grid.toRows)
private def box12133_8_gram244_left : Option (Grid 12) := box12133_8_gram244_leftRows.map Grid.ofRows
private theorem box12133_8_gram244_left_eq : splitChild? row12133Orientation.signs box12133_8_gram244_run0 0 0 1 8 (71693881273668) false = box12133_8_gram244_left := by decide +kernel

private def box12133_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram244_run0 0 0 1 8 (71693881273668) true).map Grid.toRows)
private def box12133_8_gram244_right : Option (Grid 12) := box12133_8_gram244_rightRows.map Grid.ofRows
private theorem box12133_8_gram244_right_eq : splitChild? row12133Orientation.signs box12133_8_gram244_run0 0 0 1 8 (71693881273668) true = box12133_8_gram244_right := by decide +kernel

private def box12133_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram244_left.bind (run row12133Orientation.signs 8 0x9041431091a4438170814081a8318731))).map Grid.toRows)
private def box12133_8_gram245_run0 : Option (Grid 12) := box12133_8_gram245_run0Rows.map Grid.ofRows
private theorem box12133_8_gram245_run0_eq : (box12133_8_gram244_left.bind (run row12133Orientation.signs 8 0x9041431091a4438170814081a8318731)) = box12133_8_gram245_run0 := by decide +kernel

private theorem box12133_8_gram245_run : box12133_8_gram244_left.bind (run row12133Orientation.signs 8 0x9041431091a4438170814081a8318731) = box12133_8_gram245_run0 :=
  box12133_8_gram245_run0_eq

private def box12133_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram245_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram245_left : Option (Grid 12) := box12133_8_gram245_leftRows.map Grid.ofRows
private theorem box12133_8_gram245_left_eq : splitChild? row12133Orientation.signs box12133_8_gram245_run0 0 0 4 8 (60686629454510) false = box12133_8_gram245_left := by decide +kernel

private def box12133_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram245_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram245_right : Option (Grid 12) := box12133_8_gram245_rightRows.map Grid.ofRows
private theorem box12133_8_gram245_right_eq : splitChild? row12133Orientation.signs box12133_8_gram245_run0 0 0 4 8 (60686629454510) true = box12133_8_gram245_right := by decide +kernel

private def box12133_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram245_left.bind (run row12133Orientation.signs 32 0xa095908590a4a0439580a950a94043105098908550a4a043408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841))).map Grid.toRows)
private def box12133_8_gram246_run0 : Option (Grid 12) := box12133_8_gram246_run0Rows.map Grid.ofRows
private theorem box12133_8_gram246_run0_eq : (box12133_8_gram245_left.bind (run row12133Orientation.signs 32 0xa095908590a4a0439580a950a94043105098908550a4a043408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841)) = box12133_8_gram246_run0 := by decide +kernel

private def box12133_8_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram246_run0.bind (run row12133Orientation.signs 3 0xa095908590a4))).map Grid.toRows)
private def box12133_8_gram246_run32 : Option (Grid 12) := box12133_8_gram246_run32Rows.map Grid.ofRows
private theorem box12133_8_gram246_run32_eq : (box12133_8_gram246_run0.bind (run row12133Orientation.signs 3 0xa095908590a4)) = box12133_8_gram246_run32 := by decide +kernel

private theorem box12133_8_gram246_run : box12133_8_gram245_left.bind (run row12133Orientation.signs 35 0xa095908590a4a0439580a950a94043105098908550a4a043408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841) = box12133_8_gram246_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa095908590a4a0439580a950a94043105098908550a4a043408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841 box12133_8_gram246_run0_eq (box12133_8_gram246_run32_eq)

def box12133_8_gram246 : Tree 12 := .close 35 0xa095908590a4a0439580a950a94043105098908550a4a043408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841
private theorem box12133_8_gram246_checked : box12133_8_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram245_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram246_run (by decide +kernel)

private def box12133_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram245_right.bind (run row12133Orientation.signs 26 0x40baba85a0b4b084b5a3ba73a043ba41a341ba314031a850a840b5405340431054b8b498b198509891849084a043438140818041))).map Grid.toRows)
private def box12133_8_gram247_run0 : Option (Grid 12) := box12133_8_gram247_run0Rows.map Grid.ofRows
private theorem box12133_8_gram247_run0_eq : (box12133_8_gram245_right.bind (run row12133Orientation.signs 26 0x40baba85a0b4b084b5a3ba73a043ba41a341ba314031a850a840b5405340431054b8b498b198509891849084a043438140818041)) = box12133_8_gram247_run0 := by decide +kernel

private theorem box12133_8_gram247_run : box12133_8_gram245_right.bind (run row12133Orientation.signs 26 0x40baba85a0b4b084b5a3ba73a043ba41a341ba314031a850a840b5405340431054b8b498b198509891849084a043438140818041) = box12133_8_gram247_run0 :=
  box12133_8_gram247_run0_eq

def box12133_8_gram247 : Tree 12 := .close 26 0x40baba85a0b4b084b5a3ba73a043ba41a341ba314031a850a840b5405340431054b8b498b198509891849084a043438140818041
private theorem box12133_8_gram247_checked : box12133_8_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram247_run (by decide +kernel)

def box12133_8_gram245 : Tree 12 := .split 8 0x9041431091a4438170814081a8318731 4 8 (60686629454510) box12133_8_gram246 box12133_8_gram247
private theorem box12133_8_gram245_checked : box12133_8_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram244_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram245_run box12133_8_gram245_left_eq box12133_8_gram245_right_eq box12133_8_gram246_checked box12133_8_gram247_checked

private def box12133_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram244_right.bind (run row12133Orientation.signs 4 0x904191a440818031))).map Grid.toRows)
private def box12133_8_gram248_run0 : Option (Grid 12) := box12133_8_gram248_run0Rows.map Grid.ofRows
private theorem box12133_8_gram248_run0_eq : (box12133_8_gram244_right.bind (run row12133Orientation.signs 4 0x904191a440818031)) = box12133_8_gram248_run0 := by decide +kernel

private theorem box12133_8_gram248_run : box12133_8_gram244_right.bind (run row12133Orientation.signs 4 0x904191a440818031) = box12133_8_gram248_run0 :=
  box12133_8_gram248_run0_eq

private def box12133_8_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram248_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram248_left : Option (Grid 12) := box12133_8_gram248_leftRows.map Grid.ofRows
private theorem box12133_8_gram248_left_eq : splitChild? row12133Orientation.signs box12133_8_gram248_run0 0 0 4 8 (60686629454510) false = box12133_8_gram248_left := by decide +kernel

private def box12133_8_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram248_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram248_right : Option (Grid 12) := box12133_8_gram248_rightRows.map Grid.ofRows
private theorem box12133_8_gram248_right_eq : splitChild? row12133Orientation.signs box12133_8_gram248_run0 0 0 4 8 (60686629454510) true = box12133_8_gram248_right := by decide +kernel

private def box12133_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram248_left.bind (run row12133Orientation.signs 32 0x51a450a454a1a0515198509851a450a454a195b8b58151a454a1908154b8b58151a454b8b1985198b58191a451a45490b19850989081a94191a4a941b49891849084))).map Grid.toRows)
private def box12133_8_gram249_run0 : Option (Grid 12) := box12133_8_gram249_run0Rows.map Grid.ofRows
private theorem box12133_8_gram249_run0_eq : (box12133_8_gram248_left.bind (run row12133Orientation.signs 32 0x51a450a454a1a0515198509851a450a454a195b8b58151a454a1908154b8b58151a454b8b1985198b58191a451a45490b19850989081a94191a4a941b49891849084)) = box12133_8_gram249_run0 := by decide +kernel

private def box12133_8_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram249_run0.bind (run row12133Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12133_8_gram249_run32 : Option (Grid 12) := box12133_8_gram249_run32Rows.map Grid.ofRows
private theorem box12133_8_gram249_run32_eq : (box12133_8_gram249_run0.bind (run row12133Orientation.signs 1 0x51a4)) = box12133_8_gram249_run32 := by decide +kernel

private theorem box12133_8_gram249_run : box12133_8_gram248_left.bind (run row12133Orientation.signs 33 0x51a450a454a1a0515198509851a450a454a195b8b58151a454a1908154b8b58151a454b8b1985198b58191a451a45490b19850989081a94191a4a941b49891849084) = box12133_8_gram249_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x51a450a454a1a0515198509851a450a454a195b8b58151a454a1908154b8b58151a454b8b1985198b58191a451a45490b19850989081a94191a4a941b49891849084 box12133_8_gram249_run0_eq (box12133_8_gram249_run32_eq)

private def box12133_8_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram249_run32 0 0 1 10 (184002584813056) false).map Grid.toRows)
private def box12133_8_gram249_left : Option (Grid 12) := box12133_8_gram249_leftRows.map Grid.ofRows
private theorem box12133_8_gram249_left_eq : splitChild? row12133Orientation.signs box12133_8_gram249_run32 0 0 1 10 (184002584813056) false = box12133_8_gram249_left := by decide +kernel

private def box12133_8_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram249_run32 0 0 1 10 (184002584813056) true).map Grid.toRows)
private def box12133_8_gram249_right : Option (Grid 12) := box12133_8_gram249_rightRows.map Grid.ofRows
private theorem box12133_8_gram249_right_eq : splitChild? row12133Orientation.signs box12133_8_gram249_run32 0 0 1 10 (184002584813056) true = box12133_8_gram249_right := by decide +kernel

private def box12133_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram249_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941))).map Grid.toRows)
private def box12133_8_gram250_run0 : Option (Grid 12) := box12133_8_gram250_run0Rows.map Grid.ofRows
private theorem box12133_8_gram250_run0_eq : (box12133_8_gram249_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941)) = box12133_8_gram250_run0 := by decide +kernel

private theorem box12133_8_gram250_run : box12133_8_gram249_left.bind (run row12133Orientation.signs 5 0xa095908550a4a051a941) = box12133_8_gram250_run0 :=
  box12133_8_gram250_run0_eq

def box12133_8_gram250 : Tree 12 := .close 5 0xa095908550a4a051a941
private theorem box12133_8_gram250_checked : box12133_8_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram249_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram250_run (by decide +kernel)

private def box12133_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram249_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_8_gram251_run0 : Option (Grid 12) := box12133_8_gram251_run0Rows.map Grid.ofRows
private theorem box12133_8_gram251_run0_eq : (box12133_8_gram249_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_8_gram251_run0 := by decide +kernel

private theorem box12133_8_gram251_run : box12133_8_gram249_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_8_gram251_run0 :=
  box12133_8_gram251_run0_eq

def box12133_8_gram251 : Tree 12 := .close 1 0xa031
private theorem box12133_8_gram251_checked : box12133_8_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram249_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram251_run (by decide +kernel)

def box12133_8_gram249 : Tree 12 := .split 33 0x51a450a454a1a0515198509851a450a454a195b8b58151a454a1908154b8b58151a454b8b1985198b58191a451a45490b19850989081a94191a4a941b49891849084 1 10 (184002584813056) box12133_8_gram250 box12133_8_gram251
private theorem box12133_8_gram249_checked : box12133_8_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram248_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram249_run box12133_8_gram249_left_eq box12133_8_gram249_right_eq box12133_8_gram250_checked box12133_8_gram251_checked

private def box12133_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram248_right.bind (run row12133Orientation.signs 19 0x108551a454b8b598b581958051a450a454b8b58151a454b8b580b184b084b498b19890844081))).map Grid.toRows)
private def box12133_8_gram252_run0 : Option (Grid 12) := box12133_8_gram252_run0Rows.map Grid.ofRows
private theorem box12133_8_gram252_run0_eq : (box12133_8_gram248_right.bind (run row12133Orientation.signs 19 0x108551a454b8b598b581958051a450a454b8b58151a454b8b580b184b084b498b19890844081)) = box12133_8_gram252_run0 := by decide +kernel

private theorem box12133_8_gram252_run : box12133_8_gram248_right.bind (run row12133Orientation.signs 19 0x108551a454b8b598b581958051a450a454b8b58151a454b8b580b184b084b498b19890844081) = box12133_8_gram252_run0 :=
  box12133_8_gram252_run0_eq

def box12133_8_gram252 : Tree 12 := .close 19 0x108551a454b8b598b581958051a450a454b8b58151a454b8b580b184b084b498b19890844081
private theorem box12133_8_gram252_checked : box12133_8_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram248_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram252_run (by decide +kernel)

def box12133_8_gram248 : Tree 12 := .split 4 0x904191a440818031 4 8 (60686629454510) box12133_8_gram249 box12133_8_gram252
private theorem box12133_8_gram248_checked : box12133_8_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram244_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram248_run box12133_8_gram248_left_eq box12133_8_gram248_right_eq box12133_8_gram249_checked box12133_8_gram252_checked

def box12133_8_gram244 : Tree 12 := .split 2 0xa041a031 1 8 (71693881273668) box12133_8_gram245 box12133_8_gram248
private theorem box12133_8_gram244_checked : box12133_8_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram216_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram244_run box12133_8_gram244_left_eq box12133_8_gram244_right_eq box12133_8_gram245_checked box12133_8_gram248_checked

def box12133_8_gram216 : Tree 12 := .split 0 0x0 1 10 (160892363325204) box12133_8_gram217 box12133_8_gram244
private theorem box12133_8_gram216_checked : box12133_8_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram216_run box12133_8_gram216_left_eq box12133_8_gram216_right_eq box12133_8_gram217_checked box12133_8_gram244_checked

private def box12133_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram215_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_8_gram253_run0 : Option (Grid 12) := box12133_8_gram253_run0Rows.map Grid.ofRows
private theorem box12133_8_gram253_run0_eq : (box12133_8_gram215_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381)) = box12133_8_gram253_run0 := by decide +kernel

private def box12133_8_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram253_run0.bind (run row12133Orientation.signs 1 0xa195))).map Grid.toRows)
private def box12133_8_gram253_run32 : Option (Grid 12) := box12133_8_gram253_run32Rows.map Grid.ofRows
private theorem box12133_8_gram253_run32_eq : (box12133_8_gram253_run0.bind (run row12133Orientation.signs 1 0xa195)) = box12133_8_gram253_run32 := by decide +kernel

private theorem box12133_8_gram253_run : box12133_8_gram215_right.bind (run row12133Orientation.signs 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381) = box12133_8_gram253_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381 box12133_8_gram253_run0_eq (box12133_8_gram253_run32_eq)

def box12133_8_gram253 : Tree 12 := .close 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381
private theorem box12133_8_gram253_checked : box12133_8_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram215_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram253_run (by decide +kernel)

def box12133_8_gram215 : Tree 12 := .split 0 0x0 4 8 (99142224510928) box12133_8_gram216 box12133_8_gram253
theorem box12133_8_gram215_checked : box12133_8_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram214_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram215_run box12133_8_gram215_left_eq box12133_8_gram215_right_eq box12133_8_gram216_checked box12133_8_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
