module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_14_gram25_run : box5674_14_gram5_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram5_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram5_right

private def box5674_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_right 0 0 3 9 (-158288782473775) false).map Grid.toRows)
private def box5674_14_gram25_left : Option (Grid 12) := box5674_14_gram25_leftRows.map Grid.ofRows
private theorem box5674_14_gram25_left_eq : splitChild? row5674Orientation.signs box5674_14_gram5_right 0 0 3 9 (-158288782473775) false = box5674_14_gram25_left := by decide +kernel

private def box5674_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_right 0 0 3 9 (-158288782473775) true).map Grid.toRows)
private def box5674_14_gram25_right : Option (Grid 12) := box5674_14_gram25_rightRows.map Grid.ofRows
private theorem box5674_14_gram25_right_eq : splitChild? row5674Orientation.signs box5674_14_gram5_right 0 0 3 9 (-158288782473775) true = box5674_14_gram25_right := by decide +kernel

private def box5674_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram25_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram26_run0 : Option (Grid 12) := box5674_14_gram26_run0Rows.map Grid.ofRows
private theorem box5674_14_gram26_run0_eq : (box5674_14_gram25_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram26_run0 := by decide +kernel

private theorem box5674_14_gram26_run : box5674_14_gram25_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram26_run0 :=
  box5674_14_gram26_run0_eq

def box5674_14_gram26 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram26_checked : box5674_14_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram26_run (by decide +kernel)

private def box5674_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram25_right.bind (run row5674Orientation.signs 8 0x3210b162b062429021303296b2937193906340919031))).map Grid.toRows)
private def box5674_14_gram27_run0 : Option (Grid 12) := box5674_14_gram27_run0Rows.map Grid.ofRows
private theorem box5674_14_gram27_run0_eq : (box5674_14_gram25_right.bind (run row5674Orientation.signs 8 0x3210b162b062429021303296b2937193906340919031)) = box5674_14_gram27_run0 := by decide +kernel

private def box5674_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram27_run0.bind (run row5674Orientation.signs 3 0x3210b162b062))).map Grid.toRows)
private def box5674_14_gram27_run8 : Option (Grid 12) := box5674_14_gram27_run8Rows.map Grid.ofRows
private theorem box5674_14_gram27_run8_eq : (box5674_14_gram27_run0.bind (run row5674Orientation.signs 3 0x3210b162b062)) = box5674_14_gram27_run8 := by decide +kernel

private theorem box5674_14_gram27_run : box5674_14_gram25_right.bind (run row5674Orientation.signs 11 0x3210b162b062429021303296b2937193906340919031) = box5674_14_gram27_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x3210b162b062429021303296b2937193906340919031 box5674_14_gram27_run0_eq (box5674_14_gram27_run8_eq)

private def box5674_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram27_run8 0 0 7 9 (-141622774436083) false).map Grid.toRows)
private def box5674_14_gram27_left : Option (Grid 12) := box5674_14_gram27_leftRows.map Grid.ofRows
private theorem box5674_14_gram27_left_eq : splitChild? row5674Orientation.signs box5674_14_gram27_run8 0 0 7 9 (-141622774436083) false = box5674_14_gram27_left := by decide +kernel

private def box5674_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram27_run8 0 0 7 9 (-141622774436083) true).map Grid.toRows)
private def box5674_14_gram27_right : Option (Grid 12) := box5674_14_gram27_rightRows.map Grid.ofRows
private theorem box5674_14_gram27_right_eq : splitChild? row5674Orientation.signs box5674_14_gram27_run8 0 0 7 9 (-141622774436083) true = box5674_14_gram27_right := by decide +kernel

private def box5674_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram27_left.bind (run row5674Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5674_14_gram28_run0 : Option (Grid 12) := box5674_14_gram28_run0Rows.map Grid.ofRows
private theorem box5674_14_gram28_run0_eq : (box5674_14_gram27_left.bind (run row5674Orientation.signs 2 0xa193a397)) = box5674_14_gram28_run0 := by decide +kernel

private theorem box5674_14_gram28_run : box5674_14_gram27_left.bind (run row5674Orientation.signs 2 0xa193a397) = box5674_14_gram28_run0 :=
  box5674_14_gram28_run0_eq

private def box5674_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram28_run0 0 0 1 9 (88076489134446) false).map Grid.toRows)
private def box5674_14_gram28_left : Option (Grid 12) := box5674_14_gram28_leftRows.map Grid.ofRows
private theorem box5674_14_gram28_left_eq : splitChild? row5674Orientation.signs box5674_14_gram28_run0 0 0 1 9 (88076489134446) false = box5674_14_gram28_left := by decide +kernel

private def box5674_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram28_run0 0 0 1 9 (88076489134446) true).map Grid.toRows)
private def box5674_14_gram28_right : Option (Grid 12) := box5674_14_gram28_rightRows.map Grid.ofRows
private theorem box5674_14_gram28_right_eq : splitChild? row5674Orientation.signs box5674_14_gram28_run0 0 0 1 9 (88076489134446) true = box5674_14_gram28_right := by decide +kernel

private def box5674_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram28_left.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a291804174909870a295a1b360938043439140919031))).map Grid.toRows)
private def box5674_14_gram29_run0 : Option (Grid 12) := box5674_14_gram29_run0Rows.map Grid.ofRows
private theorem box5674_14_gram29_run0_eq : (box5674_14_gram28_left.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a291804174909870a295a1b360938043439140919031)) = box5674_14_gram29_run0 := by decide +kernel

private def box5674_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run0.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a29180417490))).map Grid.toRows)
private def box5674_14_gram29_run8 : Option (Grid 12) := box5674_14_gram29_run8Rows.map Grid.ofRows
private theorem box5674_14_gram29_run8_eq : (box5674_14_gram29_run0.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a29180417490)) = box5674_14_gram29_run8 := by decide +kernel

private def box5674_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run8.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074))).map Grid.toRows)
private def box5674_14_gram29_run16 : Option (Grid 12) := box5674_14_gram29_run16Rows.map Grid.ofRows
private theorem box5674_14_gram29_run16_eq : (box5674_14_gram29_run8.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074)) = box5674_14_gram29_run16 := by decide +kernel

private def box5674_14_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run16.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3))).map Grid.toRows)
private def box5674_14_gram29_run24 : Option (Grid 12) := box5674_14_gram29_run24Rows.map Grid.ofRows
private theorem box5674_14_gram29_run24_eq : (box5674_14_gram29_run16.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3)) = box5674_14_gram29_run24 := by decide +kernel

private def box5674_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run24.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a37043))).map Grid.toRows)
private def box5674_14_gram29_run32 : Option (Grid 12) := box5674_14_gram29_run32Rows.map Grid.ofRows
private theorem box5674_14_gram29_run32_eq : (box5674_14_gram29_run24.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a37043)) = box5674_14_gram29_run32 := by decide +kernel

private def box5674_14_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run32.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295))).map Grid.toRows)
private def box5674_14_gram29_run40 : Option (Grid 12) := box5674_14_gram29_run40Rows.map Grid.ofRows
private theorem box5674_14_gram29_run40_eq : (box5674_14_gram29_run32.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295)) = box5674_14_gram29_run40 := by decide +kernel

private def box5674_14_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run40.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_14_gram29_run48 : Option (Grid 12) := box5674_14_gram29_run48Rows.map Grid.ofRows
private theorem box5674_14_gram29_run48_eq : (box5674_14_gram29_run40.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3)) = box5674_14_gram29_run48 := by decide +kernel

private def box5674_14_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run48.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932))).map Grid.toRows)
private def box5674_14_gram29_run56 : Option (Grid 12) := box5674_14_gram29_run56Rows.map Grid.ofRows
private theorem box5674_14_gram29_run56_eq : (box5674_14_gram29_run48.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932)) = box5674_14_gram29_run56 := by decide +kernel

private def box5674_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run56.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b184))).map Grid.toRows)
private def box5674_14_gram29_run64 : Option (Grid 12) := box5674_14_gram29_run64Rows.map Grid.ofRows
private theorem box5674_14_gram29_run64_eq : (box5674_14_gram29_run56.bind (run row5674Orientation.signs 8 0x8194a2b3b2a3b062ba9174909870b396a295b184)) = box5674_14_gram29_run64 := by decide +kernel

private def box5674_14_gram29_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_run64.bind (run row5674Orientation.signs 2 0x8194a2b3))).map Grid.toRows)
private def box5674_14_gram29_run72 : Option (Grid 12) := box5674_14_gram29_run72Rows.map Grid.ofRows
private theorem box5674_14_gram29_run72_eq : (box5674_14_gram29_run64.bind (run row5674Orientation.signs 2 0x8194a2b3)) = box5674_14_gram29_run72 := by decide +kernel

private theorem box5674_14_gram29_run : box5674_14_gram28_left.bind (run row5674Orientation.signs 74 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a291804174909870a295a1b360938043439140919031) = box5674_14_gram29_run72 :=
  run_from_eq row5674Orientation.signs 8 66 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a291804174909870a295a1b360938043439140919031 box5674_14_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 58 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a29180417490 box5674_14_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 50 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074 box5674_14_gram29_run16_eq (run_from_eq row5674Orientation.signs 8 42 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3 box5674_14_gram29_run24_eq (run_from_eq row5674Orientation.signs 8 34 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a37043 box5674_14_gram29_run32_eq (run_from_eq row5674Orientation.signs 8 26 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295 box5674_14_gram29_run40_eq (run_from_eq row5674Orientation.signs 8 18 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3 box5674_14_gram29_run48_eq (run_from_eq row5674Orientation.signs 8 10 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932 box5674_14_gram29_run56_eq (run_from_eq row5674Orientation.signs 8 2 0x8194a2b3b2a3b062ba9174909870b396a295b184 box5674_14_gram29_run64_eq (box5674_14_gram29_run72_eq)))))))))

private def box5674_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram29_run72 0 0 3 9 (-144215869073210) false).map Grid.toRows)
private def box5674_14_gram29_left : Option (Grid 12) := box5674_14_gram29_leftRows.map Grid.ofRows
private theorem box5674_14_gram29_left_eq : splitChild? row5674Orientation.signs box5674_14_gram29_run72 0 0 3 9 (-144215869073210) false = box5674_14_gram29_left := by decide +kernel

private def box5674_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram29_run72 0 0 3 9 (-144215869073210) true).map Grid.toRows)
private def box5674_14_gram29_right : Option (Grid 12) := box5674_14_gram29_rightRows.map Grid.ofRows
private theorem box5674_14_gram29_right_eq : splitChild? row5674Orientation.signs box5674_14_gram29_run72 0 0 3 9 (-144215869073210) true = box5674_14_gram29_right := by decide +kernel

private def box5674_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram30_run0 : Option (Grid 12) := box5674_14_gram30_run0Rows.map Grid.ofRows
private theorem box5674_14_gram30_run0_eq : (box5674_14_gram29_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram30_run0 := by decide +kernel

private theorem box5674_14_gram30_run : box5674_14_gram29_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram30_run0 :=
  box5674_14_gram30_run0_eq

def box5674_14_gram30 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram30_checked : box5674_14_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram30_run (by decide +kernel)

private def box5674_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram29_right.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793769371936193906395a2b062b932b430))).map Grid.toRows)
private def box5674_14_gram31_run0 : Option (Grid 12) := box5674_14_gram31_run0Rows.map Grid.ofRows
private theorem box5674_14_gram31_run0_eq : (box5674_14_gram29_right.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793769371936193906395a2b062b932b430)) = box5674_14_gram31_run0 := by decide +kernel

private def box5674_14_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run0.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793))).map Grid.toRows)
private def box5674_14_gram31_run8 : Option (Grid 12) := box5674_14_gram31_run8Rows.map Grid.ofRows
private theorem box5674_14_gram31_run8_eq : (box5674_14_gram31_run0.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793)) = box5674_14_gram31_run8 := by decide +kernel

private def box5674_14_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run8.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b396))).map Grid.toRows)
private def box5674_14_gram31_run16 : Option (Grid 12) := box5674_14_gram31_run16Rows.map Grid.ofRows
private theorem box5674_14_gram31_run16_eq : (box5674_14_gram31_run8.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b396)) = box5674_14_gram31_run16 := by decide +kernel

private def box5674_14_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run16.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932))).map Grid.toRows)
private def box5674_14_gram31_run24 : Option (Grid 12) := box5674_14_gram31_run24Rows.map Grid.ofRows
private theorem box5674_14_gram31_run24_eq : (box5674_14_gram31_run16.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932)) = box5674_14_gram31_run24 := by decide +kernel

private def box5674_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run24.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3))).map Grid.toRows)
private def box5674_14_gram31_run32 : Option (Grid 12) := box5674_14_gram31_run32Rows.map Grid.ofRows
private theorem box5674_14_gram31_run32_eq : (box5674_14_gram31_run24.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3)) = box5674_14_gram31_run32 := by decide +kernel

private def box5674_14_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run32.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b6))).map Grid.toRows)
private def box5674_14_gram31_run40 : Option (Grid 12) := box5674_14_gram31_run40Rows.map Grid.ofRows
private theorem box5674_14_gram31_run40_eq : (box5674_14_gram31_run32.bind (run row5674Orientation.signs 8 0xa2b1ba91b261ba21b921b230b1302130321092b6)) = box5674_14_gram31_run40 := by decide +kernel

private def box5674_14_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram31_run40.bind (run row5674Orientation.signs 2 0xa2b1ba91))).map Grid.toRows)
private def box5674_14_gram31_run48 : Option (Grid 12) := box5674_14_gram31_run48Rows.map Grid.ofRows
private theorem box5674_14_gram31_run48_eq : (box5674_14_gram31_run40.bind (run row5674Orientation.signs 2 0xa2b1ba91)) = box5674_14_gram31_run48 := by decide +kernel

private theorem box5674_14_gram31_run : box5674_14_gram29_right.bind (run row5674Orientation.signs 50 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793769371936193906395a2b062b932b430) = box5674_14_gram31_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793769371936193906395a2b062b932b430 box5674_14_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 34 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793 box5674_14_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 26 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b396 box5674_14_gram31_run16_eq (run_from_eq row5674Orientation.signs 8 18 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932 box5674_14_gram31_run24_eq (run_from_eq row5674Orientation.signs 8 10 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3 box5674_14_gram31_run32_eq (run_from_eq row5674Orientation.signs 8 2 0xa2b1ba91b261ba21b921b230b1302130321092b6 box5674_14_gram31_run40_eq (box5674_14_gram31_run48_eq))))))

def box5674_14_gram31 : Tree 12 := .close 50 0xa2b1ba91b261ba21b921b230b1302130321092b621b6b396a295b18495b3a2b3a1b3b9a3b2a3ba93a1936173b043b162b062b932b2914091b430213053a995b8a397b3963296a295b184b074a2b3b2a3ba93b793769371936193906395a2b062b932b430
private theorem box5674_14_gram31_checked : box5674_14_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram31_run (by decide +kernel)

def box5674_14_gram29 : Tree 12 := .split 74 0x8194a2b3b2a3b062ba9174909870b396a295b1848074a2b3a1b3b2a3704395a2b162b932ba917490b430b396a295a2b3a1b3b2a3704395a2b162b062b932ba917490a295b184b430b3968194a2b3a1b3b2a3704395a2b162b062b932ba917490b184b2a3ba919870b4305320b396a29581948074704395a2b0625062b932a291804174909870a295a1b360938043439140919031 3 9 (-144215869073210) box5674_14_gram30 box5674_14_gram31
private theorem box5674_14_gram29_checked : box5674_14_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram29_run box5674_14_gram29_left_eq box5674_14_gram29_right_eq box5674_14_gram30_checked box5674_14_gram31_checked

private def box5674_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram28_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram32_run0 : Option (Grid 12) := box5674_14_gram32_run0Rows.map Grid.ofRows
private theorem box5674_14_gram32_run0_eq : (box5674_14_gram28_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram32_run0 := by decide +kernel

private theorem box5674_14_gram32_run : box5674_14_gram28_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram32_run0 :=
  box5674_14_gram32_run0_eq

def box5674_14_gram32 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram32_checked : box5674_14_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram32_run (by decide +kernel)

def box5674_14_gram28 : Tree 12 := .split 2 0xa193a397 1 9 (88076489134446) box5674_14_gram29 box5674_14_gram32
private theorem box5674_14_gram28_checked : box5674_14_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram28_run box5674_14_gram28_left_eq box5674_14_gram28_right_eq box5674_14_gram29_checked box5674_14_gram32_checked

private def box5674_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram27_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a29190314230a1b3a19391737163a06343914091a697a39776939173))).map Grid.toRows)
private def box5674_14_gram33_run0 : Option (Grid 12) := box5674_14_gram33_run0Rows.map Grid.ofRows
private theorem box5674_14_gram33_run0_eq : (box5674_14_gram27_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a29190314230a1b3a19391737163a06343914091a697a39776939173)) = box5674_14_gram33_run0 := by decide +kernel

private def box5674_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram33_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a29190314230a1b3a1939173))).map Grid.toRows)
private def box5674_14_gram33_run8 : Option (Grid 12) := box5674_14_gram33_run8Rows.map Grid.ofRows
private theorem box5674_14_gram33_run8_eq : (box5674_14_gram33_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a29190314230a1b3a1939173)) = box5674_14_gram33_run8 := by decide +kernel

private def box5674_14_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram33_run8.bind (run row5674Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5674_14_gram33_run16 : Option (Grid 12) := box5674_14_gram33_run16Rows.map Grid.ofRows
private theorem box5674_14_gram33_run16_eq : (box5674_14_gram33_run8.bind (run row5674Orientation.signs 3 0xa29595a2a295)) = box5674_14_gram33_run16 := by decide +kernel

private theorem box5674_14_gram33_run : box5674_14_gram27_right.bind (run row5674Orientation.signs 19 0xa29595a2a29595a2a295a29190314230a1b3a19391737163a06343914091a697a39776939173) = box5674_14_gram33_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xa29595a2a29595a2a295a29190314230a1b3a19391737163a06343914091a697a39776939173 box5674_14_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xa29595a2a29595a2a295a29190314230a1b3a1939173 box5674_14_gram33_run8_eq (box5674_14_gram33_run16_eq))

private def box5674_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram33_run16 0 0 3 9 (-144215869073210) false).map Grid.toRows)
private def box5674_14_gram33_left : Option (Grid 12) := box5674_14_gram33_leftRows.map Grid.ofRows
private theorem box5674_14_gram33_left_eq : splitChild? row5674Orientation.signs box5674_14_gram33_run16 0 0 3 9 (-144215869073210) false = box5674_14_gram33_left := by decide +kernel

private def box5674_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram33_run16 0 0 3 9 (-144215869073210) true).map Grid.toRows)
private def box5674_14_gram33_right : Option (Grid 12) := box5674_14_gram33_rightRows.map Grid.ofRows
private theorem box5674_14_gram33_right_eq : splitChild? row5674Orientation.signs box5674_14_gram33_run16 0 0 3 9 (-144215869073210) true = box5674_14_gram33_right := by decide +kernel

private def box5674_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram33_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram34_run0 : Option (Grid 12) := box5674_14_gram34_run0Rows.map Grid.ofRows
private theorem box5674_14_gram34_run0_eq : (box5674_14_gram33_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram34_run0 := by decide +kernel

private theorem box5674_14_gram34_run : box5674_14_gram33_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram34_run0 :=
  box5674_14_gram34_run0_eq

def box5674_14_gram34 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram34_checked : box5674_14_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram34_run (by decide +kernel)

private def box5674_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram33_right.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a6937693b293a1936193609391739063b932))).map Grid.toRows)
private def box5674_14_gram35_run0 : Option (Grid 12) := box5674_14_gram35_run0Rows.map Grid.ofRows
private theorem box5674_14_gram35_run0_eq : (box5674_14_gram33_right.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a6937693b293a1936193609391739063b932)) = box5674_14_gram35_run0 := by decide +kernel

private def box5674_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run0.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a693))).map Grid.toRows)
private def box5674_14_gram35_run8 : Option (Grid 12) := box5674_14_gram35_run8Rows.map Grid.ofRows
private theorem box5674_14_gram35_run8_eq : (box5674_14_gram35_run0.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a693)) = box5674_14_gram35_run8 := by decide +kernel

private def box5674_14_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run8.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a29142914091))).map Grid.toRows)
private def box5674_14_gram35_run16 : Option (Grid 12) := box5674_14_gram35_run16Rows.map Grid.ofRows
private theorem box5674_14_gram35_run16_eq : (box5674_14_gram35_run8.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a29142914091)) = box5674_14_gram35_run16 := by decide +kernel

private def box5674_14_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run16.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492))).map Grid.toRows)
private def box5674_14_gram35_run24 : Option (Grid 12) := box5674_14_gram35_run24Rows.map Grid.ofRows
private theorem box5674_14_gram35_run24_eq : (box5674_14_gram35_run16.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492)) = box5674_14_gram35_run24 := by decide +kernel

private def box5674_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run24.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3))).map Grid.toRows)
private def box5674_14_gram35_run32 : Option (Grid 12) := box5674_14_gram35_run32Rows.map Grid.ofRows
private theorem box5674_14_gram35_run32_eq : (box5674_14_gram35_run24.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3)) = box5674_14_gram35_run32 := by decide +kernel

private def box5674_14_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run32.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b430))).map Grid.toRows)
private def box5674_14_gram35_run40 : Option (Grid 12) := box5674_14_gram35_run40Rows.map Grid.ofRows
private theorem box5674_14_gram35_run40_eq : (box5674_14_gram35_run32.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b430)) = box5674_14_gram35_run40 := by decide +kernel

private def box5674_14_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run40.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492))).map Grid.toRows)
private def box5674_14_gram35_run48 : Option (Grid 12) := box5674_14_gram35_run48Rows.map Grid.ofRows
private theorem box5674_14_gram35_run48_eq : (box5674_14_gram35_run40.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492)) = box5674_14_gram35_run48 := by decide +kernel

private def box5674_14_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run48.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295))).map Grid.toRows)
private def box5674_14_gram35_run56 : Option (Grid 12) := box5674_14_gram35_run56Rows.map Grid.ofRows
private theorem box5674_14_gram35_run56_eq : (box5674_14_gram35_run48.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295)) = box5674_14_gram35_run56 := by decide +kernel

private def box5674_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run56.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062))).map Grid.toRows)
private def box5674_14_gram35_run64 : Option (Grid 12) := box5674_14_gram35_run64Rows.map Grid.ofRows
private theorem box5674_14_gram35_run64_eq : (box5674_14_gram35_run56.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062)) = box5674_14_gram35_run64 := by decide +kernel

private def box5674_14_gram35_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run64.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295))).map Grid.toRows)
private def box5674_14_gram35_run72 : Option (Grid 12) := box5674_14_gram35_run72Rows.map Grid.ofRows
private theorem box5674_14_gram35_run72_eq : (box5674_14_gram35_run64.bind (run row5674Orientation.signs 8 0x219442b34291b261b230b130213032103297b39672a5a295)) = box5674_14_gram35_run72 := by decide +kernel

private def box5674_14_gram35_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram35_run72.bind (run row5674Orientation.signs 4 0x219442b34291b261))).map Grid.toRows)
private def box5674_14_gram35_run80 : Option (Grid 12) := box5674_14_gram35_run80Rows.map Grid.ofRows
private theorem box5674_14_gram35_run80_eq : (box5674_14_gram35_run72.bind (run row5674Orientation.signs 4 0x219442b34291b261)) = box5674_14_gram35_run80 := by decide +kernel

private theorem box5674_14_gram35_run : box5674_14_gram33_right.bind (run row5674Orientation.signs 84 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a6937693b293a1936193609391739063b932) = box5674_14_gram35_run80 :=
  run_from_eq row5674Orientation.signs 8 76 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a6937693b293a1936193609391739063b932 box5674_14_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 68 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a693 box5674_14_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 60 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a29142914091 box5674_14_gram35_run16_eq (run_from_eq row5674Orientation.signs 8 52 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492 box5674_14_gram35_run24_eq (run_from_eq row5674Orientation.signs 8 44 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3 box5674_14_gram35_run32_eq (run_from_eq row5674Orientation.signs 8 36 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b430 box5674_14_gram35_run40_eq (run_from_eq row5674Orientation.signs 8 28 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492 box5674_14_gram35_run48_eq (run_from_eq row5674Orientation.signs 8 20 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295 box5674_14_gram35_run56_eq (run_from_eq row5674Orientation.signs 8 12 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062 box5674_14_gram35_run64_eq (run_from_eq row5674Orientation.signs 8 4 0x219442b34291b261b230b130213032103297b39672a5a295 box5674_14_gram35_run72_eq (box5674_14_gram35_run80_eq))))))))))

def box5674_14_gram35 : Tree 12 := .close 84 0x219442b34291b261b230b130213032103297b39672a5a295b194a2b3ba937293b243b04395a2b062b9327590b4302130321042b6b396a295a2b340b3ba93b0937093b24395a26492b062b9324391a291429140919031b4302130321042b6b396a295b074a1b3b2a3ba93b7936493a1939173716395a26492b162b0625062b9324391a291429140917490b4302130a397b0a6b3963296a6937693b293a1936193609391739063b932
private theorem box5674_14_gram35_checked : box5674_14_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram35_run (by decide +kernel)

def box5674_14_gram33 : Tree 12 := .split 19 0xa29595a2a29595a2a295a29190314230a1b3a19391737163a06343914091a697a39776939173 3 9 (-144215869073210) box5674_14_gram34 box5674_14_gram35
private theorem box5674_14_gram33_checked : box5674_14_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram33_run box5674_14_gram33_left_eq box5674_14_gram33_right_eq box5674_14_gram34_checked box5674_14_gram35_checked

def box5674_14_gram27 : Tree 12 := .split 11 0x3210b162b062429021303296b2937193906340919031 7 9 (-141622774436083) box5674_14_gram28 box5674_14_gram33
private theorem box5674_14_gram27_checked : box5674_14_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram27_run box5674_14_gram27_left_eq box5674_14_gram27_right_eq box5674_14_gram28_checked box5674_14_gram33_checked

def box5674_14_gram25 : Tree 12 := .split 0 0x0 3 9 (-158288782473775) box5674_14_gram26 box5674_14_gram27
theorem box5674_14_gram25_checked : box5674_14_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram25_run box5674_14_gram25_left_eq box5674_14_gram25_right_eq box5674_14_gram26_checked box5674_14_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
