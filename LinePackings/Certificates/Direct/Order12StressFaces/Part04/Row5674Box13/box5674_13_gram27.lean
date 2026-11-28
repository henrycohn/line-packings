module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_13_gram27_run : box5674_13_gram7_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram7_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram7_right

private def box5674_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_right 0 0 3 9 (-158205802443895) false).map Grid.toRows)
private def box5674_13_gram27_left : Option (Grid 12) := box5674_13_gram27_leftRows.map Grid.ofRows
private theorem box5674_13_gram27_left_eq : splitChild? row5674Orientation.signs box5674_13_gram7_right 0 0 3 9 (-158205802443895) false = box5674_13_gram27_left := by decide +kernel

private def box5674_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_right 0 0 3 9 (-158205802443895) true).map Grid.toRows)
private def box5674_13_gram27_right : Option (Grid 12) := box5674_13_gram27_rightRows.map Grid.ofRows
private theorem box5674_13_gram27_right_eq : splitChild? row5674Orientation.signs box5674_13_gram7_right 0 0 3 9 (-158205802443895) true = box5674_13_gram27_right := by decide +kernel

private def box5674_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram27_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram28_run0 : Option (Grid 12) := box5674_13_gram28_run0Rows.map Grid.ofRows
private theorem box5674_13_gram28_run0_eq : (box5674_13_gram27_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram28_run0 := by decide +kernel

private theorem box5674_13_gram28_run : box5674_13_gram27_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram28_run0 :=
  box5674_13_gram28_run0_eq

def box5674_13_gram28 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram28_checked : box5674_13_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram28_run (by decide +kernel)

private def box5674_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram27_right.bind (run row5674Orientation.signs 8 0x3210b1322130b3963296b29372939063b932))).map Grid.toRows)
private def box5674_13_gram29_run0 : Option (Grid 12) := box5674_13_gram29_run0Rows.map Grid.ofRows
private theorem box5674_13_gram29_run0_eq : (box5674_13_gram27_right.bind (run row5674Orientation.signs 8 0x3210b1322130b3963296b29372939063b932)) = box5674_13_gram29_run0 := by decide +kernel

private def box5674_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram29_run0.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_13_gram29_run8 : Option (Grid 12) := box5674_13_gram29_run8Rows.map Grid.ofRows
private theorem box5674_13_gram29_run8_eq : (box5674_13_gram29_run0.bind (run row5674Orientation.signs 1 0x3210)) = box5674_13_gram29_run8 := by decide +kernel

private theorem box5674_13_gram29_run : box5674_13_gram27_right.bind (run row5674Orientation.signs 9 0x3210b1322130b3963296b29372939063b932) = box5674_13_gram29_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x3210b1322130b3963296b29372939063b932 box5674_13_gram29_run0_eq (box5674_13_gram29_run8_eq)

private def box5674_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram29_run8 0 0 7 9 (-140980850685607) false).map Grid.toRows)
private def box5674_13_gram29_left : Option (Grid 12) := box5674_13_gram29_leftRows.map Grid.ofRows
private theorem box5674_13_gram29_left_eq : splitChild? row5674Orientation.signs box5674_13_gram29_run8 0 0 7 9 (-140980850685607) false = box5674_13_gram29_left := by decide +kernel

private def box5674_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram29_run8 0 0 7 9 (-140980850685607) true).map Grid.toRows)
private def box5674_13_gram29_right : Option (Grid 12) := box5674_13_gram29_rightRows.map Grid.ofRows
private theorem box5674_13_gram29_right_eq : splitChild? row5674Orientation.signs box5674_13_gram29_run8 0 0 7 9 (-140980850685607) true = box5674_13_gram29_right := by decide +kernel

private def box5674_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram29_left.bind (run row5674Orientation.signs 5 0xa293a193a39782767693))).map Grid.toRows)
private def box5674_13_gram30_run0 : Option (Grid 12) := box5674_13_gram30_run0Rows.map Grid.ofRows
private theorem box5674_13_gram30_run0_eq : (box5674_13_gram29_left.bind (run row5674Orientation.signs 5 0xa293a193a39782767693)) = box5674_13_gram30_run0 := by decide +kernel

private theorem box5674_13_gram30_run : box5674_13_gram29_left.bind (run row5674Orientation.signs 5 0xa293a193a39782767693) = box5674_13_gram30_run0 :=
  box5674_13_gram30_run0_eq

private def box5674_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram30_run0 0 0 1 9 (88022744354535) false).map Grid.toRows)
private def box5674_13_gram30_left : Option (Grid 12) := box5674_13_gram30_leftRows.map Grid.ofRows
private theorem box5674_13_gram30_left_eq : splitChild? row5674Orientation.signs box5674_13_gram30_run0 0 0 1 9 (88022744354535) false = box5674_13_gram30_left := by decide +kernel

private def box5674_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram30_run0 0 0 1 9 (88022744354535) true).map Grid.toRows)
private def box5674_13_gram30_right : Option (Grid 12) := box5674_13_gram30_rightRows.map Grid.ofRows
private theorem box5674_13_gram30_right_eq : splitChild? row5674Orientation.signs box5674_13_gram30_run0 0 0 1 9 (88022744354535) true = box5674_13_gram30_right := by decide +kernel

private def box5674_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram30_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a280417490b396a2958043b932439140919031))).map Grid.toRows)
private def box5674_13_gram31_run0 : Option (Grid 12) := box5674_13_gram31_run0Rows.map Grid.ofRows
private theorem box5674_13_gram31_run0_eq : (box5674_13_gram30_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a280417490b396a2958043b932439140919031)) = box5674_13_gram31_run0 := by decide +kernel

private def box5674_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a28041))).map Grid.toRows)
private def box5674_13_gram31_run8 : Option (Grid 12) := box5674_13_gram31_run8Rows.map Grid.ofRows
private theorem box5674_13_gram31_run8_eq : (box5674_13_gram31_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a28041)) = box5674_13_gram31_run8 := by decide +kernel

private def box5674_13_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162))).map Grid.toRows)
private def box5674_13_gram31_run16 : Option (Grid 12) := box5674_13_gram31_run16Rows.map Grid.ofRows
private theorem box5674_13_gram31_run16_eq : (box5674_13_gram31_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162)) = box5674_13_gram31_run16 := by decide +kernel

private def box5674_13_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184))).map Grid.toRows)
private def box5674_13_gram31_run24 : Option (Grid 12) := box5674_13_gram31_run24Rows.map Grid.ofRows
private theorem box5674_13_gram31_run24_eq : (box5674_13_gram31_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184)) = box5674_13_gram31_run24 := by decide +kernel

private def box5674_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295))).map Grid.toRows)
private def box5674_13_gram31_run32 : Option (Grid 12) := box5674_13_gram31_run32Rows.map Grid.ofRows
private theorem box5674_13_gram31_run32_eq : (box5674_13_gram31_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295)) = box5674_13_gram31_run32 := by decide +kernel

private def box5674_13_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_13_gram31_run40 : Option (Grid 12) := box5674_13_gram31_run40Rows.map Grid.ofRows
private theorem box5674_13_gram31_run40_eq : (box5674_13_gram31_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a3)) = box5674_13_gram31_run40 := by decide +kernel

private def box5674_13_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run40.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932))).map Grid.toRows)
private def box5674_13_gram31_run48 : Option (Grid 12) := box5674_13_gram31_run48Rows.map Grid.ofRows
private theorem box5674_13_gram31_run48_eq : (box5674_13_gram31_run40.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932)) = box5674_13_gram31_run48 := by decide +kernel

private def box5674_13_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run48.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295))).map Grid.toRows)
private def box5674_13_gram31_run56 : Option (Grid 12) := box5674_13_gram31_run56Rows.map Grid.ofRows
private theorem box5674_13_gram31_run56_eq : (box5674_13_gram31_run48.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295)) = box5674_13_gram31_run56 := by decide +kernel

private def box5674_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run56.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3))).map Grid.toRows)
private def box5674_13_gram31_run64 : Option (Grid 12) := box5674_13_gram31_run64Rows.map Grid.ofRows
private theorem box5674_13_gram31_run64_eq : (box5674_13_gram31_run56.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3)) = box5674_13_gram31_run64 := by decide +kernel

private def box5674_13_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run64.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91))).map Grid.toRows)
private def box5674_13_gram31_run72 : Option (Grid 12) := box5674_13_gram31_run72Rows.map Grid.ofRows
private theorem box5674_13_gram31_run72_eq : (box5674_13_gram31_run64.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91)) = box5674_13_gram31_run72 := by decide +kernel

private def box5674_13_gram31_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run72.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396))).map Grid.toRows)
private def box5674_13_gram31_run80 : Option (Grid 12) := box5674_13_gram31_run80Rows.map Grid.ofRows
private theorem box5674_13_gram31_run80_eq : (box5674_13_gram31_run72.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2b062b932ba91b396)) = box5674_13_gram31_run80 := by decide +kernel

private def box5674_13_gram31_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_run80.bind (run row5674Orientation.signs 1 0xb396))).map Grid.toRows)
private def box5674_13_gram31_run88 : Option (Grid 12) := box5674_13_gram31_run88Rows.map Grid.ofRows
private theorem box5674_13_gram31_run88_eq : (box5674_13_gram31_run80.bind (run row5674Orientation.signs 1 0xb396)) = box5674_13_gram31_run88 := by decide +kernel

private theorem box5674_13_gram31_run : box5674_13_gram30_left.bind (run row5674Orientation.signs 89 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a280417490b396a2958043b932439140919031) = box5674_13_gram31_run88 :=
  run_from_eq row5674Orientation.signs 8 81 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a280417490b396a2958043b932439140919031 box5674_13_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 73 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a28041 box5674_13_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 65 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162 box5674_13_gram31_run16_eq (run_from_eq row5674Orientation.signs 8 57 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184 box5674_13_gram31_run24_eq (run_from_eq row5674Orientation.signs 8 49 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295 box5674_13_gram31_run32_eq (run_from_eq row5674Orientation.signs 8 41 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a3 box5674_13_gram31_run40_eq (run_from_eq row5674Orientation.signs 8 33 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932 box5674_13_gram31_run48_eq (run_from_eq row5674Orientation.signs 8 25 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295 box5674_13_gram31_run56_eq (run_from_eq row5674Orientation.signs 8 17 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3 box5674_13_gram31_run64_eq (run_from_eq row5674Orientation.signs 8 9 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91 box5674_13_gram31_run72_eq (run_from_eq row5674Orientation.signs 8 1 0xb396a295a2b3b2a395a2b062b932ba91b396 box5674_13_gram31_run80_eq (box5674_13_gram31_run88_eq)))))))))))

private def box5674_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram31_run88 0 0 3 9 (-144023851929840) false).map Grid.toRows)
private def box5674_13_gram31_left : Option (Grid 12) := box5674_13_gram31_leftRows.map Grid.ofRows
private theorem box5674_13_gram31_left_eq : splitChild? row5674Orientation.signs box5674_13_gram31_run88 0 0 3 9 (-144023851929840) false = box5674_13_gram31_left := by decide +kernel

private def box5674_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram31_run88 0 0 3 9 (-144023851929840) true).map Grid.toRows)
private def box5674_13_gram31_right : Option (Grid 12) := box5674_13_gram31_rightRows.map Grid.ofRows
private theorem box5674_13_gram31_right_eq : splitChild? row5674Orientation.signs box5674_13_gram31_run88 0 0 3 9 (-144023851929840) true = box5674_13_gram31_right := by decide +kernel

private def box5674_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram32_run0 : Option (Grid 12) := box5674_13_gram32_run0Rows.map Grid.ofRows
private theorem box5674_13_gram32_run0_eq : (box5674_13_gram31_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram32_run0 := by decide +kernel

private theorem box5674_13_gram32_run : box5674_13_gram31_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram32_run0 :=
  box5674_13_gram32_run0_eq

def box5674_13_gram32 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram32_checked : box5674_13_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram32_run (by decide +kernel)

private def box5674_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram31_right.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93b79376937193906395a2b062b932b430))).map Grid.toRows)
private def box5674_13_gram33_run0 : Option (Grid 12) := box5674_13_gram33_run0Rows.map Grid.ofRows
private theorem box5674_13_gram33_run0_eq : (box5674_13_gram31_right.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93b79376937193906395a2b062b932b430)) = box5674_13_gram33_run0 := by decide +kernel

private def box5674_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run0.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93))).map Grid.toRows)
private def box5674_13_gram33_run8 : Option (Grid 12) := box5674_13_gram33_run8Rows.map Grid.ofRows
private theorem box5674_13_gram33_run8_eq : (box5674_13_gram33_run0.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93)) = box5674_13_gram33_run8 := by decide +kernel

private def box5674_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run8.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8))).map Grid.toRows)
private def box5674_13_gram33_run16 : Option (Grid 12) := box5674_13_gram33_run16Rows.map Grid.ofRows
private theorem box5674_13_gram33_run16_eq : (box5674_13_gram33_run8.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8)) = box5674_13_gram33_run16 := by decide +kernel

private def box5674_13_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run16.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062))).map Grid.toRows)
private def box5674_13_gram33_run24 : Option (Grid 12) := box5674_13_gram33_run24Rows.map Grid.ofRows
private theorem box5674_13_gram33_run24_eq : (box5674_13_gram33_run16.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062)) = box5674_13_gram33_run24 := by decide +kernel

private def box5674_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run24.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3))).map Grid.toRows)
private def box5674_13_gram33_run32 : Option (Grid 12) := box5674_13_gram33_run32Rows.map Grid.ofRows
private theorem box5674_13_gram33_run32_eq : (box5674_13_gram33_run24.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3)) = box5674_13_gram33_run32 := by decide +kernel

private def box5674_13_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run32.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261))).map Grid.toRows)
private def box5674_13_gram33_run40 : Option (Grid 12) := box5674_13_gram33_run40Rows.map Grid.ofRows
private theorem box5674_13_gram33_run40_eq : (box5674_13_gram33_run32.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261)) = box5674_13_gram33_run40 := by decide +kernel

private def box5674_13_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram33_run40.bind (run row5674Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box5674_13_gram33_run48 : Option (Grid 12) := box5674_13_gram33_run48Rows.map Grid.ofRows
private theorem box5674_13_gram33_run48_eq : (box5674_13_gram33_run40.bind (run row5674Orientation.signs 1 0x10b3)) = box5674_13_gram33_run48 := by decide +kernel

private theorem box5674_13_gram33_run : box5674_13_gram31_right.bind (run row5674Orientation.signs 49 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93b79376937193906395a2b062b932b430) = box5674_13_gram33_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93b79376937193906395a2b062b932b430 box5674_13_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 33 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93 box5674_13_gram33_run8_eq (run_from_eq row5674Orientation.signs 8 25 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8 box5674_13_gram33_run16_eq (run_from_eq row5674Orientation.signs 8 17 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062 box5674_13_gram33_run24_eq (run_from_eq row5674Orientation.signs 8 9 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3 box5674_13_gram33_run32_eq (run_from_eq row5674Orientation.signs 8 1 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261 box5674_13_gram33_run40_eq (box5674_13_gram33_run48_eq))))))

def box5674_13_gram33 : Tree 12 := .close 49 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210b396a295b18495b3a2b3b9a3b2a3ba93a1936173b0438192b062b932829140919870b430213053a995b8a397b3963296a295b074a2b3b2a3ba93b79376937193906395a2b062b932b430
private theorem box5674_13_gram33_checked : box5674_13_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram33_run (by decide +kernel)

def box5674_13_gram31 : Tree 12 := .split 89 0xb396a295a2b3b2a395a2b062b932ba91b396a295b184a2b3a1b3b2a395a2b162ba91b430b062b932b396a295b184a2b3a1b3b2a395a2b162b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295b184a2b3a1b3b2a395a2b162b062b932ba91b430b396a295a2b3b2a395a2b162b062b932ba91b184a1b3b2a3b430b396a295819495a2b162b062b9329870a295b2a3ba9395a280417490b396a2958043b932439140919031 3 9 (-144023851929840) box5674_13_gram32 box5674_13_gram33
private theorem box5674_13_gram31_checked : box5674_13_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram31_run box5674_13_gram31_left_eq box5674_13_gram31_right_eq box5674_13_gram32_checked box5674_13_gram33_checked

private def box5674_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram30_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram34_run0 : Option (Grid 12) := box5674_13_gram34_run0Rows.map Grid.ofRows
private theorem box5674_13_gram34_run0_eq : (box5674_13_gram30_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram34_run0 := by decide +kernel

private theorem box5674_13_gram34_run : box5674_13_gram30_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram34_run0 :=
  box5674_13_gram34_run0_eq

def box5674_13_gram34 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram34_checked : box5674_13_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram34_run (by decide +kernel)

def box5674_13_gram30 : Tree 12 := .split 5 0xa293a193a39782767693 1 9 (88022744354535) box5674_13_gram31 box5674_13_gram34
private theorem box5674_13_gram30_checked : box5674_13_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram30_run box5674_13_gram30_left_eq box5674_13_gram30_right_eq box5674_13_gram31_checked box5674_13_gram34_checked

private def box5674_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram29_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a28041a29580434391a29140919031a1b3a19391737163a3977693))).map Grid.toRows)
private def box5674_13_gram35_run0 : Option (Grid 12) := box5674_13_gram35_run0Rows.map Grid.ofRows
private theorem box5674_13_gram35_run0_eq : (box5674_13_gram29_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a28041a29580434391a29140919031a1b3a19391737163a3977693)) = box5674_13_gram35_run0 := by decide +kernel

private def box5674_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram35_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a28041a29580434391a291))).map Grid.toRows)
private def box5674_13_gram35_run8 : Option (Grid 12) := box5674_13_gram35_run8Rows.map Grid.ofRows
private theorem box5674_13_gram35_run8_eq : (box5674_13_gram35_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a28041a29580434391a291)) = box5674_13_gram35_run8 := by decide +kernel

private def box5674_13_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram35_run8.bind (run row5674Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5674_13_gram35_run16 : Option (Grid 12) := box5674_13_gram35_run16Rows.map Grid.ofRows
private theorem box5674_13_gram35_run16_eq : (box5674_13_gram35_run8.bind (run row5674Orientation.signs 3 0xa29595a2a295)) = box5674_13_gram35_run16 := by decide +kernel

private theorem box5674_13_gram35_run : box5674_13_gram29_right.bind (run row5674Orientation.signs 19 0xa29595a2a29595a2a29595a28041a29580434391a29140919031a1b3a19391737163a3977693) = box5674_13_gram35_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xa29595a2a29595a2a29595a28041a29580434391a29140919031a1b3a19391737163a3977693 box5674_13_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xa29595a2a29595a2a29595a28041a29580434391a291 box5674_13_gram35_run8_eq (box5674_13_gram35_run16_eq))

private def box5674_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram35_run16 0 0 3 9 (-144023851929840) false).map Grid.toRows)
private def box5674_13_gram35_left : Option (Grid 12) := box5674_13_gram35_leftRows.map Grid.ofRows
private theorem box5674_13_gram35_left_eq : splitChild? row5674Orientation.signs box5674_13_gram35_run16 0 0 3 9 (-144023851929840) false = box5674_13_gram35_left := by decide +kernel

private def box5674_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram35_run16 0 0 3 9 (-144023851929840) true).map Grid.toRows)
private def box5674_13_gram35_right : Option (Grid 12) := box5674_13_gram35_rightRows.map Grid.ofRows
private theorem box5674_13_gram35_right_eq : splitChild? row5674Orientation.signs box5674_13_gram35_run16 0 0 3 9 (-144023851929840) true = box5674_13_gram35_right := by decide +kernel

private def box5674_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram35_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram36_run0 : Option (Grid 12) := box5674_13_gram36_run0Rows.map Grid.ofRows
private theorem box5674_13_gram36_run0_eq : (box5674_13_gram35_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram36_run0 := by decide +kernel

private theorem box5674_13_gram36_run : box5674_13_gram35_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram36_run0 :=
  box5674_13_gram36_run0_eq

def box5674_13_gram36 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram36_checked : box5674_13_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram36_run (by decide +kernel)

private def box5674_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram35_right.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b39632967693b293a1937193609391739063b932))).map Grid.toRows)
private def box5674_13_gram37_run0 : Option (Grid 12) := box5674_13_gram37_run0Rows.map Grid.ofRows
private theorem box5674_13_gram37_run0_eq : (box5674_13_gram35_right.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b39632967693b293a1937193609391739063b932)) = box5674_13_gram37_run0 := by decide +kernel

private def box5674_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run0.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b3963296))).map Grid.toRows)
private def box5674_13_gram37_run8 : Option (Grid 12) := box5674_13_gram37_run8Rows.map Grid.ofRows
private theorem box5674_13_gram37_run8_eq : (box5674_13_gram37_run0.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b3963296)) = box5674_13_gram37_run8 := by decide +kernel

private def box5674_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run8.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a291))).map Grid.toRows)
private def box5674_13_gram37_run16 : Option (Grid 12) := box5674_13_gram37_run16Rows.map Grid.ofRows
private theorem box5674_13_gram37_run16_eq : (box5674_13_gram37_run8.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a291)) = box5674_13_gram37_run16 := by decide +kernel

private def box5674_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run16.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163))).map Grid.toRows)
private def box5674_13_gram37_run24 : Option (Grid 12) := box5674_13_gram37_run24Rows.map Grid.ofRows
private theorem box5674_13_gram37_run24_eq : (box5674_13_gram37_run16.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163)) = box5674_13_gram37_run24 := by decide +kernel

private def box5674_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run24.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194))).map Grid.toRows)
private def box5674_13_gram37_run32 : Option (Grid 12) := box5674_13_gram37_run32Rows.map Grid.ofRows
private theorem box5674_13_gram37_run32_eq : (box5674_13_gram37_run24.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194)) = box5674_13_gram37_run32 := by decide +kernel

private def box5674_13_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run32.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a29140919031))).map Grid.toRows)
private def box5674_13_gram37_run40 : Option (Grid 12) := box5674_13_gram37_run40Rows.map Grid.ofRows
private theorem box5674_13_gram37_run40_eq : (box5674_13_gram37_run32.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a29140919031)) = box5674_13_gram37_run40 := by decide +kernel

private def box5674_13_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run40.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93))).map Grid.toRows)
private def box5674_13_gram37_run48 : Option (Grid 12) := box5674_13_gram37_run48Rows.map Grid.ofRows
private theorem box5674_13_gram37_run48_eq : (box5674_13_gram37_run40.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93)) = box5674_13_gram37_run48 := by decide +kernel

private def box5674_13_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run48.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b031))).map Grid.toRows)
private def box5674_13_gram37_run56 : Option (Grid 12) := box5674_13_gram37_run56Rows.map Grid.ofRows
private theorem box5674_13_gram37_run56_eq : (box5674_13_gram37_run48.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b031)) = box5674_13_gram37_run56 := by decide +kernel

private def box5674_13_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run56.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295))).map Grid.toRows)
private def box5674_13_gram37_run64 : Option (Grid 12) := box5674_13_gram37_run64Rows.map Grid.ofRows
private theorem box5674_13_gram37_run64_eq : (box5674_13_gram37_run56.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295)) = box5674_13_gram37_run64 := by decide +kernel

private def box5674_13_gram37_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run64.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b230))).map Grid.toRows)
private def box5674_13_gram37_run72 : Option (Grid 12) := box5674_13_gram37_run72Rows.map Grid.ofRows
private theorem box5674_13_gram37_run72_eq : (box5674_13_gram37_run64.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b230)) = box5674_13_gram37_run72 := by decide +kernel

private def box5674_13_gram37_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run72.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b793))).map Grid.toRows)
private def box5674_13_gram37_run80 : Option (Grid 12) := box5674_13_gram37_run80Rows.map Grid.ofRows
private theorem box5674_13_gram37_run80_eq : (box5674_13_gram37_run72.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b793)) = box5674_13_gram37_run80 := by decide +kernel

private def box5674_13_gram37_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram37_run80.bind (run row5674Orientation.signs 6 0xb721b230213032103297b2a5))).map Grid.toRows)
private def box5674_13_gram37_run88 : Option (Grid 12) := box5674_13_gram37_run88Rows.map Grid.ofRows
private theorem box5674_13_gram37_run88_eq : (box5674_13_gram37_run80.bind (run row5674Orientation.signs 6 0xb721b230213032103297b2a5)) = box5674_13_gram37_run88 := by decide +kernel

private theorem box5674_13_gram37_run : box5674_13_gram35_right.bind (run row5674Orientation.signs 94 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b39632967693b293a1937193609391739063b932) = box5674_13_gram37_run88 :=
  run_from_eq row5674Orientation.signs 8 86 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b39632967693b293a1937193609391739063b932 box5674_13_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 78 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b3963296 box5674_13_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 70 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a291 box5674_13_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 62 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163 box5674_13_gram37_run24_eq (run_from_eq row5674Orientation.signs 8 54 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194 box5674_13_gram37_run32_eq (run_from_eq row5674Orientation.signs 8 46 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a29140919031 box5674_13_gram37_run40_eq (run_from_eq row5674Orientation.signs 8 38 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93 box5674_13_gram37_run48_eq (run_from_eq row5674Orientation.signs 8 30 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b031 box5674_13_gram37_run56_eq (run_from_eq row5674Orientation.signs 8 22 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295 box5674_13_gram37_run64_eq (run_from_eq row5674Orientation.signs 8 14 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b230 box5674_13_gram37_run72_eq (run_from_eq row5674Orientation.signs 8 6 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b793 box5674_13_gram37_run80_eq (box5674_13_gram37_run88_eq)))))))))))

def box5674_13_gram37 : Tree 12 := .close 94 0xb721b230213032103297b2a592a572a5a295b19495b3a2b3b2a3b7937293b7a2b162ba32b9327590b430b23021305320321053a73297b39672a5a295a2b3ba937293b04395a2b062b932b0317590b396a295b184b074a2b3b2a3ba93b79395a2b162b9324391a291409190317490b43021303210b0a6b396a2958194a1b3b2a3ba93a693a193609391737163a06395a2b162b0625062b9324391a2914091903198702130a697a397b39632967693b293a1937193609391739063b932
private theorem box5674_13_gram37_checked : box5674_13_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram37_run (by decide +kernel)

def box5674_13_gram35 : Tree 12 := .split 19 0xa29595a2a29595a2a29595a28041a29580434391a29140919031a1b3a19391737163a3977693 3 9 (-144023851929840) box5674_13_gram36 box5674_13_gram37
private theorem box5674_13_gram35_checked : box5674_13_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram35_run box5674_13_gram35_left_eq box5674_13_gram35_right_eq box5674_13_gram36_checked box5674_13_gram37_checked

def box5674_13_gram29 : Tree 12 := .split 9 0x3210b1322130b3963296b29372939063b932 7 9 (-140980850685607) box5674_13_gram30 box5674_13_gram35
private theorem box5674_13_gram29_checked : box5674_13_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram29_run box5674_13_gram29_left_eq box5674_13_gram29_right_eq box5674_13_gram30_checked box5674_13_gram35_checked

def box5674_13_gram27 : Tree 12 := .split 0 0x0 3 9 (-158205802443895) box5674_13_gram28 box5674_13_gram29
theorem box5674_13_gram27_checked : box5674_13_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram27_run box5674_13_gram27_left_eq box5674_13_gram27_right_eq box5674_13_gram28_checked box5674_13_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
