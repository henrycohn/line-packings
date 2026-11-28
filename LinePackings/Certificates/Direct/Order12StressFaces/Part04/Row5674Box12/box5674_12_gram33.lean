module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_12_gram33_run : box5674_12_gram13_right.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram13_right :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram13_right

private def box5674_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_right 0 0 3 9 (-158124953284842) false).map Grid.toRows)
private def box5674_12_gram33_left : Option (Grid 12) := box5674_12_gram33_leftRows.map Grid.ofRows
private theorem box5674_12_gram33_left_eq : splitChild? row5674Orientation.signs box5674_12_gram13_right 0 0 3 9 (-158124953284842) false = box5674_12_gram33_left := by decide +kernel

private def box5674_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_right 0 0 3 9 (-158124953284842) true).map Grid.toRows)
private def box5674_12_gram33_right : Option (Grid 12) := box5674_12_gram33_rightRows.map Grid.ofRows
private theorem box5674_12_gram33_right_eq : splitChild? row5674Orientation.signs box5674_12_gram13_right 0 0 3 9 (-158124953284842) true = box5674_12_gram33_right := by decide +kernel

private def box5674_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram33_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram34_run0 : Option (Grid 12) := box5674_12_gram34_run0Rows.map Grid.ofRows
private theorem box5674_12_gram34_run0_eq : (box5674_12_gram33_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram34_run0 := by decide +kernel

private theorem box5674_12_gram34_run : box5674_12_gram33_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram34_run0 :=
  box5674_12_gram34_run0_eq

def box5674_12_gram34 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram34_checked : box5674_12_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram34_run (by decide +kernel)

private def box5674_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram33_right.bind (run row5674Orientation.signs 8 0x60323210b3967293b16221303296b2939063b932))).map Grid.toRows)
private def box5674_12_gram35_run0 : Option (Grid 12) := box5674_12_gram35_run0Rows.map Grid.ofRows
private theorem box5674_12_gram35_run0_eq : (box5674_12_gram33_right.bind (run row5674Orientation.signs 8 0x60323210b3967293b16221303296b2939063b932)) = box5674_12_gram35_run0 := by decide +kernel

private def box5674_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram35_run0.bind (run row5674Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5674_12_gram35_run8 : Option (Grid 12) := box5674_12_gram35_run8Rows.map Grid.ofRows
private theorem box5674_12_gram35_run8_eq : (box5674_12_gram35_run0.bind (run row5674Orientation.signs 2 0x60323210)) = box5674_12_gram35_run8 := by decide +kernel

private theorem box5674_12_gram35_run : box5674_12_gram33_right.bind (run row5674Orientation.signs 10 0x60323210b3967293b16221303296b2939063b932) = box5674_12_gram35_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x60323210b3967293b16221303296b2939063b932 box5674_12_gram35_run0_eq (box5674_12_gram35_run8_eq)

private def box5674_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram35_run8 0 0 7 9 (-140339654262072) false).map Grid.toRows)
private def box5674_12_gram35_left : Option (Grid 12) := box5674_12_gram35_leftRows.map Grid.ofRows
private theorem box5674_12_gram35_left_eq : splitChild? row5674Orientation.signs box5674_12_gram35_run8 0 0 7 9 (-140339654262072) false = box5674_12_gram35_left := by decide +kernel

private def box5674_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram35_run8 0 0 7 9 (-140339654262072) true).map Grid.toRows)
private def box5674_12_gram35_right : Option (Grid 12) := box5674_12_gram35_rightRows.map Grid.ofRows
private theorem box5674_12_gram35_right_eq : splitChild? row5674Orientation.signs box5674_12_gram35_run8 0 0 7 9 (-140339654262072) true = box5674_12_gram35_right := by decide +kernel

private def box5674_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram35_left.bind (run row5674Orientation.signs 4 0xa293a193a3978276))).map Grid.toRows)
private def box5674_12_gram36_run0 : Option (Grid 12) := box5674_12_gram36_run0Rows.map Grid.ofRows
private theorem box5674_12_gram36_run0_eq : (box5674_12_gram35_left.bind (run row5674Orientation.signs 4 0xa293a193a3978276)) = box5674_12_gram36_run0 := by decide +kernel

private theorem box5674_12_gram36_run : box5674_12_gram35_left.bind (run row5674Orientation.signs 4 0xa293a193a3978276) = box5674_12_gram36_run0 :=
  box5674_12_gram36_run0_eq

private def box5674_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram36_run0 0 0 1 9 (87969800286986) false).map Grid.toRows)
private def box5674_12_gram36_left : Option (Grid 12) := box5674_12_gram36_leftRows.map Grid.ofRows
private theorem box5674_12_gram36_left_eq : splitChild? row5674Orientation.signs box5674_12_gram36_run0 0 0 1 9 (87969800286986) false = box5674_12_gram36_left := by decide +kernel

private def box5674_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram36_run0 0 0 1 9 (87969800286986) true).map Grid.toRows)
private def box5674_12_gram36_right : Option (Grid 12) := box5674_12_gram36_rightRows.map Grid.ofRows
private theorem box5674_12_gram36_right_eq : splitChild? row5674Orientation.signs box5674_12_gram36_run0 0 0 1 9 (87969800286986) true = box5674_12_gram36_right := by decide +kernel

private def box5674_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram36_left.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295b2a3ba93804395a2b932439140919031))).map Grid.toRows)
private def box5674_12_gram37_run0 : Option (Grid 12) := box5674_12_gram37_run0Rows.map Grid.ofRows
private theorem box5674_12_gram37_run0_eq : (box5674_12_gram36_left.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295b2a3ba93804395a2b932439140919031)) = box5674_12_gram37_run0 := by decide +kernel

private def box5674_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_run0.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295))).map Grid.toRows)
private def box5674_12_gram37_run8 : Option (Grid 12) := box5674_12_gram37_run8Rows.map Grid.ofRows
private theorem box5674_12_gram37_run8_eq : (box5674_12_gram37_run0.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295)) = box5674_12_gram37_run8 := by decide +kernel

private def box5674_12_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_run8.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3))).map Grid.toRows)
private def box5674_12_gram37_run16 : Option (Grid 12) := box5674_12_gram37_run16Rows.map Grid.ofRows
private theorem box5674_12_gram37_run16_eq : (box5674_12_gram37_run8.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3)) = box5674_12_gram37_run16 := by decide +kernel

private def box5674_12_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_run16.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3))).map Grid.toRows)
private def box5674_12_gram37_run24 : Option (Grid 12) := box5674_12_gram37_run24Rows.map Grid.ofRows
private theorem box5674_12_gram37_run24_eq : (box5674_12_gram37_run16.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3)) = box5674_12_gram37_run24 := by decide +kernel

private def box5674_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_run24.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_12_gram37_run32 : Option (Grid 12) := box5674_12_gram37_run32Rows.map Grid.ofRows
private theorem box5674_12_gram37_run32_eq : (box5674_12_gram37_run24.bind (run row5674Orientation.signs 8 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a3)) = box5674_12_gram37_run32 := by decide +kernel

private def box5674_12_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_run32.bind (run row5674Orientation.signs 3 0xb062b396b2a3))).map Grid.toRows)
private def box5674_12_gram37_run40 : Option (Grid 12) := box5674_12_gram37_run40Rows.map Grid.ofRows
private theorem box5674_12_gram37_run40_eq : (box5674_12_gram37_run32.bind (run row5674Orientation.signs 3 0xb062b396b2a3)) = box5674_12_gram37_run40 := by decide +kernel

private theorem box5674_12_gram37_run : box5674_12_gram36_left.bind (run row5674Orientation.signs 43 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295b2a3ba93804395a2b932439140919031) = box5674_12_gram37_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295b2a3ba93804395a2b932439140919031 box5674_12_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 27 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295 box5674_12_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 19 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3 box5674_12_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 11 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3 box5674_12_gram37_run24_eq (run_from_eq row5674Orientation.signs 8 3 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a3 box5674_12_gram37_run32_eq (box5674_12_gram37_run40_eq)))))

private def box5674_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram37_run40 0 0 3 9 (-143832527827450) false).map Grid.toRows)
private def box5674_12_gram37_left : Option (Grid 12) := box5674_12_gram37_leftRows.map Grid.ofRows
private theorem box5674_12_gram37_left_eq : splitChild? row5674Orientation.signs box5674_12_gram37_run40 0 0 3 9 (-143832527827450) false = box5674_12_gram37_left := by decide +kernel

private def box5674_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram37_run40 0 0 3 9 (-143832527827450) true).map Grid.toRows)
private def box5674_12_gram37_right : Option (Grid 12) := box5674_12_gram37_rightRows.map Grid.ofRows
private theorem box5674_12_gram37_right_eq : splitChild? row5674Orientation.signs box5674_12_gram37_run40 0 0 3 9 (-143832527827450) true = box5674_12_gram37_right := by decide +kernel

private def box5674_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram38_run0 : Option (Grid 12) := box5674_12_gram38_run0Rows.map Grid.ofRows
private theorem box5674_12_gram38_run0_eq : (box5674_12_gram37_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram38_run0 := by decide +kernel

private theorem box5674_12_gram38_run : box5674_12_gram37_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram38_run0 :=
  box5674_12_gram38_run0_eq

def box5674_12_gram38 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram38_checked : box5674_12_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram38_run (by decide +kernel)

private def box5674_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram37_right.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074b2a3ba93b793769371939063b932b430))).map Grid.toRows)
private def box5674_12_gram39_run0 : Option (Grid 12) := box5674_12_gram39_run0Rows.map Grid.ofRows
private theorem box5674_12_gram39_run0_eq : (box5674_12_gram37_right.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074b2a3ba93b793769371939063b932b430)) = box5674_12_gram39_run0 := by decide +kernel

private def box5674_12_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram39_run0.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074))).map Grid.toRows)
private def box5674_12_gram39_run8 : Option (Grid 12) := box5674_12_gram39_run8Rows.map Grid.ofRows
private theorem box5674_12_gram39_run8_eq : (box5674_12_gram39_run0.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074)) = box5674_12_gram39_run8 := by decide +kernel

private def box5674_12_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram39_run8.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870))).map Grid.toRows)
private def box5674_12_gram39_run16 : Option (Grid 12) := box5674_12_gram39_run16Rows.map Grid.ofRows
private theorem box5674_12_gram39_run16_eq : (box5674_12_gram39_run8.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870)) = box5674_12_gram39_run16 := by decide +kernel

private def box5674_12_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram39_run16.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a193))).map Grid.toRows)
private def box5674_12_gram39_run24 : Option (Grid 12) := box5674_12_gram39_run24Rows.map Grid.ofRows
private theorem box5674_12_gram39_run24_eq : (box5674_12_gram39_run16.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a193)) = box5674_12_gram39_run24 := by decide +kernel

private def box5674_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram39_run24.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b1302130))).map Grid.toRows)
private def box5674_12_gram39_run32 : Option (Grid 12) := box5674_12_gram39_run32Rows.map Grid.ofRows
private theorem box5674_12_gram39_run32_eq : (box5674_12_gram39_run24.bind (run row5674Orientation.signs 8 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b1302130)) = box5674_12_gram39_run32 := by decide +kernel

private def box5674_12_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram39_run32.bind (run row5674Orientation.signs 3 0x10b3b1a3a3b2))).map Grid.toRows)
private def box5674_12_gram39_run40 : Option (Grid 12) := box5674_12_gram39_run40Rows.map Grid.ofRows
private theorem box5674_12_gram39_run40_eq : (box5674_12_gram39_run32.bind (run row5674Orientation.signs 3 0x10b3b1a3a3b2)) = box5674_12_gram39_run40 := by decide +kernel

private theorem box5674_12_gram39_run : box5674_12_gram37_right.bind (run row5674Orientation.signs 43 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074b2a3ba93b793769371939063b932b430) = box5674_12_gram39_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074b2a3ba93b793769371939063b932b430 box5674_12_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074 box5674_12_gram39_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870 box5674_12_gram39_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a193 box5674_12_gram39_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b1302130 box5674_12_gram39_run32_eq (box5674_12_gram39_run40_eq)))))

def box5674_12_gram39 : Tree 12 := .close 43 0x10b3b1a3a3b2a1b2b3a2b162b062ba32b261b13021303210a295b18495b3a2b3b2a3ba93a1936173b0438192b062b9328291b0319870b430213053a9a397b3963296b184b074b2a3ba93b793769371939063b932b430
private theorem box5674_12_gram39_checked : box5674_12_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram39_run (by decide +kernel)

def box5674_12_gram37 : Tree 12 := .split 43 0xb062b396b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932b430b396a2958194a2b3b2a395a2b062b9329870b396a295a2b3b2a3ba9395a2b93280417490b396a295b2a3ba93804395a2b932439140919031 3 9 (-143832527827450) box5674_12_gram38 box5674_12_gram39
private theorem box5674_12_gram37_checked : box5674_12_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram37_run box5674_12_gram37_left_eq box5674_12_gram37_right_eq box5674_12_gram38_checked box5674_12_gram39_checked

private def box5674_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram36_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram40_run0 : Option (Grid 12) := box5674_12_gram40_run0Rows.map Grid.ofRows
private theorem box5674_12_gram40_run0_eq : (box5674_12_gram36_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram40_run0 := by decide +kernel

private theorem box5674_12_gram40_run : box5674_12_gram36_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram40_run0 :=
  box5674_12_gram40_run0_eq

def box5674_12_gram40 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram40_checked : box5674_12_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram40_run (by decide +kernel)

def box5674_12_gram36 : Tree 12 := .split 4 0xa293a193a3978276 1 9 (87969800286986) box5674_12_gram37 box5674_12_gram40
private theorem box5674_12_gram36_checked : box5674_12_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram36_run box5674_12_gram36_left_eq box5674_12_gram36_right_eq box5674_12_gram37_checked box5674_12_gram40_checked

private def box5674_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram35_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a291a1b3a19391737163a39782767693))).map Grid.toRows)
private def box5674_12_gram41_run0 : Option (Grid 12) := box5674_12_gram41_run0Rows.map Grid.ofRows
private theorem box5674_12_gram41_run0_eq : (box5674_12_gram35_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a291a1b3a19391737163a39782767693)) = box5674_12_gram41_run0 := by decide +kernel

private def box5674_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram41_run0.bind (run row5674Orientation.signs 4 0xa29595a2a29595a2))).map Grid.toRows)
private def box5674_12_gram41_run8 : Option (Grid 12) := box5674_12_gram41_run8Rows.map Grid.ofRows
private theorem box5674_12_gram41_run8_eq : (box5674_12_gram41_run0.bind (run row5674Orientation.signs 4 0xa29595a2a29595a2)) = box5674_12_gram41_run8 := by decide +kernel

private theorem box5674_12_gram41_run : box5674_12_gram35_right.bind (run row5674Orientation.signs 12 0xa29595a2a29595a2a291a1b3a19391737163a39782767693) = box5674_12_gram41_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xa29595a2a29595a2a291a1b3a19391737163a39782767693 box5674_12_gram41_run0_eq (box5674_12_gram41_run8_eq)

private def box5674_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram41_run8 0 0 3 9 (-143832527827450) false).map Grid.toRows)
private def box5674_12_gram41_left : Option (Grid 12) := box5674_12_gram41_leftRows.map Grid.ofRows
private theorem box5674_12_gram41_left_eq : splitChild? row5674Orientation.signs box5674_12_gram41_run8 0 0 3 9 (-143832527827450) false = box5674_12_gram41_left := by decide +kernel

private def box5674_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram41_run8 0 0 3 9 (-143832527827450) true).map Grid.toRows)
private def box5674_12_gram41_right : Option (Grid 12) := box5674_12_gram41_rightRows.map Grid.ofRows
private theorem box5674_12_gram41_right_eq : splitChild? row5674Orientation.signs box5674_12_gram41_run8 0 0 3 9 (-143832527827450) true = box5674_12_gram41_right := by decide +kernel

private def box5674_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram41_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram42_run0 : Option (Grid 12) := box5674_12_gram42_run0Rows.map Grid.ofRows
private theorem box5674_12_gram42_run0_eq : (box5674_12_gram41_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram42_run0 := by decide +kernel

private theorem box5674_12_gram42_run : box5674_12_gram41_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram42_run0 :=
  box5674_12_gram42_run0_eq

def box5674_12_gram42 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram42_checked : box5674_12_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram42_run (by decide +kernel)

private def box5674_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram41_right.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130a397b39632967693b293a1939063b932))).map Grid.toRows)
private def box5674_12_gram43_run0 : Option (Grid 12) := box5674_12_gram43_run0Rows.map Grid.ofRows
private theorem box5674_12_gram43_run0_eq : (box5674_12_gram41_right.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130a397b39632967693b293a1939063b932)) = box5674_12_gram43_run0 := by decide +kernel

private def box5674_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run0.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130))).map Grid.toRows)
private def box5674_12_gram43_run8 : Option (Grid 12) := box5674_12_gram43_run8Rows.map Grid.ofRows
private theorem box5674_12_gram43_run8_eq : (box5674_12_gram43_run0.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130)) = box5674_12_gram43_run8 := by decide +kernel

private def box5674_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run8.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a1939173))).map Grid.toRows)
private def box5674_12_gram43_run16 : Option (Grid 12) := box5674_12_gram43_run16Rows.map Grid.ofRows
private theorem box5674_12_gram43_run16_eq : (box5674_12_gram43_run8.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a1939173)) = box5674_12_gram43_run16 := by decide +kernel

private def box5674_12_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run16.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210))).map Grid.toRows)
private def box5674_12_gram43_run24 : Option (Grid 12) := box5674_12_gram43_run24Rows.map Grid.ofRows
private theorem box5674_12_gram43_run24_eq : (box5674_12_gram43_run16.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210)) = box5674_12_gram43_run24 := by decide +kernel

private def box5674_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run24.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_12_gram43_run32 : Option (Grid 12) := box5674_12_gram43_run32Rows.map Grid.ofRows
private theorem box5674_12_gram43_run32_eq : (box5674_12_gram43_run24.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a2)) = box5674_12_gram43_run32 := by decide +kernel

private def box5674_12_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run32.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b93280417590))).map Grid.toRows)
private def box5674_12_gram43_run40 : Option (Grid 12) := box5674_12_gram43_run40Rows.map Grid.ofRows
private theorem box5674_12_gram43_run40_eq : (box5674_12_gram43_run32.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b93280417590)) = box5674_12_gram43_run40 := by decide +kernel

private def box5674_12_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run40.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3))).map Grid.toRows)
private def box5674_12_gram43_run48 : Option (Grid 12) := box5674_12_gram43_run48Rows.map Grid.ofRows
private theorem box5674_12_gram43_run48_eq : (box5674_12_gram43_run40.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3)) = box5674_12_gram43_run48 := by decide +kernel

private def box5674_12_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run48.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870))).map Grid.toRows)
private def box5674_12_gram43_run56 : Option (Grid 12) := box5674_12_gram43_run56Rows.map Grid.ofRows
private theorem box5674_12_gram43_run56_eq : (box5674_12_gram43_run48.bind (run row5674Orientation.signs 8 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870)) = box5674_12_gram43_run56 := by decide +kernel

private def box5674_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram43_run56.bind (run row5674Orientation.signs 5 0xba2121303297b2a592a5))).map Grid.toRows)
private def box5674_12_gram43_run64 : Option (Grid 12) := box5674_12_gram43_run64Rows.map Grid.ofRows
private theorem box5674_12_gram43_run64_eq : (box5674_12_gram43_run56.bind (run row5674Orientation.signs 5 0xba2121303297b2a592a5)) = box5674_12_gram43_run64 := by decide +kernel

private theorem box5674_12_gram43_run : box5674_12_gram41_right.bind (run row5674Orientation.signs 69 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130a397b39632967693b293a1939063b932) = box5674_12_gram43_run64 :=
  run_from_eq row5674Orientation.signs 8 61 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130a397b39632967693b293a1939063b932 box5674_12_gram43_run0_eq (run_from_eq row5674Orientation.signs 8 53 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130 box5674_12_gram43_run8_eq (run_from_eq row5674Orientation.signs 8 45 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a1939173 box5674_12_gram43_run16_eq (run_from_eq row5674Orientation.signs 8 37 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210 box5674_12_gram43_run24_eq (run_from_eq row5674Orientation.signs 8 29 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a2 box5674_12_gram43_run32_eq (run_from_eq row5674Orientation.signs 8 21 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b93280417590 box5674_12_gram43_run40_eq (run_from_eq row5674Orientation.signs 8 13 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3 box5674_12_gram43_run48_eq (run_from_eq row5674Orientation.signs 8 5 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870 box5674_12_gram43_run56_eq (box5674_12_gram43_run64_eq))))))))

def box5674_12_gram43 : Tree 12 := .close 69 0xba2121303297b2a592a572a5b184a2b3b2a38192ba3275909870b430213032103297b39672a5a295a2b3b2a3ba93729395a2b062b9328041759021303210b396a295a2b3b2a3ba9395a25062b9326032a2914091903121303210b396a295a1b3b2a3ba93a293a19391737163804395a2b162b9324391a2912130a397b39632967693b293a1939063b932
private theorem box5674_12_gram43_checked : box5674_12_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram43_run (by decide +kernel)

def box5674_12_gram41 : Tree 12 := .split 12 0xa29595a2a29595a2a291a1b3a19391737163a39782767693 3 9 (-143832527827450) box5674_12_gram42 box5674_12_gram43
private theorem box5674_12_gram41_checked : box5674_12_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram41_run box5674_12_gram41_left_eq box5674_12_gram41_right_eq box5674_12_gram42_checked box5674_12_gram43_checked

def box5674_12_gram35 : Tree 12 := .split 10 0x60323210b3967293b16221303296b2939063b932 7 9 (-140339654262072) box5674_12_gram36 box5674_12_gram41
private theorem box5674_12_gram35_checked : box5674_12_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram35_run box5674_12_gram35_left_eq box5674_12_gram35_right_eq box5674_12_gram36_checked box5674_12_gram41_checked

def box5674_12_gram33 : Tree 12 := .split 0 0x0 3 9 (-158124953284842) box5674_12_gram34 box5674_12_gram35
theorem box5674_12_gram33_checked : box5674_12_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram33_run box5674_12_gram33_left_eq box5674_12_gram33_right_eq box5674_12_gram34_checked box5674_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
