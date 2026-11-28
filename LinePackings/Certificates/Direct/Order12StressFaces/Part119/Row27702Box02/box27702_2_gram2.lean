module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

/-! # Gram checks for row 27702 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_2_gram2_run0 : Option (Grid 12) := box27702_2_gram2_run0Rows.map Grid.ofRows
private theorem box27702_2_gram2_run0_eq : (box27702_2_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_2_gram2_run0 := by decide +kernel

private theorem box27702_2_gram2_run : box27702_2_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_2_gram2_run0 :=
  box27702_2_gram2_run0_eq

private def box27702_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram2_run0 0 0 1 11 (60403547907083) false).map Grid.toRows)
private def box27702_2_gram2_left : Option (Grid 12) := box27702_2_gram2_leftRows.map Grid.ofRows
private theorem box27702_2_gram2_left_eq : splitChild? row27702Orientation.signs box27702_2_gram2_run0 0 0 1 11 (60403547907083) false = box27702_2_gram2_left := by decide +kernel

private def box27702_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram2_run0 0 0 1 11 (60403547907083) true).map Grid.toRows)
private def box27702_2_gram2_right : Option (Grid 12) := box27702_2_gram2_rightRows.map Grid.ofRows
private theorem box27702_2_gram2_right_eq : splitChild? row27702Orientation.signs box27702_2_gram2_run0 0 0 1 11 (60403547907083) true = box27702_2_gram2_right := by decide +kernel

private theorem box27702_2_gram3_run : box27702_2_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_2_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_2_gram2_left

private def box27702_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram2_left 0 0 3 11 (-164235345501353) false).map Grid.toRows)
private def box27702_2_gram3_left : Option (Grid 12) := box27702_2_gram3_leftRows.map Grid.ofRows
private theorem box27702_2_gram3_left_eq : splitChild? row27702Orientation.signs box27702_2_gram2_left 0 0 3 11 (-164235345501353) false = box27702_2_gram3_left := by decide +kernel

private def box27702_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram2_left 0 0 3 11 (-164235345501353) true).map Grid.toRows)
private def box27702_2_gram3_right : Option (Grid 12) := box27702_2_gram3_rightRows.map Grid.ofRows
private theorem box27702_2_gram3_right_eq : splitChild? row27702Orientation.signs box27702_2_gram2_left 0 0 3 11 (-164235345501353) true = box27702_2_gram3_right := by decide +kernel

private def box27702_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram3_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653b0623210a6b365b3b031216053b861836083809185ba63b9a6b5b3a598b386b391b361b3a493ba8363b9a9b8a3b8b3a5ba839183a3b898b3ba83a3b8b3a8ba5343b1))).map Grid.toRows)
private def box27702_2_gram4_run0 : Option (Grid 12) := box27702_2_gram4_run0Rows.map Grid.ofRows
private theorem box27702_2_gram4_run0_eq : (box27702_2_gram3_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653b0623210a6b365b3b031216053b861836083809185ba63b9a6b5b3a598b386b391b361b3a493ba8363b9a9b8a3b8b3a5ba839183a3b898b3ba83a3b8b3a8ba5343b1)) = box27702_2_gram4_run0 := by decide +kernel

private def box27702_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram4_run0.bind (run row27702Orientation.signs 6 0xb062b24042a7a263a653b062))).map Grid.toRows)
private def box27702_2_gram4_run32 : Option (Grid 12) := box27702_2_gram4_run32Rows.map Grid.ofRows
private theorem box27702_2_gram4_run32_eq : (box27702_2_gram4_run0.bind (run row27702Orientation.signs 6 0xb062b24042a7a263a653b062)) = box27702_2_gram4_run32 := by decide +kernel

private theorem box27702_2_gram4_run : box27702_2_gram3_left.bind (run row27702Orientation.signs 38 0xb062b24042a7a263a653b0623210a6b365b3b031216053b861836083809185ba63b9a6b5b3a598b386b391b361b3a493ba8363b9a9b8a3b8b3a5ba839183a3b898b3ba83a3b8b3a8ba5343b1) = box27702_2_gram4_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xb062b24042a7a263a653b0623210a6b365b3b031216053b861836083809185ba63b9a6b5b3a598b386b391b361b3a493ba8363b9a9b8a3b8b3a5ba839183a3b898b3ba83a3b8b3a8ba5343b1 box27702_2_gram4_run0_eq (box27702_2_gram4_run32_eq)

def box27702_2_gram4 : Tree 12 := .close 38 0xb062b24042a7a263a653b0623210a6b365b3b031216053b861836083809185ba63b9a6b5b3a598b386b391b361b3a493ba8363b9a9b8a3b8b3a5ba839183a3b898b3ba83a3b8b3a8ba5343b1
private theorem box27702_2_gram4_checked : box27702_2_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram4_run (by decide +kernel)

private def box27702_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3))).map Grid.toRows)
private def box27702_2_gram5_run0 : Option (Grid 12) := box27702_2_gram5_run0Rows.map Grid.ofRows
private theorem box27702_2_gram5_run0_eq : (box27702_2_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3)) = box27702_2_gram5_run0 := by decide +kernel

private theorem box27702_2_gram5_run : box27702_2_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3) = box27702_2_gram5_run0 :=
  box27702_2_gram5_run0_eq

private def box27702_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram5_run0 0 0 1 11 (38078538915484) false).map Grid.toRows)
private def box27702_2_gram5_left : Option (Grid 12) := box27702_2_gram5_leftRows.map Grid.ofRows
private theorem box27702_2_gram5_left_eq : splitChild? row27702Orientation.signs box27702_2_gram5_run0 0 0 1 11 (38078538915484) false = box27702_2_gram5_left := by decide +kernel

private def box27702_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram5_run0 0 0 1 11 (38078538915484) true).map Grid.toRows)
private def box27702_2_gram5_right : Option (Grid 12) := box27702_2_gram5_rightRows.map Grid.ofRows
private theorem box27702_2_gram5_right_eq : splitChild? row27702Orientation.signs box27702_2_gram5_run0 0 0 1 11 (38078538915484) true = box27702_2_gram5_right := by decide +kernel

private def box27702_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram5_left.bind (run row27702Orientation.signs 1 0x91b8))).map Grid.toRows)
private def box27702_2_gram6_run0 : Option (Grid 12) := box27702_2_gram6_run0Rows.map Grid.ofRows
private theorem box27702_2_gram6_run0_eq : (box27702_2_gram5_left.bind (run row27702Orientation.signs 1 0x91b8)) = box27702_2_gram6_run0 := by decide +kernel

private theorem box27702_2_gram6_run : box27702_2_gram5_left.bind (run row27702Orientation.signs 1 0x91b8) = box27702_2_gram6_run0 :=
  box27702_2_gram6_run0_eq

private def box27702_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram6_run0 0 0 3 11 (-143904922822374) false).map Grid.toRows)
private def box27702_2_gram6_left : Option (Grid 12) := box27702_2_gram6_leftRows.map Grid.ofRows
private theorem box27702_2_gram6_left_eq : splitChild? row27702Orientation.signs box27702_2_gram6_run0 0 0 3 11 (-143904922822374) false = box27702_2_gram6_left := by decide +kernel

private def box27702_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram6_run0 0 0 3 11 (-143904922822374) true).map Grid.toRows)
private def box27702_2_gram6_right : Option (Grid 12) := box27702_2_gram6_rightRows.map Grid.ofRows
private theorem box27702_2_gram6_right_eq : splitChild? row27702Orientation.signs box27702_2_gram6_run0 0 0 3 11 (-143904922822374) true = box27702_2_gram6_right := by decide +kernel

private def box27702_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram6_left.bind (run row27702Orientation.signs 31 0xb062608380b1b062608380b1b062608380b1b062608380b1a6b3a9836183b083a65386b9a3b865b361b38093ba83986363b9a3b8a6b598b3ba83ba53b031))).map Grid.toRows)
private def box27702_2_gram7_run0 : Option (Grid 12) := box27702_2_gram7_run0Rows.map Grid.ofRows
private theorem box27702_2_gram7_run0_eq : (box27702_2_gram6_left.bind (run row27702Orientation.signs 31 0xb062608380b1b062608380b1b062608380b1b062608380b1a6b3a9836183b083a65386b9a3b865b361b38093ba83986363b9a3b8a6b598b3ba83ba53b031)) = box27702_2_gram7_run0 := by decide +kernel

private theorem box27702_2_gram7_run : box27702_2_gram6_left.bind (run row27702Orientation.signs 31 0xb062608380b1b062608380b1b062608380b1b062608380b1a6b3a9836183b083a65386b9a3b865b361b38093ba83986363b9a3b8a6b598b3ba83ba53b031) = box27702_2_gram7_run0 :=
  box27702_2_gram7_run0_eq

private def box27702_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram7_run0 0 0 1 11 (26916034419685) false).map Grid.toRows)
private def box27702_2_gram7_left : Option (Grid 12) := box27702_2_gram7_leftRows.map Grid.ofRows
private theorem box27702_2_gram7_left_eq : splitChild? row27702Orientation.signs box27702_2_gram7_run0 0 0 1 11 (26916034419685) false = box27702_2_gram7_left := by decide +kernel

private def box27702_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram7_run0 0 0 1 11 (26916034419685) true).map Grid.toRows)
private def box27702_2_gram7_right : Option (Grid 12) := box27702_2_gram7_rightRows.map Grid.ofRows
private theorem box27702_2_gram7_right_eq : splitChild? row27702Orientation.signs box27702_2_gram7_run0 0 0 1 11 (26916034419685) true = box27702_2_gram7_right := by decide +kernel

private def box27702_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram7_left.bind (run row27702Orientation.signs 20 0x42a7a493a26343b1a2b142b1b26121b03210a1b881936193b26121b0431061b991b340b1b03191b0))).map Grid.toRows)
private def box27702_2_gram8_run0 : Option (Grid 12) := box27702_2_gram8_run0Rows.map Grid.ofRows
private theorem box27702_2_gram8_run0_eq : (box27702_2_gram7_left.bind (run row27702Orientation.signs 20 0x42a7a493a26343b1a2b142b1b26121b03210a1b881936193b26121b0431061b991b340b1b03191b0)) = box27702_2_gram8_run0 := by decide +kernel

private theorem box27702_2_gram8_run : box27702_2_gram7_left.bind (run row27702Orientation.signs 20 0x42a7a493a26343b1a2b142b1b26121b03210a1b881936193b26121b0431061b991b340b1b03191b0) = box27702_2_gram8_run0 :=
  box27702_2_gram8_run0_eq

def box27702_2_gram8 : Tree 12 := .close 20 0x42a7a493a26343b1a2b142b1b26121b03210a1b881936193b26121b0431061b991b340b1b03191b0
private theorem box27702_2_gram8_checked : box27702_2_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram8_run (by decide +kernel)

private def box27702_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram7_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a26340b1b261b4904310321021b040b1b26121b0b4906193b26191b021b0b06261b3608343b180b1b031))).map Grid.toRows)
private def box27702_2_gram9_run0 : Option (Grid 12) := box27702_2_gram9_run0Rows.map Grid.ofRows
private theorem box27702_2_gram9_run0_eq : (box27702_2_gram7_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a26340b1b261b4904310321021b040b1b26121b0b4906193b26191b021b0b06261b3608343b180b1b031)) = box27702_2_gram9_run0 := by decide +kernel

private theorem box27702_2_gram9_run : box27702_2_gram7_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a26340b1b261b4904310321021b040b1b26121b0b4906193b26191b021b0b06261b3608343b180b1b031) = box27702_2_gram9_run0 :=
  box27702_2_gram9_run0_eq

def box27702_2_gram9 : Tree 12 := .close 24 0xb42042a7a493a26340b1b261b4904310321021b040b1b26121b0b4906193b26191b021b0b06261b3608343b180b1b031
private theorem box27702_2_gram9_checked : box27702_2_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram9_run (by decide +kernel)

def box27702_2_gram7 : Tree 12 := .split 31 0xb062608380b1b062608380b1b062608380b1b062608380b1a6b3a9836183b083a65386b9a3b865b361b38093ba83986363b9a3b8a6b598b3ba83ba53b031 1 11 (26916034419685) box27702_2_gram8 box27702_2_gram9
private theorem box27702_2_gram7_checked : box27702_2_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram7_run box27702_2_gram7_left_eq box27702_2_gram7_right_eq box27702_2_gram8_checked box27702_2_gram9_checked

private def box27702_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram6_right.bind (run row27702Orientation.signs 32 0x432121304320321032b942a792b6a28382b1b2612130321032b992b6b26381636132326121b0321061b36193b26121b063b961b9a4b391b361b3ba8343b140b1b031))).map Grid.toRows)
private def box27702_2_gram10_run0 : Option (Grid 12) := box27702_2_gram10_run0Rows.map Grid.ofRows
private theorem box27702_2_gram10_run0_eq : (box27702_2_gram6_right.bind (run row27702Orientation.signs 32 0x432121304320321032b942a792b6a28382b1b2612130321032b992b6b26381636132326121b0321061b36193b26121b063b961b9a4b391b361b3ba8343b140b1b031)) = box27702_2_gram10_run0 := by decide +kernel

private def box27702_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram10_run0.bind (run row27702Orientation.signs 1 0x4321))).map Grid.toRows)
private def box27702_2_gram10_run32 : Option (Grid 12) := box27702_2_gram10_run32Rows.map Grid.ofRows
private theorem box27702_2_gram10_run32_eq : (box27702_2_gram10_run0.bind (run row27702Orientation.signs 1 0x4321)) = box27702_2_gram10_run32 := by decide +kernel

private theorem box27702_2_gram10_run : box27702_2_gram6_right.bind (run row27702Orientation.signs 33 0x432121304320321032b942a792b6a28382b1b2612130321032b992b6b26381636132326121b0321061b36193b26121b063b961b9a4b391b361b3ba8343b140b1b031) = box27702_2_gram10_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x432121304320321032b942a792b6a28382b1b2612130321032b992b6b26381636132326121b0321061b36193b26121b063b961b9a4b391b361b3ba8343b140b1b031 box27702_2_gram10_run0_eq (box27702_2_gram10_run32_eq)

def box27702_2_gram10 : Tree 12 := .close 33 0x432121304320321032b942a792b6a28382b1b2612130321032b992b6b26381636132326121b0321061b36193b26121b063b961b9a4b391b361b3ba8343b140b1b031
private theorem box27702_2_gram10_checked : box27702_2_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram10_run (by decide +kernel)

def box27702_2_gram6 : Tree 12 := .split 1 0x91b8 3 11 (-143904922822374) box27702_2_gram7 box27702_2_gram10
private theorem box27702_2_gram6_checked : box27702_2_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram6_run box27702_2_gram6_left_eq box27702_2_gram6_right_eq box27702_2_gram7_checked box27702_2_gram10_checked

private theorem box27702_2_gram11_run : box27702_2_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_2_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_2_gram5_right

private def box27702_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram5_right 0 0 3 11 (-143904922822374) false).map Grid.toRows)
private def box27702_2_gram11_left : Option (Grid 12) := box27702_2_gram11_leftRows.map Grid.ofRows
private theorem box27702_2_gram11_left_eq : splitChild? row27702Orientation.signs box27702_2_gram5_right 0 0 3 11 (-143904922822374) false = box27702_2_gram11_left := by decide +kernel

private def box27702_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram5_right 0 0 3 11 (-143904922822374) true).map Grid.toRows)
private def box27702_2_gram11_right : Option (Grid 12) := box27702_2_gram11_rightRows.map Grid.ofRows
private theorem box27702_2_gram11_right_eq : splitChild? row27702Orientation.signs box27702_2_gram5_right 0 0 3 11 (-143904922822374) true = box27702_2_gram11_right := by decide +kernel

private def box27702_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram11_left.bind (run row27702Orientation.signs 30 0xb0625490608380b150b1b062608380b16183b06286b9a3b852b665b38193ba83a98360839863809186b963b9a3b8a6b598b391b361b3ba83ba53b031))).map Grid.toRows)
private def box27702_2_gram12_run0 : Option (Grid 12) := box27702_2_gram12_run0Rows.map Grid.ofRows
private theorem box27702_2_gram12_run0_eq : (box27702_2_gram11_left.bind (run row27702Orientation.signs 30 0xb0625490608380b150b1b062608380b16183b06286b9a3b852b665b38193ba83a98360839863809186b963b9a3b8a6b598b391b361b3ba83ba53b031)) = box27702_2_gram12_run0 := by decide +kernel

private theorem box27702_2_gram12_run : box27702_2_gram11_left.bind (run row27702Orientation.signs 30 0xb0625490608380b150b1b062608380b16183b06286b9a3b852b665b38193ba83a98360839863809186b963b9a3b8a6b598b391b361b3ba83ba53b031) = box27702_2_gram12_run0 :=
  box27702_2_gram12_run0_eq

private def box27702_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram12_run0 0 0 1 11 (49241043411283) false).map Grid.toRows)
private def box27702_2_gram12_left : Option (Grid 12) := box27702_2_gram12_leftRows.map Grid.ofRows
private theorem box27702_2_gram12_left_eq : splitChild? row27702Orientation.signs box27702_2_gram12_run0 0 0 1 11 (49241043411283) false = box27702_2_gram12_left := by decide +kernel

private def box27702_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram12_run0 0 0 1 11 (49241043411283) true).map Grid.toRows)
private def box27702_2_gram12_right : Option (Grid 12) := box27702_2_gram12_rightRows.map Grid.ofRows
private theorem box27702_2_gram12_right_eq : splitChild? row27702Orientation.signs box27702_2_gram12_run0 0 0 1 11 (49241043411283) true = box27702_2_gram12_right := by decide +kernel

private def box27702_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram12_left.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a953a65340b1b261534161b021b0b4903250908360b254b143b180b150b140b1b261b03152b021b0))).map Grid.toRows)
private def box27702_2_gram13_run0 : Option (Grid 12) := box27702_2_gram13_run0Rows.map Grid.ofRows
private theorem box27702_2_gram13_run0_eq : (box27702_2_gram12_left.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a953a65340b1b261534161b021b0b4903250908360b254b143b180b150b140b1b261b03152b021b0)) = box27702_2_gram13_run0 := by decide +kernel

private theorem box27702_2_gram13_run : box27702_2_gram12_left.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a953a65340b1b261534161b021b0b4903250908360b254b143b180b150b140b1b261b03152b021b0) = box27702_2_gram13_run0 :=
  box27702_2_gram13_run0_eq

def box27702_2_gram13 : Tree 12 := .close 24 0xb42042a7a493a263a953a65340b1b261534161b021b0b4903250908360b254b143b180b150b140b1b261b03152b021b0
private theorem box27702_2_gram13_checked : box27702_2_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram13_run (by decide +kernel)

private def box27702_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram12_right.bind (run row27702Orientation.signs 32 0xa96464a3a493a963a953a653a472a63265b164b1a2b142b1ba81a681b261534142b061b021b0b490b260321021b6a1b561b3905360b254b143b150b1b261b03121b0))).map Grid.toRows)
private def box27702_2_gram14_run0 : Option (Grid 12) := box27702_2_gram14_run0Rows.map Grid.ofRows
private theorem box27702_2_gram14_run0_eq : (box27702_2_gram12_right.bind (run row27702Orientation.signs 32 0xa96464a3a493a963a953a653a472a63265b164b1a2b142b1ba81a681b261534142b061b021b0b490b260321021b6a1b561b3905360b254b143b150b1b261b03121b0)) = box27702_2_gram14_run0 := by decide +kernel

private def box27702_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram14_run0.bind (run row27702Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27702_2_gram14_run32 : Option (Grid 12) := box27702_2_gram14_run32Rows.map Grid.ofRows
private theorem box27702_2_gram14_run32_eq : (box27702_2_gram14_run0.bind (run row27702Orientation.signs 1 0xa964)) = box27702_2_gram14_run32 := by decide +kernel

private theorem box27702_2_gram14_run : box27702_2_gram12_right.bind (run row27702Orientation.signs 33 0xa96464a3a493a963a953a653a472a63265b164b1a2b142b1ba81a681b261534142b061b021b0b490b260321021b6a1b561b3905360b254b143b150b1b261b03121b0) = box27702_2_gram14_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xa96464a3a493a963a953a653a472a63265b164b1a2b142b1ba81a681b261534142b061b021b0b490b260321021b6a1b561b3905360b254b143b150b1b261b03121b0 box27702_2_gram14_run0_eq (box27702_2_gram14_run32_eq)

def box27702_2_gram14 : Tree 12 := .close 33 0xa96464a3a493a963a953a653a472a63265b164b1a2b142b1ba81a681b261534142b061b021b0b490b260321021b6a1b561b3905360b254b143b150b1b261b03121b0
private theorem box27702_2_gram14_checked : box27702_2_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram14_run (by decide +kernel)

def box27702_2_gram12 : Tree 12 := .split 30 0xb0625490608380b150b1b062608380b16183b06286b9a3b852b665b38193ba83a98360839863809186b963b9a3b8a6b598b391b361b3ba83ba53b031 1 11 (49241043411283) box27702_2_gram13 box27702_2_gram14
private theorem box27702_2_gram12_checked : box27702_2_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram12_run box27702_2_gram12_left_eq box27702_2_gram12_right_eq box27702_2_gram13_checked box27702_2_gram14_checked

private def box27702_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram11_right.bind (run row27702Orientation.signs 10 0xb08386b365b3809363b9a6b598b365b361b3ba83))).map Grid.toRows)
private def box27702_2_gram15_run0 : Option (Grid 12) := box27702_2_gram15_run0Rows.map Grid.ofRows
private theorem box27702_2_gram15_run0_eq : (box27702_2_gram11_right.bind (run row27702Orientation.signs 10 0xb08386b365b3809363b9a6b598b365b361b3ba83)) = box27702_2_gram15_run0 := by decide +kernel

private theorem box27702_2_gram15_run : box27702_2_gram11_right.bind (run row27702Orientation.signs 10 0xb08386b365b3809363b9a6b598b365b361b3ba83) = box27702_2_gram15_run0 :=
  box27702_2_gram15_run0_eq

private def box27702_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram15_run0 0 0 1 11 (49241043411283) false).map Grid.toRows)
private def box27702_2_gram15_left : Option (Grid 12) := box27702_2_gram15_leftRows.map Grid.ofRows
private theorem box27702_2_gram15_left_eq : splitChild? row27702Orientation.signs box27702_2_gram15_run0 0 0 1 11 (49241043411283) false = box27702_2_gram15_left := by decide +kernel

private def box27702_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram15_run0 0 0 1 11 (49241043411283) true).map Grid.toRows)
private def box27702_2_gram15_right : Option (Grid 12) := box27702_2_gram15_rightRows.map Grid.ofRows
private theorem box27702_2_gram15_right_eq : splitChild? row27702Orientation.signs box27702_2_gram15_run0 0 0 1 11 (49241043411283) true = box27702_2_gram15_right := by decide +kernel

private def box27702_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram15_left.bind (run row27702Orientation.signs 25 0x42a7a263a653a25365b152b142b1b26152b021b032b992b661b36193b263b261321061b991b391b021b0a4b343b150b1b031))).map Grid.toRows)
private def box27702_2_gram16_run0 : Option (Grid 12) := box27702_2_gram16_run0Rows.map Grid.ofRows
private theorem box27702_2_gram16_run0_eq : (box27702_2_gram15_left.bind (run row27702Orientation.signs 25 0x42a7a263a653a25365b152b142b1b26152b021b032b992b661b36193b263b261321061b991b391b021b0a4b343b150b1b031)) = box27702_2_gram16_run0 := by decide +kernel

private theorem box27702_2_gram16_run : box27702_2_gram15_left.bind (run row27702Orientation.signs 25 0x42a7a263a653a25365b152b142b1b26152b021b032b992b661b36193b263b261321061b991b391b021b0a4b343b150b1b031) = box27702_2_gram16_run0 :=
  box27702_2_gram16_run0_eq

def box27702_2_gram16 : Tree 12 := .close 25 0x42a7a263a653a25365b152b142b1b26152b021b032b992b661b36193b263b261321061b991b391b021b0a4b343b150b1b031
private theorem box27702_2_gram16_checked : box27702_2_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram16_run (by decide +kernel)

private def box27702_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram15_right.bind (run row27702Orientation.signs 15 0xb062608380b1b062608380b15341b08354b18091549091b343b150b1b031))).map Grid.toRows)
private def box27702_2_gram17_run0 : Option (Grid 12) := box27702_2_gram17_run0Rows.map Grid.ofRows
private theorem box27702_2_gram17_run0_eq : (box27702_2_gram15_right.bind (run row27702Orientation.signs 15 0xb062608380b1b062608380b15341b08354b18091549091b343b150b1b031)) = box27702_2_gram17_run0 := by decide +kernel

private theorem box27702_2_gram17_run : box27702_2_gram15_right.bind (run row27702Orientation.signs 15 0xb062608380b1b062608380b15341b08354b18091549091b343b150b1b031) = box27702_2_gram17_run0 :=
  box27702_2_gram17_run0_eq

private def box27702_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram17_run0 0 0 3 11 (-133739711482884) false).map Grid.toRows)
private def box27702_2_gram17_left : Option (Grid 12) := box27702_2_gram17_leftRows.map Grid.ofRows
private theorem box27702_2_gram17_left_eq : splitChild? row27702Orientation.signs box27702_2_gram17_run0 0 0 3 11 (-133739711482884) false = box27702_2_gram17_left := by decide +kernel

private def box27702_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram17_run0 0 0 3 11 (-133739711482884) true).map Grid.toRows)
private def box27702_2_gram17_right : Option (Grid 12) := box27702_2_gram17_rightRows.map Grid.ofRows
private theorem box27702_2_gram17_right_eq : splitChild? row27702Orientation.signs box27702_2_gram17_run0 0 0 3 11 (-133739711482884) true = box27702_2_gram17_right := by decide +kernel

private def box27702_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram17_left.bind (run row27702Orientation.signs 20 0xb42042a7a263a653b062325052b665b3a493a983608352b086b963b9a3b898b3ba5380b150b1b031))).map Grid.toRows)
private def box27702_2_gram18_run0 : Option (Grid 12) := box27702_2_gram18_run0Rows.map Grid.ofRows
private theorem box27702_2_gram18_run0_eq : (box27702_2_gram17_left.bind (run row27702Orientation.signs 20 0xb42042a7a263a653b062325052b665b3a493a983608352b086b963b9a3b898b3ba5380b150b1b031)) = box27702_2_gram18_run0 := by decide +kernel

private theorem box27702_2_gram18_run : box27702_2_gram17_left.bind (run row27702Orientation.signs 20 0xb42042a7a263a653b062325052b665b3a493a983608352b086b963b9a3b898b3ba5380b150b1b031) = box27702_2_gram18_run0 :=
  box27702_2_gram18_run0_eq

def box27702_2_gram18 : Tree 12 := .close 20 0xb42042a7a263a653b062325052b665b3a493a983608352b086b963b9a3b898b3ba5380b150b1b031
private theorem box27702_2_gram18_checked : box27702_2_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram18_run (by decide +kernel)

private def box27702_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram17_right.bind (run row27702Orientation.signs 12 0x42a7a4b1a2b142b1b26121b0a1b561b565b3ba5353b1b031))).map Grid.toRows)
private def box27702_2_gram19_run0 : Option (Grid 12) := box27702_2_gram19_run0Rows.map Grid.ofRows
private theorem box27702_2_gram19_run0_eq : (box27702_2_gram17_right.bind (run row27702Orientation.signs 12 0x42a7a4b1a2b142b1b26121b0a1b561b565b3ba5353b1b031)) = box27702_2_gram19_run0 := by decide +kernel

private theorem box27702_2_gram19_run : box27702_2_gram17_right.bind (run row27702Orientation.signs 12 0x42a7a4b1a2b142b1b26121b0a1b561b565b3ba5353b1b031) = box27702_2_gram19_run0 :=
  box27702_2_gram19_run0_eq

def box27702_2_gram19 : Tree 12 := .close 12 0x42a7a4b1a2b142b1b26121b0a1b561b565b3ba5353b1b031
private theorem box27702_2_gram19_checked : box27702_2_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram19_run (by decide +kernel)

def box27702_2_gram17 : Tree 12 := .split 15 0xb062608380b1b062608380b15341b08354b18091549091b343b150b1b031 3 11 (-133739711482884) box27702_2_gram18 box27702_2_gram19
private theorem box27702_2_gram17_checked : box27702_2_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram17_run box27702_2_gram17_left_eq box27702_2_gram17_right_eq box27702_2_gram18_checked box27702_2_gram19_checked

def box27702_2_gram15 : Tree 12 := .split 10 0xb08386b365b3809363b9a6b598b365b361b3ba83 1 11 (49241043411283) box27702_2_gram16 box27702_2_gram17
private theorem box27702_2_gram15_checked : box27702_2_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram15_run box27702_2_gram15_left_eq box27702_2_gram15_right_eq box27702_2_gram16_checked box27702_2_gram17_checked

def box27702_2_gram11 : Tree 12 := .split 0 0x0 3 11 (-143904922822374) box27702_2_gram12 box27702_2_gram15
private theorem box27702_2_gram11_checked : box27702_2_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram11_run box27702_2_gram11_left_eq box27702_2_gram11_right_eq box27702_2_gram12_checked box27702_2_gram15_checked

def box27702_2_gram5 : Tree 12 := .split 7 0xb08382a38093986363b9a3b898b3 1 11 (38078538915484) box27702_2_gram6 box27702_2_gram11
private theorem box27702_2_gram5_checked : box27702_2_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram5_run box27702_2_gram5_left_eq box27702_2_gram5_right_eq box27702_2_gram6_checked box27702_2_gram11_checked

def box27702_2_gram3 : Tree 12 := .split 0 0x0 3 11 (-164235345501353) box27702_2_gram4 box27702_2_gram5
private theorem box27702_2_gram3_checked : box27702_2_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram3_run box27702_2_gram3_left_eq box27702_2_gram3_right_eq box27702_2_gram4_checked box27702_2_gram5_checked

private def box27702_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram2_right.bind (run row27702Orientation.signs 5 0x549043b150b1b041b031))).map Grid.toRows)
private def box27702_2_gram20_run0 : Option (Grid 12) := box27702_2_gram20_run0Rows.map Grid.ofRows
private theorem box27702_2_gram20_run0_eq : (box27702_2_gram2_right.bind (run row27702Orientation.signs 5 0x549043b150b1b041b031)) = box27702_2_gram20_run0 := by decide +kernel

private theorem box27702_2_gram20_run : box27702_2_gram2_right.bind (run row27702Orientation.signs 5 0x549043b150b1b041b031) = box27702_2_gram20_run0 :=
  box27702_2_gram20_run0_eq

private def box27702_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram20_run0 0 0 3 11 (-159642945789227) false).map Grid.toRows)
private def box27702_2_gram20_left : Option (Grid 12) := box27702_2_gram20_leftRows.map Grid.ofRows
private theorem box27702_2_gram20_left_eq : splitChild? row27702Orientation.signs box27702_2_gram20_run0 0 0 3 11 (-159642945789227) false = box27702_2_gram20_left := by decide +kernel

private def box27702_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram20_run0 0 0 3 11 (-159642945789227) true).map Grid.toRows)
private def box27702_2_gram20_right : Option (Grid 12) := box27702_2_gram20_rightRows.map Grid.ofRows
private theorem box27702_2_gram20_right_eq : splitChild? row27702Orientation.signs box27702_2_gram20_run0 0 0 3 11 (-159642945789227) true = box27702_2_gram20_right := by decide +kernel

private def box27702_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram20_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_2_gram21_run0 : Option (Grid 12) := box27702_2_gram21_run0Rows.map Grid.ofRows
private theorem box27702_2_gram21_run0_eq : (box27702_2_gram20_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_2_gram21_run0 := by decide +kernel

private theorem box27702_2_gram21_run : box27702_2_gram20_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_2_gram21_run0 :=
  box27702_2_gram21_run0_eq

def box27702_2_gram21 : Tree 12 := .close 1 0xb031
private theorem box27702_2_gram21_checked : box27702_2_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram21_run (by decide +kernel)

private def box27702_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram20_right.bind (run row27702Orientation.signs 7 0x8493986363b9a3b8a6b598b365b3))).map Grid.toRows)
private def box27702_2_gram22_run0 : Option (Grid 12) := box27702_2_gram22_run0Rows.map Grid.ofRows
private theorem box27702_2_gram22_run0_eq : (box27702_2_gram20_right.bind (run row27702Orientation.signs 7 0x8493986363b9a3b8a6b598b365b3)) = box27702_2_gram22_run0 := by decide +kernel

private theorem box27702_2_gram22_run : box27702_2_gram20_right.bind (run row27702Orientation.signs 7 0x8493986363b9a3b8a6b598b365b3) = box27702_2_gram22_run0 :=
  box27702_2_gram22_run0_eq

private def box27702_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram22_run0 0 0 1 11 (82728556898682) false).map Grid.toRows)
private def box27702_2_gram22_left : Option (Grid 12) := box27702_2_gram22_leftRows.map Grid.ofRows
private theorem box27702_2_gram22_left_eq : splitChild? row27702Orientation.signs box27702_2_gram22_run0 0 0 1 11 (82728556898682) false = box27702_2_gram22_left := by decide +kernel

private def box27702_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram22_run0 0 0 1 11 (82728556898682) true).map Grid.toRows)
private def box27702_2_gram22_right : Option (Grid 12) := box27702_2_gram22_rightRows.map Grid.ofRows
private theorem box27702_2_gram22_right_eq : splitChild? row27702Orientation.signs box27702_2_gram22_run0 0 0 1 11 (82728556898682) true = box27702_2_gram22_right := by decide +kernel

private def box27702_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_2_gram23_run0 : Option (Grid 12) := box27702_2_gram23_run0Rows.map Grid.ofRows
private theorem box27702_2_gram23_run0_eq : (box27702_2_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_2_gram23_run0 := by decide +kernel

private theorem box27702_2_gram23_run : box27702_2_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_2_gram23_run0 :=
  box27702_2_gram23_run0_eq

private def box27702_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram23_run0 0 0 3 11 (-141608722966311) false).map Grid.toRows)
private def box27702_2_gram23_left : Option (Grid 12) := box27702_2_gram23_leftRows.map Grid.ofRows
private theorem box27702_2_gram23_left_eq : splitChild? row27702Orientation.signs box27702_2_gram23_run0 0 0 3 11 (-141608722966311) false = box27702_2_gram23_left := by decide +kernel

private def box27702_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram23_run0 0 0 3 11 (-141608722966311) true).map Grid.toRows)
private def box27702_2_gram23_right : Option (Grid 12) := box27702_2_gram23_rightRows.map Grid.ofRows
private theorem box27702_2_gram23_right_eq : splitChild? row27702Orientation.signs box27702_2_gram23_run0 0 0 3 11 (-141608722966311) true = box27702_2_gram23_right := by decide +kernel

private def box27702_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram23_left.bind (run row27702Orientation.signs 21 0x20b992b6b296b09692b3b083908360839863b26380638091321086b963b921b698b391b361b360b2b031))).map Grid.toRows)
private def box27702_2_gram24_run0 : Option (Grid 12) := box27702_2_gram24_run0Rows.map Grid.ofRows
private theorem box27702_2_gram24_run0_eq : (box27702_2_gram23_left.bind (run row27702Orientation.signs 21 0x20b992b6b296b09692b3b083908360839863b26380638091321086b963b921b698b391b361b360b2b031)) = box27702_2_gram24_run0 := by decide +kernel

private theorem box27702_2_gram24_run : box27702_2_gram23_left.bind (run row27702Orientation.signs 21 0x20b992b6b296b09692b3b083908360839863b26380638091321086b963b921b698b391b361b360b2b031) = box27702_2_gram24_run0 :=
  box27702_2_gram24_run0_eq

def box27702_2_gram24 : Tree 12 := .close 21 0x20b992b6b296b09692b3b083908360839863b26380638091321086b963b921b698b391b361b360b2b031
private theorem box27702_2_gram24_checked : box27702_2_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram24_run (by decide +kernel)

private def box27702_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram23_right.bind (run row27702Orientation.signs 15 0x52b0b06250b16083809152b665b3849381939183618386b963b998b391b3))).map Grid.toRows)
private def box27702_2_gram25_run0 : Option (Grid 12) := box27702_2_gram25_run0Rows.map Grid.ofRows
private theorem box27702_2_gram25_run0_eq : (box27702_2_gram23_right.bind (run row27702Orientation.signs 15 0x52b0b06250b16083809152b665b3849381939183618386b963b998b391b3)) = box27702_2_gram25_run0 := by decide +kernel

private theorem box27702_2_gram25_run : box27702_2_gram23_right.bind (run row27702Orientation.signs 15 0x52b0b06250b16083809152b665b3849381939183618386b963b998b391b3) = box27702_2_gram25_run0 :=
  box27702_2_gram25_run0_eq

private def box27702_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram25_run0 0 0 1 11 (71566052402882) false).map Grid.toRows)
private def box27702_2_gram25_left : Option (Grid 12) := box27702_2_gram25_leftRows.map Grid.ofRows
private theorem box27702_2_gram25_left_eq : splitChild? row27702Orientation.signs box27702_2_gram25_run0 0 0 1 11 (71566052402882) false = box27702_2_gram25_left := by decide +kernel

private def box27702_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram25_run0 0 0 1 11 (71566052402882) true).map Grid.toRows)
private def box27702_2_gram25_right : Option (Grid 12) := box27702_2_gram25_rightRows.map Grid.ofRows
private theorem box27702_2_gram25_right_eq : splitChild? row27702Orientation.signs box27702_2_gram25_run0 0 0 1 11 (71566052402882) true = box27702_2_gram25_right := by decide +kernel

private def box27702_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram25_left.bind (run row27702Orientation.signs 13 0x52b0b0623210608380b121b0b0625341608354b180b150b1b031))).map Grid.toRows)
private def box27702_2_gram26_run0 : Option (Grid 12) := box27702_2_gram26_run0Rows.map Grid.ofRows
private theorem box27702_2_gram26_run0_eq : (box27702_2_gram25_left.bind (run row27702Orientation.signs 13 0x52b0b0623210608380b121b0b0625341608354b180b150b1b031)) = box27702_2_gram26_run0 := by decide +kernel

private theorem box27702_2_gram26_run : box27702_2_gram25_left.bind (run row27702Orientation.signs 13 0x52b0b0623210608380b121b0b0625341608354b180b150b1b031) = box27702_2_gram26_run0 :=
  box27702_2_gram26_run0_eq

private def box27702_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram26_run0 0 0 3 11 (-132591611554853) false).map Grid.toRows)
private def box27702_2_gram26_left : Option (Grid 12) := box27702_2_gram26_leftRows.map Grid.ofRows
private theorem box27702_2_gram26_left_eq : splitChild? row27702Orientation.signs box27702_2_gram26_run0 0 0 3 11 (-132591611554853) false = box27702_2_gram26_left := by decide +kernel

private def box27702_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram26_run0 0 0 3 11 (-132591611554853) true).map Grid.toRows)
private def box27702_2_gram26_right : Option (Grid 12) := box27702_2_gram26_rightRows.map Grid.ofRows
private theorem box27702_2_gram26_right_eq : splitChild? row27702Orientation.signs box27702_2_gram26_run0 0 0 3 11 (-132591611554853) true = box27702_2_gram26_right := by decide +kernel

private def box27702_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram26_left.bind (run row27702Orientation.signs 18 0x42a7a493a263a953a65395b042b0b490b2603250a9b8a3b865b39083ba5360b250b1b031))).map Grid.toRows)
private def box27702_2_gram27_run0 : Option (Grid 12) := box27702_2_gram27_run0Rows.map Grid.ofRows
private theorem box27702_2_gram27_run0_eq : (box27702_2_gram26_left.bind (run row27702Orientation.signs 18 0x42a7a493a263a953a65395b042b0b490b2603250a9b8a3b865b39083ba5360b250b1b031)) = box27702_2_gram27_run0 := by decide +kernel

private theorem box27702_2_gram27_run : box27702_2_gram26_left.bind (run row27702Orientation.signs 18 0x42a7a493a263a953a65395b042b0b490b2603250a9b8a3b865b39083ba5360b250b1b031) = box27702_2_gram27_run0 :=
  box27702_2_gram27_run0_eq

def box27702_2_gram27 : Tree 12 := .close 18 0x42a7a493a263a953a65395b042b0b490b2603250a9b8a3b865b39083ba5360b250b1b031
private theorem box27702_2_gram27_checked : box27702_2_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram27_run (by decide +kernel)

private def box27702_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram26_right.bind (run row27702Orientation.signs 17 0xb42042a7a263a653a253b062a4b852b665b384936083526386b963b998b365b3ba53))).map Grid.toRows)
private def box27702_2_gram28_run0 : Option (Grid 12) := box27702_2_gram28_run0Rows.map Grid.ofRows
private theorem box27702_2_gram28_run0_eq : (box27702_2_gram26_right.bind (run row27702Orientation.signs 17 0xb42042a7a263a653a253b062a4b852b665b384936083526386b963b998b365b3ba53)) = box27702_2_gram28_run0 := by decide +kernel

private theorem box27702_2_gram28_run : box27702_2_gram26_right.bind (run row27702Orientation.signs 17 0xb42042a7a263a653a253b062a4b852b665b384936083526386b963b998b365b3ba53) = box27702_2_gram28_run0 :=
  box27702_2_gram28_run0_eq

def box27702_2_gram28 : Tree 12 := .close 17 0xb42042a7a263a653a253b062a4b852b665b384936083526386b963b998b365b3ba53
private theorem box27702_2_gram28_checked : box27702_2_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram28_run (by decide +kernel)

def box27702_2_gram26 : Tree 12 := .split 13 0x52b0b0623210608380b121b0b0625341608354b180b150b1b031 3 11 (-132591611554853) box27702_2_gram27 box27702_2_gram28
private theorem box27702_2_gram26_checked : box27702_2_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram26_run box27702_2_gram26_left_eq box27702_2_gram26_right_eq box27702_2_gram27_checked box27702_2_gram28_checked

private def box27702_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram25_right.bind (run row27702Orientation.signs 32 0xb42142b021b02160b2406140b420642042a7a263a653a25360b23250a4b852b665b35263b06265b1ba81534152b042b0b4903250a1b561b39083608384b154b180b150b1b031))).map Grid.toRows)
private def box27702_2_gram29_run0 : Option (Grid 12) := box27702_2_gram29_run0Rows.map Grid.ofRows
private theorem box27702_2_gram29_run0_eq : (box27702_2_gram25_right.bind (run row27702Orientation.signs 32 0xb42142b021b02160b2406140b420642042a7a263a653a25360b23250a4b852b665b35263b06265b1ba81534152b042b0b4903250a1b561b39083608384b154b180b150b1b031)) = box27702_2_gram29_run0 := by decide +kernel

private def box27702_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram29_run0.bind (run row27702Orientation.signs 3 0xb42142b021b0))).map Grid.toRows)
private def box27702_2_gram29_run32 : Option (Grid 12) := box27702_2_gram29_run32Rows.map Grid.ofRows
private theorem box27702_2_gram29_run32_eq : (box27702_2_gram29_run0.bind (run row27702Orientation.signs 3 0xb42142b021b0)) = box27702_2_gram29_run32 := by decide +kernel

private theorem box27702_2_gram29_run : box27702_2_gram25_right.bind (run row27702Orientation.signs 35 0xb42142b021b02160b2406140b420642042a7a263a653a25360b23250a4b852b665b35263b06265b1ba81534152b042b0b4903250a1b561b39083608384b154b180b150b1b031) = box27702_2_gram29_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xb42142b021b02160b2406140b420642042a7a263a653a25360b23250a4b852b665b35263b06265b1ba81534152b042b0b4903250a1b561b39083608384b154b180b150b1b031 box27702_2_gram29_run0_eq (box27702_2_gram29_run32_eq)

def box27702_2_gram29 : Tree 12 := .close 35 0xb42142b021b02160b2406140b420642042a7a263a653a25360b23250a4b852b665b35263b06265b1ba81534152b042b0b4903250a1b561b39083608384b154b180b150b1b031
private theorem box27702_2_gram29_checked : box27702_2_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram29_run (by decide +kernel)

def box27702_2_gram25 : Tree 12 := .split 15 0x52b0b06250b16083809152b665b3849381939183618386b963b998b391b3 1 11 (71566052402882) box27702_2_gram26 box27702_2_gram29
private theorem box27702_2_gram25_checked : box27702_2_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram25_run box27702_2_gram25_left_eq box27702_2_gram25_right_eq box27702_2_gram26_checked box27702_2_gram29_checked

def box27702_2_gram23 : Tree 12 := .split 1 0xb031 3 11 (-141608722966311) box27702_2_gram24 box27702_2_gram25
private theorem box27702_2_gram23_checked : box27702_2_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram23_run box27702_2_gram23_left_eq box27702_2_gram23_right_eq box27702_2_gram24_checked box27702_2_gram25_checked

private def box27702_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram22_right.bind (run row27702Orientation.signs 28 0x42a7a253a2b1ba81534154b052b042b021b0b490b260a4b821b6a1b561b3b49384938193608384639143804360b243b150b140b1b041b031))).map Grid.toRows)
private def box27702_2_gram30_run0 : Option (Grid 12) := box27702_2_gram30_run0Rows.map Grid.ofRows
private theorem box27702_2_gram30_run0_eq : (box27702_2_gram22_right.bind (run row27702Orientation.signs 28 0x42a7a253a2b1ba81534154b052b042b021b0b490b260a4b821b6a1b561b3b49384938193608384639143804360b243b150b140b1b041b031)) = box27702_2_gram30_run0 := by decide +kernel

private theorem box27702_2_gram30_run : box27702_2_gram22_right.bind (run row27702Orientation.signs 28 0x42a7a253a2b1ba81534154b052b042b021b0b490b260a4b821b6a1b561b3b49384938193608384639143804360b243b150b140b1b041b031) = box27702_2_gram30_run0 :=
  box27702_2_gram30_run0_eq

def box27702_2_gram30 : Tree 12 := .close 28 0x42a7a253a2b1ba81534154b052b042b021b0b490b260a4b821b6a1b561b3b49384938193608384639143804360b243b150b140b1b041b031
private theorem box27702_2_gram30_checked : box27702_2_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram30_run (by decide +kernel)

def box27702_2_gram22 : Tree 12 := .split 7 0x8493986363b9a3b8a6b598b365b3 1 11 (82728556898682) box27702_2_gram23 box27702_2_gram30
private theorem box27702_2_gram22_checked : box27702_2_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram22_run box27702_2_gram22_left_eq box27702_2_gram22_right_eq box27702_2_gram23_checked box27702_2_gram30_checked

def box27702_2_gram20 : Tree 12 := .split 5 0x549043b150b1b041b031 3 11 (-159642945789227) box27702_2_gram21 box27702_2_gram22
private theorem box27702_2_gram20_checked : box27702_2_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram20_run box27702_2_gram20_left_eq box27702_2_gram20_right_eq box27702_2_gram21_checked box27702_2_gram22_checked

def box27702_2_gram2 : Tree 12 := .split 1 0xba53 1 11 (60403547907083) box27702_2_gram3 box27702_2_gram20
theorem box27702_2_gram2_checked : box27702_2_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram2_run box27702_2_gram2_left_eq box27702_2_gram2_right_eq box27702_2_gram3_checked box27702_2_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
