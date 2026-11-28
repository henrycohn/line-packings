module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram3_left.bind (run row5674Orientation.signs 1 0x98a7))).map Grid.toRows)
private def box5674_8_gram4_run0 : Option (Grid 12) := box5674_8_gram4_run0Rows.map Grid.ofRows
private theorem box5674_8_gram4_run0_eq : (box5674_8_gram3_left.bind (run row5674Orientation.signs 1 0x98a7)) = box5674_8_gram4_run0 := by decide +kernel

private theorem box5674_8_gram4_run : box5674_8_gram3_left.bind (run row5674Orientation.signs 1 0x98a7) = box5674_8_gram4_run0 :=
  box5674_8_gram4_run0_eq

private def box5674_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram4_run0 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5674_8_gram4_left : Option (Grid 12) := box5674_8_gram4_leftRows.map Grid.ofRows
private theorem box5674_8_gram4_left_eq : splitChild? row5674Orientation.signs box5674_8_gram4_run0 0 0 1 9 (64666156701617) false = box5674_8_gram4_left := by decide +kernel

private def box5674_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram4_run0 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5674_8_gram4_right : Option (Grid 12) := box5674_8_gram4_rightRows.map Grid.ofRows
private theorem box5674_8_gram4_right_eq : splitChild? row5674Orientation.signs box5674_8_gram4_run0 0 0 1 9 (64666156701617) true = box5674_8_gram4_right := by decide +kernel

private def box5674_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram4_left.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_8_gram5_run0 : Option (Grid 12) := box5674_8_gram5_run0Rows.map Grid.ofRows
private theorem box5674_8_gram5_run0_eq : (box5674_8_gram4_left.bind (run row5674Orientation.signs 1 0x8194)) = box5674_8_gram5_run0 := by decide +kernel

private theorem box5674_8_gram5_run : box5674_8_gram4_left.bind (run row5674Orientation.signs 1 0x8194) = box5674_8_gram5_run0 :=
  box5674_8_gram5_run0_eq

private def box5674_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram5_run0 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5674_8_gram5_left : Option (Grid 12) := box5674_8_gram5_leftRows.map Grid.ofRows
private theorem box5674_8_gram5_left_eq : splitChild? row5674Orientation.signs box5674_8_gram5_run0 0 0 3 9 (-167719813483758) false = box5674_8_gram5_left := by decide +kernel

private def box5674_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram5_run0 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5674_8_gram5_right : Option (Grid 12) := box5674_8_gram5_rightRows.map Grid.ofRows
private theorem box5674_8_gram5_right_eq : splitChild? row5674Orientation.signs box5674_8_gram5_run0 0 0 3 9 (-167719813483758) true = box5674_8_gram5_right := by decide +kernel

private def box5674_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_8_gram6_run0 : Option (Grid 12) := box5674_8_gram6_run0Rows.map Grid.ofRows
private theorem box5674_8_gram6_run0_eq : (box5674_8_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_8_gram6_run0 := by decide +kernel

private theorem box5674_8_gram6_run : box5674_8_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_8_gram6_run0 :=
  box5674_8_gram6_run0_eq

def box5674_8_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_8_gram6_checked : box5674_8_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram6_run (by decide +kernel)

private def box5674_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram5_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063))).map Grid.toRows)
private def box5674_8_gram7_run0 : Option (Grid 12) := box5674_8_gram7_run0Rows.map Grid.ofRows
private theorem box5674_8_gram7_run0_eq : (box5674_8_gram5_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063)) = box5674_8_gram7_run0 := by decide +kernel

private theorem box5674_8_gram7_run : box5674_8_gram5_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063) = box5674_8_gram7_run0 :=
  box5674_8_gram7_run0_eq

private def box5674_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram7_run0 0 0 7 9 (-184002584813056) false).map Grid.toRows)
private def box5674_8_gram7_left : Option (Grid 12) := box5674_8_gram7_leftRows.map Grid.ofRows
private theorem box5674_8_gram7_left_eq : splitChild? row5674Orientation.signs box5674_8_gram7_run0 0 0 7 9 (-184002584813056) false = box5674_8_gram7_left := by decide +kernel

private def box5674_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram7_run0 0 0 7 9 (-184002584813056) true).map Grid.toRows)
private def box5674_8_gram7_right : Option (Grid 12) := box5674_8_gram7_rightRows.map Grid.ofRows
private theorem box5674_8_gram7_right_eq : splitChild? row5674Orientation.signs box5674_8_gram7_run0 0 0 7 9 (-184002584813056) true = box5674_8_gram7_right := by decide +kernel

private def box5674_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_8_gram8_run0 : Option (Grid 12) := box5674_8_gram8_run0Rows.map Grid.ofRows
private theorem box5674_8_gram8_run0_eq : (box5674_8_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_8_gram8_run0 := by decide +kernel

private theorem box5674_8_gram8_run : box5674_8_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_8_gram8_run0 :=
  box5674_8_gram8_run0_eq

def box5674_8_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_8_gram8_checked : box5674_8_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram8_run (by decide +kernel)

private def box5674_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram7_right.bind (run row5674Orientation.signs 8 0xa295b184a693a19395b8b498a397829776937293))).map Grid.toRows)
private def box5674_8_gram9_run0 : Option (Grid 12) := box5674_8_gram9_run0Rows.map Grid.ofRows
private theorem box5674_8_gram9_run0_eq : (box5674_8_gram7_right.bind (run row5674Orientation.signs 8 0xa295b184a693a19395b8b498a397829776937293)) = box5674_8_gram9_run0 := by decide +kernel

private def box5674_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram9_run0.bind (run row5674Orientation.signs 2 0xa295b184))).map Grid.toRows)
private def box5674_8_gram9_run8 : Option (Grid 12) := box5674_8_gram9_run8Rows.map Grid.ofRows
private theorem box5674_8_gram9_run8_eq : (box5674_8_gram9_run0.bind (run row5674Orientation.signs 2 0xa295b184)) = box5674_8_gram9_run8 := by decide +kernel

private theorem box5674_8_gram9_run : box5674_8_gram7_right.bind (run row5674Orientation.signs 10 0xa295b184a693a19395b8b498a397829776937293) = box5674_8_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa295b184a693a19395b8b498a397829776937293 box5674_8_gram9_run0_eq (box5674_8_gram9_run8_eq)

private def box5674_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram9_run8 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5674_8_gram9_left : Option (Grid 12) := box5674_8_gram9_leftRows.map Grid.ofRows
private theorem box5674_8_gram9_left_eq : splitChild? row5674Orientation.signs box5674_8_gram9_run8 0 0 1 9 (43448595549854) false = box5674_8_gram9_left := by decide +kernel

private def box5674_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram9_run8 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5674_8_gram9_right : Option (Grid 12) := box5674_8_gram9_rightRows.map Grid.ofRows
private theorem box5674_8_gram9_right_eq : splitChild? row5674Orientation.signs box5674_8_gram9_run8 0 0 1 9 (43448595549854) true = box5674_8_gram9_right := by decide +kernel

private def box5674_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram9_left.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396a17681947194b9328691b29140919261))).map Grid.toRows)
private def box5674_8_gram10_run0 : Option (Grid 12) := box5674_8_gram10_run0Rows.map Grid.ofRows
private theorem box5674_8_gram10_run0_eq : (box5674_8_gram9_left.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396a17681947194b9328691b29140919261)) = box5674_8_gram10_run0 := by decide +kernel

private def box5674_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run0.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396))).map Grid.toRows)
private def box5674_8_gram10_run8 : Option (Grid 12) := box5674_8_gram10_run8Rows.map Grid.ofRows
private theorem box5674_8_gram10_run8_eq : (box5674_8_gram10_run0.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396)) = box5674_8_gram10_run8 := by decide +kernel

private def box5674_8_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run8.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a173))).map Grid.toRows)
private def box5674_8_gram10_run16 : Option (Grid 12) := box5674_8_gram10_run16Rows.map Grid.ofRows
private theorem box5674_8_gram10_run16_eq : (box5674_8_gram10_run8.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a173)) = box5674_8_gram10_run16 := by decide +kernel

private def box5674_8_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run16.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691))).map Grid.toRows)
private def box5674_8_gram10_run24 : Option (Grid 12) := box5674_8_gram10_run24Rows.map Grid.ofRows
private theorem box5674_8_gram10_run24_eq : (box5674_8_gram10_run16.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691)) = box5674_8_gram10_run24 := by decide +kernel

private def box5674_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run24.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b06286918091))).map Grid.toRows)
private def box5674_8_gram10_run32 : Option (Grid 12) := box5674_8_gram10_run32Rows.map Grid.ofRows
private theorem box5674_8_gram10_run32_eq : (box5674_8_gram10_run24.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b06286918091)) = box5674_8_gram10_run32 := by decide +kernel

private def box5674_8_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run32.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6))).map Grid.toRows)
private def box5674_8_gram10_run40 : Option (Grid 12) := box5674_8_gram10_run40Rows.map Grid.ofRows
private theorem box5674_8_gram10_run40_eq : (box5674_8_gram10_run32.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6)) = box5674_8_gram10_run40 := by decide +kernel

private def box5674_8_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run40.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b062))).map Grid.toRows)
private def box5674_8_gram10_run48 : Option (Grid 12) := box5674_8_gram10_run48Rows.map Grid.ofRows
private theorem box5674_8_gram10_run48_eq : (box5674_8_gram10_run40.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b062)) = box5674_8_gram10_run48 := by decide +kernel

private def box5674_8_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run48.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198))).map Grid.toRows)
private def box5674_8_gram10_run56 : Option (Grid 12) := box5674_8_gram10_run56Rows.map Grid.ofRows
private theorem box5674_8_gram10_run56_eq : (box5674_8_gram10_run48.bind (run row5674Orientation.signs 8 0xb961b9212190b1309120b310921090b8b1982198)) = box5674_8_gram10_run56 := by decide +kernel

private def box5674_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram10_run56.bind (run row5674Orientation.signs 2 0xb961b921))).map Grid.toRows)
private def box5674_8_gram10_run64 : Option (Grid 12) := box5674_8_gram10_run64Rows.map Grid.ofRows
private theorem box5674_8_gram10_run64_eq : (box5674_8_gram10_run56.bind (run row5674Orientation.signs 2 0xb961b921)) = box5674_8_gram10_run64 := by decide +kernel

private theorem box5674_8_gram10_run : box5674_8_gram9_left.bind (run row5674Orientation.signs 66 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396a17681947194b9328691b29140919261) = box5674_8_gram10_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396a17681947194b9328691b29140919261 box5674_8_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 50 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396 box5674_8_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 42 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a173 box5674_8_gram10_run16_eq (run_from_eq row5674Orientation.signs 8 34 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691 box5674_8_gram10_run24_eq (run_from_eq row5674Orientation.signs 8 26 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b06286918091 box5674_8_gram10_run32_eq (run_from_eq row5674Orientation.signs 8 18 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6 box5674_8_gram10_run40_eq (run_from_eq row5674Orientation.signs 8 10 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b062 box5674_8_gram10_run48_eq (run_from_eq row5674Orientation.signs 8 2 0xb961b9212190b1309120b310921090b8b1982198 box5674_8_gram10_run56_eq (box5674_8_gram10_run64_eq))))))))

def box5674_8_gram10 : Tree 12 := .close 66 0xb961b9212190b1309120b310921090b8b1982198b09892b682b6b39681948092b982b0628691b29182918091b961b980987082b6b9868194b1848092b162b062869180919870b49882b68194b2a3ba93b9328691a2918091987081949874b2a3ba93a17380927491a29182918091804182b6b396a17681947194b9328691b29140919261
private theorem box5674_8_gram10_checked : box5674_8_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram10_run (by decide +kernel)

private def box5674_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram9_right.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8a1b3b2a3ba93a193b162b9324391b291))).map Grid.toRows)
private def box5674_8_gram11_run0 : Option (Grid 12) := box5674_8_gram11_run0Rows.map Grid.ofRows
private theorem box5674_8_gram11_run0_eq : (box5674_8_gram9_right.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8a1b3b2a3ba93a193b162b9324391b291)) = box5674_8_gram11_run0 := by decide +kernel

private def box5674_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run0.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8))).map Grid.toRows)
private def box5674_8_gram11_run8 : Option (Grid 12) := box5674_8_gram11_run8Rows.map Grid.ofRows
private theorem box5674_8_gram11_run8_eq : (box5674_8_gram11_run0.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8)) = box5674_8_gram11_run8 := by decide +kernel

private def box5674_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run8.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396))).map Grid.toRows)
private def box5674_8_gram11_run16 : Option (Grid 12) := box5674_8_gram11_run16Rows.map Grid.ofRows
private theorem box5674_8_gram11_run16_eq : (box5674_8_gram11_run8.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396)) = box5674_8_gram11_run16 := by decide +kernel

private def box5674_8_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run16.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3))).map Grid.toRows)
private def box5674_8_gram11_run24 : Option (Grid 12) := box5674_8_gram11_run24Rows.map Grid.ofRows
private theorem box5674_8_gram11_run24_eq : (box5674_8_gram11_run16.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3)) = box5674_8_gram11_run24 := by decide +kernel

private def box5674_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run24.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3))).map Grid.toRows)
private def box5674_8_gram11_run32 : Option (Grid 12) := box5674_8_gram11_run32Rows.map Grid.ofRows
private theorem box5674_8_gram11_run32_eq : (box5674_8_gram11_run24.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3)) = box5674_8_gram11_run32 := by decide +kernel

private def box5674_8_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run32.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062))).map Grid.toRows)
private def box5674_8_gram11_run40 : Option (Grid 12) := box5674_8_gram11_run40Rows.map Grid.ofRows
private theorem box5674_8_gram11_run40_eq : (box5674_8_gram11_run32.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062)) = box5674_8_gram11_run40 := by decide +kernel

private def box5674_8_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run40.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295))).map Grid.toRows)
private def box5674_8_gram11_run48 : Option (Grid 12) := box5674_8_gram11_run48Rows.map Grid.ofRows
private theorem box5674_8_gram11_run48_eq : (box5674_8_gram11_run40.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295)) = box5674_8_gram11_run48 := by decide +kernel

private def box5674_8_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run48.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b793))).map Grid.toRows)
private def box5674_8_gram11_run56 : Option (Grid 12) := box5674_8_gram11_run56Rows.map Grid.ofRows
private theorem box5674_8_gram11_run56_eq : (box5674_8_gram11_run48.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b793)) = box5674_8_gram11_run56 := by decide +kernel

private def box5674_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run56.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91))).map Grid.toRows)
private def box5674_8_gram11_run64 : Option (Grid 12) := box5674_8_gram11_run64Rows.map Grid.ofRows
private theorem box5674_8_gram11_run64_eq : (box5674_8_gram11_run56.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91)) = box5674_8_gram11_run64 := by decide +kernel

private def box5674_8_gram11_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run64.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3))).map Grid.toRows)
private def box5674_8_gram11_run72 : Option (Grid 12) := box5674_8_gram11_run72Rows.map Grid.ofRows
private theorem box5674_8_gram11_run72_eq : (box5674_8_gram11_run64.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3)) = box5674_8_gram11_run72 := by decide +kernel

private def box5674_8_gram11_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run72.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932))).map Grid.toRows)
private def box5674_8_gram11_run80 : Option (Grid 12) := box5674_8_gram11_run80Rows.map Grid.ofRows
private theorem box5674_8_gram11_run80_eq : (box5674_8_gram11_run72.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932)) = box5674_8_gram11_run80 := by decide +kernel

private def box5674_8_gram11_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run80.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184))).map Grid.toRows)
private def box5674_8_gram11_run88 : Option (Grid 12) := box5674_8_gram11_run88Rows.map Grid.ofRows
private theorem box5674_8_gram11_run88_eq : (box5674_8_gram11_run80.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184)) = box5674_8_gram11_run88 := by decide +kernel

private def box5674_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run88.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162))).map Grid.toRows)
private def box5674_8_gram11_run96 : Option (Grid 12) := box5674_8_gram11_run96Rows.map Grid.ofRows
private theorem box5674_8_gram11_run96_eq : (box5674_8_gram11_run88.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162)) = box5674_8_gram11_run96 := by decide +kernel

private def box5674_8_gram11_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run96.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396))).map Grid.toRows)
private def box5674_8_gram11_run104 : Option (Grid 12) := box5674_8_gram11_run104Rows.map Grid.ofRows
private theorem box5674_8_gram11_run104_eq : (box5674_8_gram11_run96.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396)) = box5674_8_gram11_run104 := by decide +kernel

private def box5674_8_gram11_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run104.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b793))).map Grid.toRows)
private def box5674_8_gram11_run112 : Option (Grid 12) := box5674_8_gram11_run112Rows.map Grid.ofRows
private theorem box5674_8_gram11_run112_eq : (box5674_8_gram11_run104.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b793)) = box5674_8_gram11_run112 := by decide +kernel

private def box5674_8_gram11_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run112.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91))).map Grid.toRows)
private def box5674_8_gram11_run120 : Option (Grid 12) := box5674_8_gram11_run120Rows.map Grid.ofRows
private theorem box5674_8_gram11_run120_eq : (box5674_8_gram11_run112.bind (run row5674Orientation.signs 8 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91)) = box5674_8_gram11_run120 := by decide +kernel

private def box5674_8_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_run120.bind (run row5674Orientation.signs 3 0xa2b3b2a3ba91))).map Grid.toRows)
private def box5674_8_gram11_run128 : Option (Grid 12) := box5674_8_gram11_run128Rows.map Grid.ofRows
private theorem box5674_8_gram11_run128_eq : (box5674_8_gram11_run120.bind (run row5674Orientation.signs 3 0xa2b3b2a3ba91)) = box5674_8_gram11_run128 := by decide +kernel

private theorem box5674_8_gram11_run : box5674_8_gram9_right.bind (run row5674Orientation.signs 131 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8a1b3b2a3ba93a193b162b9324391b291) = box5674_8_gram11_run128 :=
  run_from_eq row5674Orientation.signs 8 123 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8a1b3b2a3ba93a193b162b9324391b291 box5674_8_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 115 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8 box5674_8_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 107 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396 box5674_8_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 99 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3 box5674_8_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 91 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3 box5674_8_gram11_run32_eq (run_from_eq row5674Orientation.signs 8 83 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062 box5674_8_gram11_run40_eq (run_from_eq row5674Orientation.signs 8 75 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295 box5674_8_gram11_run48_eq (run_from_eq row5674Orientation.signs 8 67 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b793 box5674_8_gram11_run56_eq (run_from_eq row5674Orientation.signs 8 59 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91 box5674_8_gram11_run64_eq (run_from_eq row5674Orientation.signs 8 51 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3 box5674_8_gram11_run72_eq (run_from_eq row5674Orientation.signs 8 43 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932 box5674_8_gram11_run80_eq (run_from_eq row5674Orientation.signs 8 35 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184 box5674_8_gram11_run88_eq (run_from_eq row5674Orientation.signs 8 27 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162 box5674_8_gram11_run96_eq (run_from_eq row5674Orientation.signs 8 19 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396 box5674_8_gram11_run104_eq (run_from_eq row5674Orientation.signs 8 11 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b793 box5674_8_gram11_run112_eq (run_from_eq row5674Orientation.signs 8 3 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91 box5674_8_gram11_run120_eq (box5674_8_gram11_run128_eq))))))))))))))))

private def box5674_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram11_run128 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram11_left : Option (Grid 12) := box5674_8_gram11_leftRows.map Grid.ofRows
private theorem box5674_8_gram11_left_eq : splitChild? row5674Orientation.signs box5674_8_gram11_run128 0 0 3 9 (-148023317075183) false = box5674_8_gram11_left := by decide +kernel

private def box5674_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram11_run128 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram11_right : Option (Grid 12) := box5674_8_gram11_rightRows.map Grid.ofRows
private theorem box5674_8_gram11_right_eq : splitChild? row5674Orientation.signs box5674_8_gram11_run128 0 0 3 9 (-148023317075183) true = box5674_8_gram11_right := by decide +kernel

private def box5674_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_left.bind (run row5674Orientation.signs 8 0x312021b6b184b430b396439140919031))).map Grid.toRows)
private def box5674_8_gram12_run0 : Option (Grid 12) := box5674_8_gram12_run0Rows.map Grid.ofRows
private theorem box5674_8_gram12_run0_eq : (box5674_8_gram11_left.bind (run row5674Orientation.signs 8 0x312021b6b184b430b396439140919031)) = box5674_8_gram12_run0 := by decide +kernel

private theorem box5674_8_gram12_run : box5674_8_gram11_left.bind (run row5674Orientation.signs 8 0x312021b6b184b430b396439140919031) = box5674_8_gram12_run0 :=
  box5674_8_gram12_run0_eq

def box5674_8_gram12 : Tree 12 := .close 8 0x312021b6b184b430b396439140919031
private theorem box5674_8_gram12_checked : box5674_8_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram12_run (by decide +kernel)

private def box5674_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932))).map Grid.toRows)
private def box5674_8_gram13_run0 : Option (Grid 12) := box5674_8_gram13_run0Rows.map Grid.ofRows
private theorem box5674_8_gram13_run0_eq : (box5674_8_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932)) = box5674_8_gram13_run0 := by decide +kernel

private def box5674_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295))).map Grid.toRows)
private def box5674_8_gram13_run8 : Option (Grid 12) := box5674_8_gram13_run8Rows.map Grid.ofRows
private theorem box5674_8_gram13_run8_eq : (box5674_8_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295)) = box5674_8_gram13_run8 := by decide +kernel

private def box5674_8_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram13_run8.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52))).map Grid.toRows)
private def box5674_8_gram13_run16 : Option (Grid 12) := box5674_8_gram13_run16Rows.map Grid.ofRows
private theorem box5674_8_gram13_run16_eq : (box5674_8_gram13_run8.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52)) = box5674_8_gram13_run16 := by decide +kernel

private def box5674_8_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram13_run16.bind (run row5674Orientation.signs 6 0x62b1b2612130321021b63296))).map Grid.toRows)
private def box5674_8_gram13_run24 : Option (Grid 12) := box5674_8_gram13_run24Rows.map Grid.ofRows
private theorem box5674_8_gram13_run24_eq : (box5674_8_gram13_run16.bind (run row5674Orientation.signs 6 0x62b1b2612130321021b63296)) = box5674_8_gram13_run24 := by decide +kernel

private theorem box5674_8_gram13_run : box5674_8_gram11_right.bind (run row5674Orientation.signs 30 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932) = box5674_8_gram13_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932 box5674_8_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295 box5674_8_gram13_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52 box5674_8_gram13_run16_eq (box5674_8_gram13_run24_eq)))

def box5674_8_gram13 : Tree 12 := .close 30 0x62b1b2612130321021b6329692a5b184a2b3b2a3ba93b3a2b162ba52b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932
private theorem box5674_8_gram13_checked : box5674_8_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram13_run (by decide +kernel)

def box5674_8_gram11 : Tree 12 := .split 131 0xa2b3b2a3ba91b396a295b184a2b395a2b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470b396a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b470a295b184a2b3a1b3b2a3b79395a2b162b062b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91b184a2b3a1b3b2a3a132ba91a2917490b498b396a295a1b3b162b932a132a291403195b8a1b3b2a3ba93a193b162b9324391b291 3 9 (-148023317075183) box5674_8_gram12 box5674_8_gram13
private theorem box5674_8_gram11_checked : box5674_8_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram11_run box5674_8_gram11_left_eq box5674_8_gram11_right_eq box5674_8_gram12_checked box5674_8_gram13_checked

def box5674_8_gram9 : Tree 12 := .split 10 0xa295b184a693a19395b8b498a397829776937293 1 9 (43448595549854) box5674_8_gram10 box5674_8_gram11
private theorem box5674_8_gram9_checked : box5674_8_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram9_run box5674_8_gram9_left_eq box5674_8_gram9_right_eq box5674_8_gram10_checked box5674_8_gram11_checked

def box5674_8_gram7 : Tree 12 := .split 7 0xb396b932b263b396b932b2939063 7 9 (-184002584813056) box5674_8_gram8 box5674_8_gram9
private theorem box5674_8_gram7_checked : box5674_8_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram7_run box5674_8_gram7_left_eq box5674_8_gram7_right_eq box5674_8_gram8_checked box5674_8_gram9_checked

def box5674_8_gram5 : Tree 12 := .split 1 0x8194 3 9 (-167719813483758) box5674_8_gram6 box5674_8_gram7
private theorem box5674_8_gram5_checked : box5674_8_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram5_run box5674_8_gram5_left_eq box5674_8_gram5_right_eq box5674_8_gram6_checked box5674_8_gram7_checked

private theorem box5674_8_gram14_run : box5674_8_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram4_right

private def box5674_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram4_right 0 0 3 9 (-157819030913416) false).map Grid.toRows)
private def box5674_8_gram14_left : Option (Grid 12) := box5674_8_gram14_leftRows.map Grid.ofRows
private theorem box5674_8_gram14_left_eq : splitChild? row5674Orientation.signs box5674_8_gram4_right 0 0 3 9 (-157819030913416) false = box5674_8_gram14_left := by decide +kernel

private def box5674_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram4_right 0 0 3 9 (-157819030913416) true).map Grid.toRows)
private def box5674_8_gram14_right : Option (Grid 12) := box5674_8_gram14_rightRows.map Grid.ofRows
private theorem box5674_8_gram14_right_eq : splitChild? row5674Orientation.signs box5674_8_gram4_right 0 0 3 9 (-157819030913416) true = box5674_8_gram14_right := by decide +kernel

private def box5674_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram15_run0 : Option (Grid 12) := box5674_8_gram15_run0Rows.map Grid.ofRows
private theorem box5674_8_gram15_run0_eq : (box5674_8_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram15_run0 := by decide +kernel

private theorem box5674_8_gram15_run : box5674_8_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram15_run0 :=
  box5674_8_gram15_run0_eq

def box5674_8_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram15_checked : box5674_8_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram15_run (by decide +kernel)

private def box5674_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram14_right.bind (run row5674Orientation.signs 4 0xa29595b8b293b932))).map Grid.toRows)
private def box5674_8_gram16_run0 : Option (Grid 12) := box5674_8_gram16_run0Rows.map Grid.ofRows
private theorem box5674_8_gram16_run0_eq : (box5674_8_gram14_right.bind (run row5674Orientation.signs 4 0xa29595b8b293b932)) = box5674_8_gram16_run0 := by decide +kernel

private theorem box5674_8_gram16_run : box5674_8_gram14_right.bind (run row5674Orientation.signs 4 0xa29595b8b293b932) = box5674_8_gram16_run0 :=
  box5674_8_gram16_run0_eq

private def box5674_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram16_run0 0 0 7 9 (-184002584813056) false).map Grid.toRows)
private def box5674_8_gram16_left : Option (Grid 12) := box5674_8_gram16_leftRows.map Grid.ofRows
private theorem box5674_8_gram16_left_eq : splitChild? row5674Orientation.signs box5674_8_gram16_run0 0 0 7 9 (-184002584813056) false = box5674_8_gram16_left := by decide +kernel

private def box5674_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram16_run0 0 0 7 9 (-184002584813056) true).map Grid.toRows)
private def box5674_8_gram16_right : Option (Grid 12) := box5674_8_gram16_rightRows.map Grid.ofRows
private theorem box5674_8_gram16_right_eq : splitChild? row5674Orientation.signs box5674_8_gram16_run0 0 0 7 9 (-184002584813056) true = box5674_8_gram16_right := by decide +kernel

private def box5674_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram16_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_8_gram17_run0 : Option (Grid 12) := box5674_8_gram17_run0Rows.map Grid.ofRows
private theorem box5674_8_gram17_run0_eq : (box5674_8_gram16_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_8_gram17_run0 := by decide +kernel

private theorem box5674_8_gram17_run : box5674_8_gram16_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_8_gram17_run0 :=
  box5674_8_gram17_run0_eq

def box5674_8_gram17 : Tree 12 := .close 1 0x9074
private theorem box5674_8_gram17_checked : box5674_8_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram17_run (by decide +kernel)

private def box5674_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram16_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397b396b932))).map Grid.toRows)
private def box5674_8_gram18_run0 : Option (Grid 12) := box5674_8_gram18_run0Rows.map Grid.ofRows
private theorem box5674_8_gram18_run0_eq : (box5674_8_gram16_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397b396b932)) = box5674_8_gram18_run0 := by decide +kernel

private def box5674_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram18_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_8_gram18_run8 : Option (Grid 12) := box5674_8_gram18_run8Rows.map Grid.ofRows
private theorem box5674_8_gram18_run8_eq : (box5674_8_gram18_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2)) = box5674_8_gram18_run8 := by decide +kernel

private def box5674_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram18_run8.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3))).map Grid.toRows)
private def box5674_8_gram18_run16 : Option (Grid 12) := box5674_8_gram18_run16Rows.map Grid.ofRows
private theorem box5674_8_gram18_run16_eq : (box5674_8_gram18_run8.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3)) = box5674_8_gram18_run16 := by decide +kernel

private def box5674_8_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram18_run16.bind (run row5674Orientation.signs 5 0x32a992a5a295a2b3b2a3))).map Grid.toRows)
private def box5674_8_gram18_run24 : Option (Grid 12) := box5674_8_gram18_run24Rows.map Grid.ofRows
private theorem box5674_8_gram18_run24_eq : (box5674_8_gram18_run16.bind (run row5674Orientation.signs 5 0x32a992a5a295a2b3b2a3)) = box5674_8_gram18_run24 := by decide +kernel

private theorem box5674_8_gram18_run : box5674_8_gram16_right.bind (run row5674Orientation.signs 29 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397b396b932) = box5674_8_gram18_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397b396b932 box5674_8_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2 box5674_8_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3 box5674_8_gram18_run16_eq (box5674_8_gram18_run24_eq)))

def box5674_8_gram18 : Tree 12 := .close 29 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba3232ba92a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397b396b932
private theorem box5674_8_gram18_checked : box5674_8_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram18_run (by decide +kernel)

def box5674_8_gram16 : Tree 12 := .split 4 0xa29595b8b293b932 7 9 (-184002584813056) box5674_8_gram17 box5674_8_gram18
private theorem box5674_8_gram16_checked : box5674_8_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram16_run box5674_8_gram16_left_eq box5674_8_gram16_right_eq box5674_8_gram17_checked box5674_8_gram18_checked

def box5674_8_gram14 : Tree 12 := .split 0 0x0 3 9 (-157819030913416) box5674_8_gram15 box5674_8_gram16
private theorem box5674_8_gram14_checked : box5674_8_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram14_run box5674_8_gram14_left_eq box5674_8_gram14_right_eq box5674_8_gram15_checked box5674_8_gram16_checked

def box5674_8_gram4 : Tree 12 := .split 1 0x98a7 1 9 (64666156701617) box5674_8_gram5 box5674_8_gram14
theorem box5674_8_gram4_checked : box5674_8_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram4_run box5674_8_gram4_left_eq box5674_8_gram4_right_eq box5674_8_gram5_checked box5674_8_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
