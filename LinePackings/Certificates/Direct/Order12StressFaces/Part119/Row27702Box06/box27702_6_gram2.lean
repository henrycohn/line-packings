module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_6_gram2_run0 : Option (Grid 12) := box27702_6_gram2_run0Rows.map Grid.ofRows
private theorem box27702_6_gram2_run0_eq : (box27702_6_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_6_gram2_run0 := by decide +kernel

private theorem box27702_6_gram2_run : box27702_6_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_6_gram2_run0 :=
  box27702_6_gram2_run0_eq

private def box27702_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_run0 0 0 1 11 (62929221345545) false).map Grid.toRows)
private def box27702_6_gram2_left : Option (Grid 12) := box27702_6_gram2_leftRows.map Grid.ofRows
private theorem box27702_6_gram2_left_eq : splitChild? row27702Orientation.signs box27702_6_gram2_run0 0 0 1 11 (62929221345545) false = box27702_6_gram2_left := by decide +kernel

private def box27702_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_run0 0 0 1 11 (62929221345545) true).map Grid.toRows)
private def box27702_6_gram2_right : Option (Grid 12) := box27702_6_gram2_rightRows.map Grid.ofRows
private theorem box27702_6_gram2_right_eq : splitChild? row27702Orientation.signs box27702_6_gram2_run0 0 0 1 11 (62929221345545) true = box27702_6_gram2_right := by decide +kernel

private theorem box27702_6_gram3_run : box27702_6_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram2_left

private def box27702_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_left 0 0 3 11 (-166094772451017) false).map Grid.toRows)
private def box27702_6_gram3_left : Option (Grid 12) := box27702_6_gram3_leftRows.map Grid.ofRows
private theorem box27702_6_gram3_left_eq : splitChild? row27702Orientation.signs box27702_6_gram2_left 0 0 3 11 (-166094772451017) false = box27702_6_gram3_left := by decide +kernel

private def box27702_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_left 0 0 3 11 (-166094772451017) true).map Grid.toRows)
private def box27702_6_gram3_right : Option (Grid 12) := box27702_6_gram3_rightRows.map Grid.ofRows
private theorem box27702_6_gram3_right_eq : splitChild? row27702Orientation.signs box27702_6_gram2_left 0 0 3 11 (-166094772451017) true = box27702_6_gram3_right := by decide +kernel

private def box27702_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram3_left.bind (run row27702Orientation.signs 29 0x312032b992b621b6b29692a3b193a9839183a263a253321053baa9b8a3b852b621b6b1a598b3a6b365b361b3ba8363b9a3b8a1b8b3a8ba83ba53))).map Grid.toRows)
private def box27702_6_gram4_run0 : Option (Grid 12) := box27702_6_gram4_run0Rows.map Grid.ofRows
private theorem box27702_6_gram4_run0_eq : (box27702_6_gram3_left.bind (run row27702Orientation.signs 29 0x312032b992b621b6b29692a3b193a9839183a263a253321053baa9b8a3b852b621b6b1a598b3a6b365b361b3ba8363b9a3b8a1b8b3a8ba83ba53)) = box27702_6_gram4_run0 := by decide +kernel

private theorem box27702_6_gram4_run : box27702_6_gram3_left.bind (run row27702Orientation.signs 29 0x312032b992b621b6b29692a3b193a9839183a263a253321053baa9b8a3b852b621b6b1a598b3a6b365b361b3ba8363b9a3b8a1b8b3a8ba83ba53) = box27702_6_gram4_run0 :=
  box27702_6_gram4_run0_eq

def box27702_6_gram4 : Tree 12 := .close 29 0x312032b992b621b6b29692a3b193a9839183a263a253321053baa9b8a3b852b621b6b1a598b3a6b365b361b3ba8363b9a3b8a1b8b3a8ba83ba53
private theorem box27702_6_gram4_checked : box27702_6_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram4_run (by decide +kernel)

private def box27702_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram3_right.bind (run row27702Orientation.signs 5 0x82a3a953a3b8a6b565b3))).map Grid.toRows)
private def box27702_6_gram5_run0 : Option (Grid 12) := box27702_6_gram5_run0Rows.map Grid.ofRows
private theorem box27702_6_gram5_run0_eq : (box27702_6_gram3_right.bind (run row27702Orientation.signs 5 0x82a3a953a3b8a6b565b3)) = box27702_6_gram5_run0 := by decide +kernel

private theorem box27702_6_gram5_run : box27702_6_gram3_right.bind (run row27702Orientation.signs 5 0x82a3a953a3b8a6b565b3) = box27702_6_gram5_run0 :=
  box27702_6_gram5_run0_eq

private def box27702_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_run0 0 0 1 11 (41496664715761) false).map Grid.toRows)
private def box27702_6_gram5_left : Option (Grid 12) := box27702_6_gram5_leftRows.map Grid.ofRows
private theorem box27702_6_gram5_left_eq : splitChild? row27702Orientation.signs box27702_6_gram5_run0 0 0 1 11 (41496664715761) false = box27702_6_gram5_left := by decide +kernel

private def box27702_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_run0 0 0 1 11 (41496664715761) true).map Grid.toRows)
private def box27702_6_gram5_right : Option (Grid 12) := box27702_6_gram5_rightRows.map Grid.ofRows
private theorem box27702_6_gram5_right_eq : splitChild? row27702Orientation.signs box27702_6_gram5_run0 0 0 1 11 (41496664715761) true = box27702_6_gram5_right := by decide +kernel

private theorem box27702_6_gram6_run : box27702_6_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram5_left

private def box27702_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_left 0 0 3 11 (-145955191433004) false).map Grid.toRows)
private def box27702_6_gram6_left : Option (Grid 12) := box27702_6_gram6_leftRows.map Grid.ofRows
private theorem box27702_6_gram6_left_eq : splitChild? row27702Orientation.signs box27702_6_gram5_left 0 0 3 11 (-145955191433004) false = box27702_6_gram6_left := by decide +kernel

private def box27702_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_left 0 0 3 11 (-145955191433004) true).map Grid.toRows)
private def box27702_6_gram6_right : Option (Grid 12) := box27702_6_gram6_rightRows.map Grid.ofRows
private theorem box27702_6_gram6_right_eq : splitChild? row27702Orientation.signs box27702_6_gram5_left 0 0 3 11 (-145955191433004) true = box27702_6_gram6_right := by decide +kernel

private def box27702_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram6_left.bind (run row27702Orientation.signs 14 0xb062608380b1b08386b9a3b88093ba83986363b9a3b898b3ba53b031))).map Grid.toRows)
private def box27702_6_gram7_run0 : Option (Grid 12) := box27702_6_gram7_run0Rows.map Grid.ofRows
private theorem box27702_6_gram7_run0_eq : (box27702_6_gram6_left.bind (run row27702Orientation.signs 14 0xb062608380b1b08386b9a3b88093ba83986363b9a3b898b3ba53b031)) = box27702_6_gram7_run0 := by decide +kernel

private theorem box27702_6_gram7_run : box27702_6_gram6_left.bind (run row27702Orientation.signs 14 0xb062608380b1b08386b9a3b88093ba83986363b9a3b898b3ba53b031) = box27702_6_gram7_run0 :=
  box27702_6_gram7_run0_eq

private def box27702_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram7_run0 0 0 1 11 (30780386400869) false).map Grid.toRows)
private def box27702_6_gram7_left : Option (Grid 12) := box27702_6_gram7_leftRows.map Grid.ofRows
private theorem box27702_6_gram7_left_eq : splitChild? row27702Orientation.signs box27702_6_gram7_run0 0 0 1 11 (30780386400869) false = box27702_6_gram7_left := by decide +kernel

private def box27702_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram7_run0 0 0 1 11 (30780386400869) true).map Grid.toRows)
private def box27702_6_gram7_right : Option (Grid 12) := box27702_6_gram7_rightRows.map Grid.ofRows
private theorem box27702_6_gram7_right_eq : splitChild? row27702Orientation.signs box27702_6_gram7_run0 0 0 1 11 (30780386400869) true = box27702_6_gram7_right := by decide +kernel

private def box27702_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram7_left.bind (run row27702Orientation.signs 7 0x321021b0b062608380b1b03191b0))).map Grid.toRows)
private def box27702_6_gram8_run0 : Option (Grid 12) := box27702_6_gram8_run0Rows.map Grid.ofRows
private theorem box27702_6_gram8_run0_eq : (box27702_6_gram7_left.bind (run row27702Orientation.signs 7 0x321021b0b062608380b1b03191b0)) = box27702_6_gram8_run0 := by decide +kernel

private theorem box27702_6_gram8_run : box27702_6_gram7_left.bind (run row27702Orientation.signs 7 0x321021b0b062608380b1b03191b0) = box27702_6_gram8_run0 :=
  box27702_6_gram8_run0_eq

private def box27702_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram8_run0 0 0 3 11 (-156024981942011) false).map Grid.toRows)
private def box27702_6_gram8_left : Option (Grid 12) := box27702_6_gram8_leftRows.map Grid.ofRows
private theorem box27702_6_gram8_left_eq : splitChild? row27702Orientation.signs box27702_6_gram8_run0 0 0 3 11 (-156024981942011) false = box27702_6_gram8_left := by decide +kernel

private def box27702_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram8_run0 0 0 3 11 (-156024981942011) true).map Grid.toRows)
private def box27702_6_gram8_right : Option (Grid 12) := box27702_6_gram8_rightRows.map Grid.ofRows
private theorem box27702_6_gram8_right_eq : splitChild? row27702Orientation.signs box27702_6_gram8_run0 0 0 3 11 (-156024981942011) true = box27702_6_gram8_right := by decide +kernel

private def box27702_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram8_left.bind (run row27702Orientation.signs 26 0x642042a7a274a493a983a26360b264b142b140b1b26161b021b0b490b260a3b898b3a6b361b3ba839083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_6_gram9_run0 : Option (Grid 12) := box27702_6_gram9_run0Rows.map Grid.ofRows
private theorem box27702_6_gram9_run0_eq : (box27702_6_gram8_left.bind (run row27702Orientation.signs 26 0x642042a7a274a493a983a26360b264b142b140b1b26161b021b0b490b260a3b898b3a6b361b3ba839083ba5360b243b180b1b031)) = box27702_6_gram9_run0 := by decide +kernel

private theorem box27702_6_gram9_run : box27702_6_gram8_left.bind (run row27702Orientation.signs 26 0x642042a7a274a493a983a26360b264b142b140b1b26161b021b0b490b260a3b898b3a6b361b3ba839083ba5360b243b180b1b031) = box27702_6_gram9_run0 :=
  box27702_6_gram9_run0_eq

def box27702_6_gram9 : Tree 12 := .close 26 0x642042a7a274a493a983a26360b264b142b140b1b26161b021b0b490b260a3b898b3a6b361b3ba839083ba5360b243b180b1b031
private theorem box27702_6_gram9_checked : box27702_6_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram9_run (by decide +kernel)

private def box27702_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram8_right.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a26342b132b1b26121b0b490b26063b961b998b3a6b391b361b3ba83608343b180b1b031))).map Grid.toRows)
private def box27702_6_gram10_run0 : Option (Grid 12) := box27702_6_gram10_run0Rows.map Grid.ofRows
private theorem box27702_6_gram10_run0_eq : (box27702_6_gram8_right.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a26342b132b1b26121b0b490b26063b961b998b3a6b391b361b3ba83608343b180b1b031)) = box27702_6_gram10_run0 := by decide +kernel

private theorem box27702_6_gram10_run : box27702_6_gram8_right.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a26342b132b1b26121b0b490b26063b961b998b3a6b391b361b3ba83608343b180b1b031) = box27702_6_gram10_run0 :=
  box27702_6_gram10_run0_eq

def box27702_6_gram10 : Tree 12 := .close 22 0x42a7a274a493a983a26342b132b1b26121b0b490b26063b961b998b3a6b391b361b3ba83608343b180b1b031
private theorem box27702_6_gram10_checked : box27702_6_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram10_run (by decide +kernel)

def box27702_6_gram8 : Tree 12 := .split 7 0x321021b0b062608380b1b03191b0 3 11 (-156024981942011) box27702_6_gram9 box27702_6_gram10
private theorem box27702_6_gram8_checked : box27702_6_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram8_run box27702_6_gram8_left_eq box27702_6_gram8_right_eq box27702_6_gram9_checked box27702_6_gram10_checked

private def box27702_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram7_right.bind (run row27702Orientation.signs 11 0x321040b191b021b0b490b062608360b243b180b1b031))).map Grid.toRows)
private def box27702_6_gram11_run0 : Option (Grid 12) := box27702_6_gram11_run0Rows.map Grid.ofRows
private theorem box27702_6_gram11_run0_eq : (box27702_6_gram7_right.bind (run row27702Orientation.signs 11 0x321040b191b021b0b490b062608360b243b180b1b031)) = box27702_6_gram11_run0 := by decide +kernel

private theorem box27702_6_gram11_run : box27702_6_gram7_right.bind (run row27702Orientation.signs 11 0x321040b191b021b0b490b062608360b243b180b1b031) = box27702_6_gram11_run0 :=
  box27702_6_gram11_run0_eq

private def box27702_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram11_run0 0 0 3 11 (-156024981942011) false).map Grid.toRows)
private def box27702_6_gram11_left : Option (Grid 12) := box27702_6_gram11_leftRows.map Grid.ofRows
private theorem box27702_6_gram11_left_eq : splitChild? row27702Orientation.signs box27702_6_gram11_run0 0 0 3 11 (-156024981942011) false = box27702_6_gram11_left := by decide +kernel

private def box27702_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram11_run0 0 0 3 11 (-156024981942011) true).map Grid.toRows)
private def box27702_6_gram11_right : Option (Grid 12) := box27702_6_gram11_rightRows.map Grid.ofRows
private theorem box27702_6_gram11_right_eq : splitChild? row27702Orientation.signs box27702_6_gram11_run0 0 0 3 11 (-156024981942011) true = box27702_6_gram11_right := by decide +kernel

private def box27702_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031))).map Grid.toRows)
private def box27702_6_gram12_run0 : Option (Grid 12) := box27702_6_gram12_run0Rows.map Grid.ofRows
private theorem box27702_6_gram12_run0_eq : (box27702_6_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031)) = box27702_6_gram12_run0 := by decide +kernel

private theorem box27702_6_gram12_run : box27702_6_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031) = box27702_6_gram12_run0 :=
  box27702_6_gram12_run0_eq

def box27702_6_gram12 : Tree 12 := .close 5 0xb062b21021b661b3b031
private theorem box27702_6_gram12_checked : box27702_6_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram12_run (by decide +kernel)

private def box27702_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram11_right.bind (run row27702Orientation.signs 19 0xb42142b021b0b240b42042a7a493a983a263b261216063b961b9a3b898b3a6b391b361b3ba83))).map Grid.toRows)
private def box27702_6_gram13_run0 : Option (Grid 12) := box27702_6_gram13_run0Rows.map Grid.ofRows
private theorem box27702_6_gram13_run0_eq : (box27702_6_gram11_right.bind (run row27702Orientation.signs 19 0xb42142b021b0b240b42042a7a493a983a263b261216063b961b9a3b898b3a6b391b361b3ba83)) = box27702_6_gram13_run0 := by decide +kernel

private theorem box27702_6_gram13_run : box27702_6_gram11_right.bind (run row27702Orientation.signs 19 0xb42142b021b0b240b42042a7a493a983a263b261216063b961b9a3b898b3a6b391b361b3ba83) = box27702_6_gram13_run0 :=
  box27702_6_gram13_run0_eq

def box27702_6_gram13 : Tree 12 := .close 19 0xb42142b021b0b240b42042a7a493a983a263b261216063b961b9a3b898b3a6b391b361b3ba83
private theorem box27702_6_gram13_checked : box27702_6_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram13_run (by decide +kernel)

def box27702_6_gram11 : Tree 12 := .split 11 0x321040b191b021b0b490b062608360b243b180b1b031 3 11 (-156024981942011) box27702_6_gram12 box27702_6_gram13
private theorem box27702_6_gram11_checked : box27702_6_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram11_run box27702_6_gram11_left_eq box27702_6_gram11_right_eq box27702_6_gram12_checked box27702_6_gram13_checked

def box27702_6_gram7 : Tree 12 := .split 14 0xb062608380b1b08386b9a3b88093ba83986363b9a3b898b3ba53b031 1 11 (30780386400869) box27702_6_gram8 box27702_6_gram11
private theorem box27702_6_gram7_checked : box27702_6_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram7_run box27702_6_gram7_left_eq box27702_6_gram7_right_eq box27702_6_gram8_checked box27702_6_gram11_checked

private def box27702_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram6_right.bind (run row27702Orientation.signs 32 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1b2612130321032b992b66132b2612130321032b992b6b26121b0b2638163b261321061b3619321b091b3a983b03186b963b991b898b3a4b381b3ba83b04343b1))).map Grid.toRows)
private def box27702_6_gram14_run0 : Option (Grid 12) := box27702_6_gram14_run0Rows.map Grid.ofRows
private theorem box27702_6_gram14_run0_eq : (box27702_6_gram6_right.bind (run row27702Orientation.signs 32 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1b2612130321032b992b66132b2612130321032b992b6b26121b0b2638163b261321061b3619321b091b3a983b03186b963b991b898b3a4b381b3ba83b04343b1)) = box27702_6_gram14_run0 := by decide +kernel

private def box27702_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram14_run0.bind (run row27702Orientation.signs 23 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1))).map Grid.toRows)
private def box27702_6_gram14_run32 : Option (Grid 12) := box27702_6_gram14_run32Rows.map Grid.ofRows
private theorem box27702_6_gram14_run32_eq : (box27702_6_gram14_run0.bind (run row27702Orientation.signs 23 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1)) = box27702_6_gram14_run32 := by decide +kernel

private theorem box27702_6_gram14_run : box27702_6_gram6_right.bind (run row27702Orientation.signs 55 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1b2612130321032b992b66132b2612130321032b992b6b26121b0b2638163b261321061b3619321b091b3a983b03186b963b991b898b3a4b381b3ba83b04343b1) = box27702_6_gram14_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1b2612130321032b992b66132b2612130321032b992b6b26121b0b2638163b261321061b3619321b091b3a983b03186b963b991b898b3a4b381b3ba83b04343b1 box27702_6_gram14_run0_eq (box27702_6_gram14_run32_eq)

def box27702_6_gram14 : Tree 12 := .close 55 0xb421213032a842a7a297a274a493a28343b2a972974282b142b1b2612130321032b942a792b692b3a283613282b1b2612130321032b992b66132b2612130321032b992b6b26121b0b2638163b261321061b3619321b091b3a983b03186b963b991b898b3a4b381b3ba83b04343b1
private theorem box27702_6_gram14_checked : box27702_6_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram14_run (by decide +kernel)

def box27702_6_gram6 : Tree 12 := .split 0 0x0 3 11 (-145955191433004) box27702_6_gram7 box27702_6_gram14
private theorem box27702_6_gram6_checked : box27702_6_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram6_run box27702_6_gram6_left_eq box27702_6_gram6_right_eq box27702_6_gram7_checked box27702_6_gram14_checked

private theorem box27702_6_gram15_run : box27702_6_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram5_right

private def box27702_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_right 0 0 3 11 (-145955191433004) false).map Grid.toRows)
private def box27702_6_gram15_left : Option (Grid 12) := box27702_6_gram15_leftRows.map Grid.ofRows
private theorem box27702_6_gram15_left_eq : splitChild? row27702Orientation.signs box27702_6_gram5_right 0 0 3 11 (-145955191433004) false = box27702_6_gram15_left := by decide +kernel

private def box27702_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram5_right 0 0 3 11 (-145955191433004) true).map Grid.toRows)
private def box27702_6_gram15_right : Option (Grid 12) := box27702_6_gram15_rightRows.map Grid.ofRows
private theorem box27702_6_gram15_right_eq : splitChild? row27702Orientation.signs box27702_6_gram5_right 0 0 3 11 (-145955191433004) true = box27702_6_gram15_right := by decide +kernel

private def box27702_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram15_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b06250b1b261216061836083b06286b952b6a6b365b361b380a3a493ba8360839863a053a0918091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031))).map Grid.toRows)
private def box27702_6_gram16_run0 : Option (Grid 12) := box27702_6_gram16_run0Rows.map Grid.ofRows
private theorem box27702_6_gram16_run0_eq : (box27702_6_gram15_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b06250b1b261216061836083b06286b952b6a6b365b361b380a3a493ba8360839863a053a0918091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031)) = box27702_6_gram16_run0 := by decide +kernel

private def box27702_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram16_run0.bind (run row27702Orientation.signs 8 0xb062b24042a7a263325050b152b0b062))).map Grid.toRows)
private def box27702_6_gram16_run32 : Option (Grid 12) := box27702_6_gram16_run32Rows.map Grid.ofRows
private theorem box27702_6_gram16_run32_eq : (box27702_6_gram16_run0.bind (run row27702Orientation.signs 8 0xb062b24042a7a263325050b152b0b062)) = box27702_6_gram16_run32 := by decide +kernel

private theorem box27702_6_gram16_run : box27702_6_gram15_left.bind (run row27702Orientation.signs 40 0xb062b24042a7a263325050b152b0b06250b1b261216061836083b06286b952b6a6b365b361b380a3a493ba8360839863a053a0918091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031) = box27702_6_gram16_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb062b24042a7a263325050b152b0b06250b1b261216061836083b06286b952b6a6b365b361b380a3a493ba8360839863a053a0918091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031 box27702_6_gram16_run0_eq (box27702_6_gram16_run32_eq)

def box27702_6_gram16 : Tree 12 := .close 40 0xb062b24042a7a263325050b152b0b06250b1b261216061836083b06286b952b6a6b365b361b380a3a493ba8360839863a053a0918091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031
private theorem box27702_6_gram16_checked : box27702_6_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram16_run (by decide +kernel)

private def box27702_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram15_right.bind (run row27702Orientation.signs 6 0xb0838093918386b963b998b3))).map Grid.toRows)
private def box27702_6_gram17_run0 : Option (Grid 12) := box27702_6_gram17_run0Rows.map Grid.ofRows
private theorem box27702_6_gram17_run0_eq : (box27702_6_gram15_right.bind (run row27702Orientation.signs 6 0xb0838093918386b963b998b3)) = box27702_6_gram17_run0 := by decide +kernel

private theorem box27702_6_gram17_run : box27702_6_gram15_right.bind (run row27702Orientation.signs 6 0xb0838093918386b963b998b3) = box27702_6_gram17_run0 :=
  box27702_6_gram17_run0_eq

private def box27702_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram17_run0 0 0 1 11 (52212943030653) false).map Grid.toRows)
private def box27702_6_gram17_left : Option (Grid 12) := box27702_6_gram17_leftRows.map Grid.ofRows
private theorem box27702_6_gram17_left_eq : splitChild? row27702Orientation.signs box27702_6_gram17_run0 0 0 1 11 (52212943030653) false = box27702_6_gram17_left := by decide +kernel

private def box27702_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram17_run0 0 0 1 11 (52212943030653) true).map Grid.toRows)
private def box27702_6_gram17_right : Option (Grid 12) := box27702_6_gram17_rightRows.map Grid.ofRows
private theorem box27702_6_gram17_right_eq : splitChild? row27702Orientation.signs box27702_6_gram17_run0 0 0 1 11 (52212943030653) true = box27702_6_gram17_right := by decide +kernel

private def box27702_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram17_left.bind (run row27702Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27702_6_gram18_run0 : Option (Grid 12) := box27702_6_gram18_run0Rows.map Grid.ofRows
private theorem box27702_6_gram18_run0_eq : (box27702_6_gram17_left.bind (run row27702Orientation.signs 1 0xa1b5)) = box27702_6_gram18_run0 := by decide +kernel

private theorem box27702_6_gram18_run : box27702_6_gram17_left.bind (run row27702Orientation.signs 1 0xa1b5) = box27702_6_gram18_run0 :=
  box27702_6_gram18_run0_eq

private def box27702_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram18_run0 0 0 3 11 (-135885400923998) false).map Grid.toRows)
private def box27702_6_gram18_left : Option (Grid 12) := box27702_6_gram18_leftRows.map Grid.ofRows
private theorem box27702_6_gram18_left_eq : splitChild? row27702Orientation.signs box27702_6_gram18_run0 0 0 3 11 (-135885400923998) false = box27702_6_gram18_left := by decide +kernel

private def box27702_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram18_run0 0 0 3 11 (-135885400923998) true).map Grid.toRows)
private def box27702_6_gram18_right : Option (Grid 12) := box27702_6_gram18_rightRows.map Grid.ofRows
private theorem box27702_6_gram18_right_eq : splitChild? row27702Orientation.signs box27702_6_gram18_run0 0 0 3 11 (-135885400923998) true = box27702_6_gram18_right := by decide +kernel

private def box27702_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram18_left.bind (run row27702Orientation.signs 32 0xb42042a7a493a263a953a65365b1a2b140b1b261534121b0321061b965b391b3b06254b1b26191b021b0549061839083608380b150b1b031b08380b186b963b9a9b8a3b8a1b598b381b361b3ba83b083ba5343b1b031))).map Grid.toRows)
private def box27702_6_gram19_run0 : Option (Grid 12) := box27702_6_gram19_run0Rows.map Grid.ofRows
private theorem box27702_6_gram19_run0_eq : (box27702_6_gram18_left.bind (run row27702Orientation.signs 32 0xb42042a7a493a263a953a65365b1a2b140b1b261534121b0321061b965b391b3b06254b1b26191b021b0549061839083608380b150b1b031b08380b186b963b9a9b8a3b8a1b598b381b361b3ba83b083ba5343b1b031)) = box27702_6_gram19_run0 := by decide +kernel

private def box27702_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram19_run0.bind (run row27702Orientation.signs 11 0xb42042a7a493a263a953a65365b1a2b140b1b2615341))).map Grid.toRows)
private def box27702_6_gram19_run32 : Option (Grid 12) := box27702_6_gram19_run32Rows.map Grid.ofRows
private theorem box27702_6_gram19_run32_eq : (box27702_6_gram19_run0.bind (run row27702Orientation.signs 11 0xb42042a7a493a263a953a65365b1a2b140b1b2615341)) = box27702_6_gram19_run32 := by decide +kernel

private theorem box27702_6_gram19_run : box27702_6_gram18_left.bind (run row27702Orientation.signs 43 0xb42042a7a493a263a953a65365b1a2b140b1b261534121b0321061b965b391b3b06254b1b26191b021b0549061839083608380b150b1b031b08380b186b963b9a9b8a3b8a1b598b381b361b3ba83b083ba5343b1b031) = box27702_6_gram19_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xb42042a7a493a263a953a65365b1a2b140b1b261534121b0321061b965b391b3b06254b1b26191b021b0549061839083608380b150b1b031b08380b186b963b9a9b8a3b8a1b598b381b361b3ba83b083ba5343b1b031 box27702_6_gram19_run0_eq (box27702_6_gram19_run32_eq)

def box27702_6_gram19 : Tree 12 := .close 43 0xb42042a7a493a263a953a65365b1a2b140b1b261534121b0321061b965b391b3b06254b1b26191b021b0549061839083608380b150b1b031b08380b186b963b9a9b8a3b8a1b598b381b361b3ba83b083ba5343b1b031
private theorem box27702_6_gram19_checked : box27702_6_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram19_run (by decide +kernel)

private def box27702_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram18_right.bind (run row27702Orientation.signs 29 0xa274a4b3a253a47243b1a2b152b142b1ba81b2613261ba5152b021b0b490a1b861b38193b261903121b063b961b96198619498b391b350b1b031))).map Grid.toRows)
private def box27702_6_gram20_run0 : Option (Grid 12) := box27702_6_gram20_run0Rows.map Grid.ofRows
private theorem box27702_6_gram20_run0_eq : (box27702_6_gram18_right.bind (run row27702Orientation.signs 29 0xa274a4b3a253a47243b1a2b152b142b1ba81b2613261ba5152b021b0b490a1b861b38193b261903121b063b961b96198619498b391b350b1b031)) = box27702_6_gram20_run0 := by decide +kernel

private theorem box27702_6_gram20_run : box27702_6_gram18_right.bind (run row27702Orientation.signs 29 0xa274a4b3a253a47243b1a2b152b142b1ba81b2613261ba5152b021b0b490a1b861b38193b261903121b063b961b96198619498b391b350b1b031) = box27702_6_gram20_run0 :=
  box27702_6_gram20_run0_eq

def box27702_6_gram20 : Tree 12 := .close 29 0xa274a4b3a253a47243b1a2b152b142b1ba81b2613261ba5152b021b0b490a1b861b38193b261903121b063b961b96198619498b391b350b1b031
private theorem box27702_6_gram20_checked : box27702_6_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram20_run (by decide +kernel)

def box27702_6_gram18 : Tree 12 := .split 1 0xa1b5 3 11 (-135885400923998) box27702_6_gram19 box27702_6_gram20
private theorem box27702_6_gram18_checked : box27702_6_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram18_run box27702_6_gram18_left_eq box27702_6_gram18_right_eq box27702_6_gram19_checked box27702_6_gram20_checked

private def box27702_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram17_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031))).map Grid.toRows)
private def box27702_6_gram21_run0 : Option (Grid 12) := box27702_6_gram21_run0Rows.map Grid.ofRows
private theorem box27702_6_gram21_run0_eq : (box27702_6_gram17_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031)) = box27702_6_gram21_run0 := by decide +kernel

private theorem box27702_6_gram21_run : box27702_6_gram17_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031) = box27702_6_gram21_run0 :=
  box27702_6_gram21_run0_eq

private def box27702_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram21_run0 0 0 3 11 (-135885400923998) false).map Grid.toRows)
private def box27702_6_gram21_left : Option (Grid 12) := box27702_6_gram21_leftRows.map Grid.ofRows
private theorem box27702_6_gram21_left_eq : splitChild? row27702Orientation.signs box27702_6_gram21_run0 0 0 3 11 (-135885400923998) false = box27702_6_gram21_left := by decide +kernel

private def box27702_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram21_run0 0 0 3 11 (-135885400923998) true).map Grid.toRows)
private def box27702_6_gram21_right : Option (Grid 12) := box27702_6_gram21_rightRows.map Grid.ofRows
private theorem box27702_6_gram21_right_eq : splitChild? row27702Orientation.signs box27702_6_gram21_run0 0 0 3 11 (-135885400923998) true = box27702_6_gram21_right := by decide +kernel

private def box27702_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram21_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b360b2b06280b150b1b031))).map Grid.toRows)
private def box27702_6_gram22_run0 : Option (Grid 12) := box27702_6_gram22_run0Rows.map Grid.ofRows
private theorem box27702_6_gram22_run0_eq : (box27702_6_gram21_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b360b2b06280b150b1b031)) = box27702_6_gram22_run0 := by decide +kernel

private theorem box27702_6_gram22_run : box27702_6_gram21_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b360b2b06280b150b1b031) = box27702_6_gram22_run0 :=
  box27702_6_gram22_run0_eq

def box27702_6_gram22 : Tree 12 := .close 27 0xb42042a7b263a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b360b2b06280b150b1b031
private theorem box27702_6_gram22_checked : box27702_6_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram22_run (by decide +kernel)

private def box27702_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram21_right.bind (run row27702Orientation.signs 24 0xb42042a7a4b3a263a653a2b1b26121b0321061b965b391b39183ba53b26121b063b9a1b561b598b365b381b361b3b031))).map Grid.toRows)
private def box27702_6_gram23_run0 : Option (Grid 12) := box27702_6_gram23_run0Rows.map Grid.ofRows
private theorem box27702_6_gram23_run0_eq : (box27702_6_gram21_right.bind (run row27702Orientation.signs 24 0xb42042a7a4b3a263a653a2b1b26121b0321061b965b391b39183ba53b26121b063b9a1b561b598b365b381b361b3b031)) = box27702_6_gram23_run0 := by decide +kernel

private theorem box27702_6_gram23_run : box27702_6_gram21_right.bind (run row27702Orientation.signs 24 0xb42042a7a4b3a263a653a2b1b26121b0321061b965b391b39183ba53b26121b063b9a1b561b598b365b381b361b3b031) = box27702_6_gram23_run0 :=
  box27702_6_gram23_run0_eq

def box27702_6_gram23 : Tree 12 := .close 24 0xb42042a7a4b3a263a653a2b1b26121b0321061b965b391b39183ba53b26121b063b9a1b561b598b365b381b361b3b031
private theorem box27702_6_gram23_checked : box27702_6_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram23_run (by decide +kernel)

def box27702_6_gram21 : Tree 12 := .split 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031 3 11 (-135885400923998) box27702_6_gram22 box27702_6_gram23
private theorem box27702_6_gram21_checked : box27702_6_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram21_run box27702_6_gram21_left_eq box27702_6_gram21_right_eq box27702_6_gram22_checked box27702_6_gram23_checked

def box27702_6_gram17 : Tree 12 := .split 6 0xb0838093918386b963b998b3 1 11 (52212943030653) box27702_6_gram18 box27702_6_gram21
private theorem box27702_6_gram17_checked : box27702_6_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram17_run box27702_6_gram17_left_eq box27702_6_gram17_right_eq box27702_6_gram18_checked box27702_6_gram21_checked

def box27702_6_gram15 : Tree 12 := .split 0 0x0 3 11 (-145955191433004) box27702_6_gram16 box27702_6_gram17
private theorem box27702_6_gram15_checked : box27702_6_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram15_run box27702_6_gram15_left_eq box27702_6_gram15_right_eq box27702_6_gram16_checked box27702_6_gram17_checked

def box27702_6_gram5 : Tree 12 := .split 5 0x82a3a953a3b8a6b565b3 1 11 (41496664715761) box27702_6_gram6 box27702_6_gram15
private theorem box27702_6_gram5_checked : box27702_6_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram5_run box27702_6_gram5_left_eq box27702_6_gram5_right_eq box27702_6_gram6_checked box27702_6_gram15_checked

def box27702_6_gram3 : Tree 12 := .split 0 0x0 3 11 (-166094772451017) box27702_6_gram4 box27702_6_gram5
private theorem box27702_6_gram3_checked : box27702_6_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram3_run box27702_6_gram3_left_eq box27702_6_gram3_right_eq box27702_6_gram4_checked box27702_6_gram5_checked

private theorem box27702_6_gram24_run : box27702_6_gram2_right.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram2_right :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram2_right

private def box27702_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_right 0 0 3 11 (-158713336927140) false).map Grid.toRows)
private def box27702_6_gram24_left : Option (Grid 12) := box27702_6_gram24_leftRows.map Grid.ofRows
private theorem box27702_6_gram24_left_eq : splitChild? row27702Orientation.signs box27702_6_gram2_right 0 0 3 11 (-158713336927140) false = box27702_6_gram24_left := by decide +kernel

private def box27702_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram2_right 0 0 3 11 (-158713336927140) true).map Grid.toRows)
private def box27702_6_gram24_right : Option (Grid 12) := box27702_6_gram24_rightRows.map Grid.ofRows
private theorem box27702_6_gram24_right_eq : splitChild? row27702Orientation.signs box27702_6_gram2_right 0 0 3 11 (-158713336927140) true = box27702_6_gram24_right := by decide +kernel

private def box27702_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram24_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_6_gram25_run0 : Option (Grid 12) := box27702_6_gram25_run0Rows.map Grid.ofRows
private theorem box27702_6_gram25_run0_eq : (box27702_6_gram24_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_6_gram25_run0 := by decide +kernel

private theorem box27702_6_gram25_run : box27702_6_gram24_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_6_gram25_run0 :=
  box27702_6_gram25_run0_eq

def box27702_6_gram25 : Tree 12 := .close 1 0xb031
private theorem box27702_6_gram25_checked : box27702_6_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram25_run (by decide +kernel)

private def box27702_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram24_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3))).map Grid.toRows)
private def box27702_6_gram26_run0 : Option (Grid 12) := box27702_6_gram26_run0Rows.map Grid.ofRows
private theorem box27702_6_gram26_run0_eq : (box27702_6_gram24_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3)) = box27702_6_gram26_run0 := by decide +kernel

private theorem box27702_6_gram26_run : box27702_6_gram24_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3) = box27702_6_gram26_run0 :=
  box27702_6_gram26_run0_eq

private def box27702_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram26_run0 0 0 1 11 (84361777975328) false).map Grid.toRows)
private def box27702_6_gram26_left : Option (Grid 12) := box27702_6_gram26_leftRows.map Grid.ofRows
private theorem box27702_6_gram26_left_eq : splitChild? row27702Orientation.signs box27702_6_gram26_run0 0 0 1 11 (84361777975328) false = box27702_6_gram26_left := by decide +kernel

private def box27702_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram26_run0 0 0 1 11 (84361777975328) true).map Grid.toRows)
private def box27702_6_gram26_right : Option (Grid 12) := box27702_6_gram26_rightRows.map Grid.ofRows
private theorem box27702_6_gram26_right_eq : splitChild? row27702Orientation.signs box27702_6_gram26_run0 0 0 1 11 (84361777975328) true = box27702_6_gram26_right := by decide +kernel

private def box27702_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram26_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031))).map Grid.toRows)
private def box27702_6_gram27_run0 : Option (Grid 12) := box27702_6_gram27_run0Rows.map Grid.ofRows
private theorem box27702_6_gram27_run0_eq : (box27702_6_gram26_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031)) = box27702_6_gram27_run0 := by decide +kernel

private theorem box27702_6_gram27_run : box27702_6_gram26_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031) = box27702_6_gram27_run0 :=
  box27702_6_gram27_run0_eq

private def box27702_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram27_run0 0 0 3 11 (-142264473671066) false).map Grid.toRows)
private def box27702_6_gram27_left : Option (Grid 12) := box27702_6_gram27_leftRows.map Grid.ofRows
private theorem box27702_6_gram27_left_eq : splitChild? row27702Orientation.signs box27702_6_gram27_run0 0 0 3 11 (-142264473671066) false = box27702_6_gram27_left := by decide +kernel

private def box27702_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram27_run0 0 0 3 11 (-142264473671066) true).map Grid.toRows)
private def box27702_6_gram27_right : Option (Grid 12) := box27702_6_gram27_rightRows.map Grid.ofRows
private theorem box27702_6_gram27_right_eq : splitChild? row27702Orientation.signs box27702_6_gram27_run0 0 0 3 11 (-142264473671066) true = box27702_6_gram27_right := by decide +kernel

private def box27702_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram27_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_6_gram28_run0 : Option (Grid 12) := box27702_6_gram28_run0Rows.map Grid.ofRows
private theorem box27702_6_gram28_run0_eq : (box27702_6_gram27_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_6_gram28_run0 := by decide +kernel

private theorem box27702_6_gram28_run : box27702_6_gram27_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_6_gram28_run0 :=
  box27702_6_gram28_run0_eq

def box27702_6_gram28 : Tree 12 := .close 1 0xb031
private theorem box27702_6_gram28_checked : box27702_6_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram28_run (by decide +kernel)

private def box27702_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram27_right.bind (run row27702Orientation.signs 14 0xb490b062608380918493918361839083809186b963b998b391b361b3))).map Grid.toRows)
private def box27702_6_gram29_run0 : Option (Grid 12) := box27702_6_gram29_run0Rows.map Grid.ofRows
private theorem box27702_6_gram29_run0_eq : (box27702_6_gram27_right.bind (run row27702Orientation.signs 14 0xb490b062608380918493918361839083809186b963b998b391b361b3)) = box27702_6_gram29_run0 := by decide +kernel

private theorem box27702_6_gram29_run : box27702_6_gram27_right.bind (run row27702Orientation.signs 14 0xb490b062608380918493918361839083809186b963b998b391b361b3) = box27702_6_gram29_run0 :=
  box27702_6_gram29_run0_eq

private def box27702_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram29_run0 0 0 1 11 (73645499660436) false).map Grid.toRows)
private def box27702_6_gram29_left : Option (Grid 12) := box27702_6_gram29_leftRows.map Grid.ofRows
private theorem box27702_6_gram29_left_eq : splitChild? row27702Orientation.signs box27702_6_gram29_run0 0 0 1 11 (73645499660436) false = box27702_6_gram29_left := by decide +kernel

private def box27702_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram29_run0 0 0 1 11 (73645499660436) true).map Grid.toRows)
private def box27702_6_gram29_right : Option (Grid 12) := box27702_6_gram29_rightRows.map Grid.ofRows
private theorem box27702_6_gram29_right_eq : splitChild? row27702Orientation.signs box27702_6_gram29_run0 0 0 1 11 (73645499660436) true = box27702_6_gram29_right := by decide +kernel

private def box27702_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram29_left.bind (run row27702Orientation.signs 20 0xb062b24042a7a263a253a4b85263a653b490325052b665b3534152b0908365b184b154b150b1b031))).map Grid.toRows)
private def box27702_6_gram30_run0 : Option (Grid 12) := box27702_6_gram30_run0Rows.map Grid.ofRows
private theorem box27702_6_gram30_run0_eq : (box27702_6_gram29_left.bind (run row27702Orientation.signs 20 0xb062b24042a7a263a253a4b85263a653b490325052b665b3534152b0908365b184b154b150b1b031)) = box27702_6_gram30_run0 := by decide +kernel

private theorem box27702_6_gram30_run : box27702_6_gram29_left.bind (run row27702Orientation.signs 20 0xb062b24042a7a263a253a4b85263a653b490325052b665b3534152b0908365b184b154b150b1b031) = box27702_6_gram30_run0 :=
  box27702_6_gram30_run0_eq

def box27702_6_gram30 : Tree 12 := .close 20 0xb062b24042a7a263a253a4b85263a653b490325052b665b3534152b0908365b184b154b150b1b031
private theorem box27702_6_gram30_checked : box27702_6_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram30_run (by decide +kernel)

private def box27702_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram29_right.bind (run row27702Orientation.signs 14 0x42a7a263a65365b142b061b0b2603210a4b821b661b360b284b1b031))).map Grid.toRows)
private def box27702_6_gram31_run0 : Option (Grid 12) := box27702_6_gram31_run0Rows.map Grid.ofRows
private theorem box27702_6_gram31_run0_eq : (box27702_6_gram29_right.bind (run row27702Orientation.signs 14 0x42a7a263a65365b142b061b0b2603210a4b821b661b360b284b1b031)) = box27702_6_gram31_run0 := by decide +kernel

private theorem box27702_6_gram31_run : box27702_6_gram29_right.bind (run row27702Orientation.signs 14 0x42a7a263a65365b142b061b0b2603210a4b821b661b360b284b1b031) = box27702_6_gram31_run0 :=
  box27702_6_gram31_run0_eq

def box27702_6_gram31 : Tree 12 := .close 14 0x42a7a263a65365b142b061b0b2603210a4b821b661b360b284b1b031
private theorem box27702_6_gram31_checked : box27702_6_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram31_run (by decide +kernel)

def box27702_6_gram29 : Tree 12 := .split 14 0xb490b062608380918493918361839083809186b963b998b391b361b3 1 11 (73645499660436) box27702_6_gram30 box27702_6_gram31
private theorem box27702_6_gram29_checked : box27702_6_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram29_run box27702_6_gram29_left_eq box27702_6_gram29_right_eq box27702_6_gram30_checked box27702_6_gram31_checked

def box27702_6_gram27 : Tree 12 := .split 4 0x549043b150b1b031 3 11 (-142264473671066) box27702_6_gram28 box27702_6_gram29
private theorem box27702_6_gram27_checked : box27702_6_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram27_run box27702_6_gram27_left_eq box27702_6_gram27_right_eq box27702_6_gram28_checked box27702_6_gram29_checked

private def box27702_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram26_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_6_gram32_run0 : Option (Grid 12) := box27702_6_gram32_run0Rows.map Grid.ofRows
private theorem box27702_6_gram32_run0_eq : (box27702_6_gram26_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_6_gram32_run0 := by decide +kernel

private theorem box27702_6_gram32_run : box27702_6_gram26_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_6_gram32_run0 :=
  box27702_6_gram32_run0_eq

def box27702_6_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_6_gram32_checked : box27702_6_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram32_run (by decide +kernel)

def box27702_6_gram26 : Tree 12 := .split 3 0xa3b8a6b565b3 1 11 (84361777975328) box27702_6_gram27 box27702_6_gram32
private theorem box27702_6_gram26_checked : box27702_6_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram26_run box27702_6_gram26_left_eq box27702_6_gram26_right_eq box27702_6_gram27_checked box27702_6_gram32_checked

def box27702_6_gram24 : Tree 12 := .split 0 0x0 3 11 (-158713336927140) box27702_6_gram25 box27702_6_gram26
private theorem box27702_6_gram24_checked : box27702_6_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram24_run box27702_6_gram24_left_eq box27702_6_gram24_right_eq box27702_6_gram25_checked box27702_6_gram26_checked

def box27702_6_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (62929221345545) box27702_6_gram3 box27702_6_gram24
theorem box27702_6_gram2_checked : box27702_6_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram2_run box27702_6_gram2_left_eq box27702_6_gram2_right_eq box27702_6_gram3_checked box27702_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
