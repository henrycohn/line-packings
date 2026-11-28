module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

/-! # Gram checks for row 27702 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_3_gram2_run0 : Option (Grid 12) := box27702_3_gram2_run0Rows.map Grid.ofRows
private theorem box27702_3_gram2_run0_eq : (box27702_3_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_3_gram2_run0 := by decide +kernel

private theorem box27702_3_gram2_run : box27702_3_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_3_gram2_run0 :=
  box27702_3_gram2_run0_eq

private def box27702_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram2_run0 0 0 1 11 (61036999605240) false).map Grid.toRows)
private def box27702_3_gram2_left : Option (Grid 12) := box27702_3_gram2_leftRows.map Grid.ofRows
private theorem box27702_3_gram2_left_eq : splitChild? row27702Orientation.signs box27702_3_gram2_run0 0 0 1 11 (61036999605240) false = box27702_3_gram2_left := by decide +kernel

private def box27702_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram2_run0 0 0 1 11 (61036999605240) true).map Grid.toRows)
private def box27702_3_gram2_right : Option (Grid 12) := box27702_3_gram2_rightRows.map Grid.ofRows
private theorem box27702_3_gram2_right_eq : splitChild? row27702Orientation.signs box27702_3_gram2_run0 0 0 1 11 (61036999605240) true = box27702_3_gram2_right := by decide +kernel

private theorem box27702_3_gram3_run : box27702_3_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram2_left

private def box27702_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram2_left 0 0 3 11 (-164699247287208) false).map Grid.toRows)
private def box27702_3_gram3_left : Option (Grid 12) := box27702_3_gram3_leftRows.map Grid.ofRows
private theorem box27702_3_gram3_left_eq : splitChild? row27702Orientation.signs box27702_3_gram2_left 0 0 3 11 (-164699247287208) false = box27702_3_gram3_left := by decide +kernel

private def box27702_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram2_left 0 0 3 11 (-164699247287208) true).map Grid.toRows)
private def box27702_3_gram3_right : Option (Grid 12) := box27702_3_gram3_rightRows.map Grid.ofRows
private theorem box27702_3_gram3_right_eq : splitChild? row27702Orientation.signs box27702_3_gram2_left 0 0 3 11 (-164699247287208) true = box27702_3_gram3_right := by decide +kernel

private def box27702_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram3_left.bind (run row27702Orientation.signs 32 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091216065b391b361b3a4938193ba83a9839183618360839863a953809186b963b9a3b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5360b243b1b031))).map Grid.toRows)
private def box27702_3_gram4_run0 : Option (Grid 12) := box27702_3_gram4_run0Rows.map Grid.ofRows
private theorem box27702_3_gram4_run0_eq : (box27702_3_gram3_left.bind (run row27702Orientation.signs 32 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091216065b391b361b3a4938193ba83a9839183618360839863a953809186b963b9a3b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5360b243b1b031)) = box27702_3_gram4_run0 := by decide +kernel

private def box27702_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram4_run0.bind (run row27702Orientation.signs 14 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091))).map Grid.toRows)
private def box27702_3_gram4_run32 : Option (Grid 12) := box27702_3_gram4_run32Rows.map Grid.ofRows
private theorem box27702_3_gram4_run32_eq : (box27702_3_gram4_run0.bind (run row27702Orientation.signs 14 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091)) = box27702_3_gram4_run32 := by decide +kernel

private theorem box27702_3_gram4_run : box27702_3_gram3_left.bind (run row27702Orientation.signs 46 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091216065b391b361b3a4938193ba83a9839183618360839863a953809186b963b9a3b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5360b243b1b031) = box27702_3_gram4_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091216065b391b361b3a4938193ba83a9839183618360839863a953809186b963b9a3b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5360b243b1b031 box27702_3_gram4_run0_eq (box27702_3_gram4_run32_eq)

def box27702_3_gram4 : Tree 12 := .close 46 0xb062b24042a76083a263b062321086b963b9a3b8a6b5b3a598b38091216065b391b361b3a4938193ba83a9839183618360839863a953809186b963b9a3b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5360b243b1b031
private theorem box27702_3_gram4_checked : box27702_3_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram4_run (by decide +kernel)

private def box27702_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram3_right.bind (run row27702Orientation.signs 2 0x82a3a3b8))).map Grid.toRows)
private def box27702_3_gram5_run0 : Option (Grid 12) := box27702_3_gram5_run0Rows.map Grid.ofRows
private theorem box27702_3_gram5_run0_eq : (box27702_3_gram3_right.bind (run row27702Orientation.signs 2 0x82a3a3b8)) = box27702_3_gram5_run0 := by decide +kernel

private theorem box27702_3_gram5_run : box27702_3_gram3_right.bind (run row27702Orientation.signs 2 0x82a3a3b8) = box27702_3_gram5_run0 :=
  box27702_3_gram5_run0_eq

private def box27702_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_run0 0 0 1 11 (38932632380941) false).map Grid.toRows)
private def box27702_3_gram5_left : Option (Grid 12) := box27702_3_gram5_leftRows.map Grid.ofRows
private theorem box27702_3_gram5_left_eq : splitChild? row27702Orientation.signs box27702_3_gram5_run0 0 0 1 11 (38932632380941) false = box27702_3_gram5_left := by decide +kernel

private def box27702_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_run0 0 0 1 11 (38932632380941) true).map Grid.toRows)
private def box27702_3_gram5_right : Option (Grid 12) := box27702_3_gram5_rightRows.map Grid.ofRows
private theorem box27702_3_gram5_right_eq : splitChild? row27702Orientation.signs box27702_3_gram5_run0 0 0 1 11 (38932632380941) true = box27702_3_gram5_right := by decide +kernel

private theorem box27702_3_gram6_run : box27702_3_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram5_left

private def box27702_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_left 0 0 3 11 (-144416057547690) false).map Grid.toRows)
private def box27702_3_gram6_left : Option (Grid 12) := box27702_3_gram6_leftRows.map Grid.ofRows
private theorem box27702_3_gram6_left_eq : splitChild? row27702Orientation.signs box27702_3_gram5_left 0 0 3 11 (-144416057547690) false = box27702_3_gram6_left := by decide +kernel

private def box27702_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_left 0 0 3 11 (-144416057547690) true).map Grid.toRows)
private def box27702_3_gram6_right : Option (Grid 12) := box27702_3_gram6_rightRows.map Grid.ofRows
private theorem box27702_3_gram6_right_eq : splitChild? row27702Orientation.signs box27702_3_gram5_left 0 0 3 11 (-144416057547690) true = box27702_3_gram6_right := by decide +kernel

private def box27702_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram6_left.bind (run row27702Orientation.signs 22 0xb062608380b1b083a65386b9a3b8a6b365b361b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53b031))).map Grid.toRows)
private def box27702_3_gram7_run0 : Option (Grid 12) := box27702_3_gram7_run0Rows.map Grid.ofRows
private theorem box27702_3_gram7_run0_eq : (box27702_3_gram6_left.bind (run row27702Orientation.signs 22 0xb062608380b1b083a65386b9a3b8a6b365b361b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53b031)) = box27702_3_gram7_run0 := by decide +kernel

private theorem box27702_3_gram7_run : box27702_3_gram6_left.bind (run row27702Orientation.signs 22 0xb062608380b1b083a65386b9a3b8a6b365b361b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53b031) = box27702_3_gram7_run0 :=
  box27702_3_gram7_run0_eq

private def box27702_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram7_run0 0 0 1 11 (27880448768791) false).map Grid.toRows)
private def box27702_3_gram7_left : Option (Grid 12) := box27702_3_gram7_leftRows.map Grid.ofRows
private theorem box27702_3_gram7_left_eq : splitChild? row27702Orientation.signs box27702_3_gram7_run0 0 0 1 11 (27880448768791) false = box27702_3_gram7_left := by decide +kernel

private def box27702_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram7_run0 0 0 1 11 (27880448768791) true).map Grid.toRows)
private def box27702_3_gram7_right : Option (Grid 12) := box27702_3_gram7_rightRows.map Grid.ofRows
private theorem box27702_3_gram7_right_eq : splitChild? row27702Orientation.signs box27702_3_gram7_run0 0 0 1 11 (27880448768791) true = box27702_3_gram7_right := by decide +kernel

private def box27702_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram7_left.bind (run row27702Orientation.signs 22 0x42a7a493a26342b0321032b992b640b1b26121b0b490b26121b061b991b3b06243b191b0608380b140b1b031))).map Grid.toRows)
private def box27702_3_gram8_run0 : Option (Grid 12) := box27702_3_gram8_run0Rows.map Grid.ofRows
private theorem box27702_3_gram8_run0_eq : (box27702_3_gram7_left.bind (run row27702Orientation.signs 22 0x42a7a493a26342b0321032b992b640b1b26121b0b490b26121b061b991b3b06243b191b0608380b140b1b031)) = box27702_3_gram8_run0 := by decide +kernel

private theorem box27702_3_gram8_run : box27702_3_gram7_left.bind (run row27702Orientation.signs 22 0x42a7a493a26342b0321032b992b640b1b26121b0b490b26121b061b991b3b06243b191b0608380b140b1b031) = box27702_3_gram8_run0 :=
  box27702_3_gram8_run0_eq

def box27702_3_gram8 : Tree 12 := .close 22 0x42a7a493a26342b0321032b992b640b1b26121b0b490b26121b061b991b3b06243b191b0608380b140b1b031
private theorem box27702_3_gram8_checked : box27702_3_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram8_run (by decide +kernel)

private def box27702_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram7_right.bind (run row27702Orientation.signs 32 0xb26121b0b2406140642042a7a493a26360b240b1b26142b021b0b4904310321040b1b26121b0b49040b1b26121b0b490619340b191b0b06261b3608343b180b1b031))).map Grid.toRows)
private def box27702_3_gram9_run0 : Option (Grid 12) := box27702_3_gram9_run0Rows.map Grid.ofRows
private theorem box27702_3_gram9_run0_eq : (box27702_3_gram7_right.bind (run row27702Orientation.signs 32 0xb26121b0b2406140642042a7a493a26360b240b1b26142b021b0b4904310321040b1b26121b0b49040b1b26121b0b490619340b191b0b06261b3608343b180b1b031)) = box27702_3_gram9_run0 := by decide +kernel

private def box27702_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram9_run0.bind (run row27702Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27702_3_gram9_run32 : Option (Grid 12) := box27702_3_gram9_run32Rows.map Grid.ofRows
private theorem box27702_3_gram9_run32_eq : (box27702_3_gram9_run0.bind (run row27702Orientation.signs 1 0xb261)) = box27702_3_gram9_run32 := by decide +kernel

private theorem box27702_3_gram9_run : box27702_3_gram7_right.bind (run row27702Orientation.signs 33 0xb26121b0b2406140642042a7a493a26360b240b1b26142b021b0b4904310321040b1b26121b0b49040b1b26121b0b490619340b191b0b06261b3608343b180b1b031) = box27702_3_gram9_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb26121b0b2406140642042a7a493a26360b240b1b26142b021b0b4904310321040b1b26121b0b49040b1b26121b0b490619340b191b0b06261b3608343b180b1b031 box27702_3_gram9_run0_eq (box27702_3_gram9_run32_eq)

def box27702_3_gram9 : Tree 12 := .close 33 0xb26121b0b2406140642042a7a493a26360b240b1b26142b021b0b4904310321040b1b26121b0b49040b1b26121b0b490619340b191b0b06261b3608343b180b1b031
private theorem box27702_3_gram9_checked : box27702_3_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram9_run (by decide +kernel)

def box27702_3_gram7 : Tree 12 := .split 22 0xb062608380b1b083a65386b9a3b8a6b365b361b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53b031 1 11 (27880448768791) box27702_3_gram8 box27702_3_gram9
private theorem box27702_3_gram7_checked : box27702_3_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram7_run box27702_3_gram7_left_eq box27702_3_gram7_right_eq box27702_3_gram8_checked box27702_3_gram9_checked

private def box27702_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram6_right.bind (run row27702Orientation.signs 32 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a28382b142b132b1b2612130321032b991b892b68163613286b1b261326121b0321061b381936193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1))).map Grid.toRows)
private def box27702_3_gram10_run0 : Option (Grid 12) := box27702_3_gram10_run0Rows.map Grid.ofRows
private theorem box27702_3_gram10_run0_eq : (box27702_3_gram6_right.bind (run row27702Orientation.signs 32 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a28382b142b132b1b2612130321032b991b892b68163613286b1b261326121b0321061b381936193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1)) = box27702_3_gram10_run0 := by decide +kernel

private def box27702_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram10_run0.bind (run row27702Orientation.signs 16 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a283))).map Grid.toRows)
private def box27702_3_gram10_run32 : Option (Grid 12) := box27702_3_gram10_run32Rows.map Grid.ofRows
private theorem box27702_3_gram10_run32_eq : (box27702_3_gram10_run0.bind (run row27702Orientation.signs 16 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a283)) = box27702_3_gram10_run32 := by decide +kernel

private theorem box27702_3_gram10_run : box27702_3_gram6_right.bind (run row27702Orientation.signs 48 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a28382b142b132b1b2612130321032b991b892b68163613286b1b261326121b0321061b381936193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1) = box27702_3_gram10_run32 :=
  run_from_eq row27702Orientation.signs 32 16 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a28382b142b132b1b2612130321032b991b892b68163613286b1b261326121b0321061b381936193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1 box27702_3_gram10_run0_eq (box27702_3_gram10_run32_eq)

def box27702_3_gram10 : Tree 12 := .close 48 0x914343b291b2b492b39242b1b24192419231b4212130321032b942a792b6a28382b142b132b1b2612130321032b991b892b68163613286b1b261326121b0321061b381936193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1
private theorem box27702_3_gram10_checked : box27702_3_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram10_run (by decide +kernel)

def box27702_3_gram6 : Tree 12 := .split 0 0x0 3 11 (-144416057547690) box27702_3_gram7 box27702_3_gram10
private theorem box27702_3_gram6_checked : box27702_3_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram6_run box27702_3_gram6_left_eq box27702_3_gram6_right_eq box27702_3_gram7_checked box27702_3_gram10_checked

private theorem box27702_3_gram11_run : box27702_3_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram5_right

private def box27702_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_right 0 0 3 11 (-144416057547690) false).map Grid.toRows)
private def box27702_3_gram11_left : Option (Grid 12) := box27702_3_gram11_leftRows.map Grid.ofRows
private theorem box27702_3_gram11_left_eq : splitChild? row27702Orientation.signs box27702_3_gram5_right 0 0 3 11 (-144416057547690) false = box27702_3_gram11_left := by decide +kernel

private def box27702_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram5_right 0 0 3 11 (-144416057547690) true).map Grid.toRows)
private def box27702_3_gram11_right : Option (Grid 12) := box27702_3_gram11_rightRows.map Grid.ofRows
private theorem box27702_3_gram11_right_eq : splitChild? row27702Orientation.signs box27702_3_gram5_right 0 0 3 11 (-144416057547690) true = box27702_3_gram11_right := by decide +kernel

private def box27702_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram11_left.bind (run row27702Orientation.signs 29 0x52b050b1b062608380b1b06261836083809186b9a3b852b6a6b365b361b38193ba83a9839183986363b9a3b8a6b598b365b391b3ba83ba53b031))).map Grid.toRows)
private def box27702_3_gram12_run0 : Option (Grid 12) := box27702_3_gram12_run0Rows.map Grid.ofRows
private theorem box27702_3_gram12_run0_eq : (box27702_3_gram11_left.bind (run row27702Orientation.signs 29 0x52b050b1b062608380b1b06261836083809186b9a3b852b6a6b365b361b38193ba83a9839183986363b9a3b8a6b598b365b391b3ba83ba53b031)) = box27702_3_gram12_run0 := by decide +kernel

private theorem box27702_3_gram12_run : box27702_3_gram11_left.bind (run row27702Orientation.signs 29 0x52b050b1b062608380b1b06261836083809186b9a3b852b6a6b365b361b38193ba83a9839183986363b9a3b8a6b598b365b391b3ba83ba53b031) = box27702_3_gram12_run0 :=
  box27702_3_gram12_run0_eq

private def box27702_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram12_run0 0 0 1 11 (49984815993090) false).map Grid.toRows)
private def box27702_3_gram12_left : Option (Grid 12) := box27702_3_gram12_leftRows.map Grid.ofRows
private theorem box27702_3_gram12_left_eq : splitChild? row27702Orientation.signs box27702_3_gram12_run0 0 0 1 11 (49984815993090) false = box27702_3_gram12_left := by decide +kernel

private def box27702_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram12_run0 0 0 1 11 (49984815993090) true).map Grid.toRows)
private def box27702_3_gram12_right : Option (Grid 12) := box27702_3_gram12_rightRows.map Grid.ofRows
private theorem box27702_3_gram12_right_eq : splitChild? row27702Orientation.signs box27702_3_gram12_run0 0 0 1 11 (49984815993090) true = box27702_3_gram12_right := by decide +kernel

private def box27702_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram12_left.bind (run row27702Orientation.signs 18 0xb42042a7a493a263a953a65340b1b26161b021b0b490325060b243b150b1b261b03121b0))).map Grid.toRows)
private def box27702_3_gram13_run0 : Option (Grid 12) := box27702_3_gram13_run0Rows.map Grid.ofRows
private theorem box27702_3_gram13_run0_eq : (box27702_3_gram12_left.bind (run row27702Orientation.signs 18 0xb42042a7a493a263a953a65340b1b26161b021b0b490325060b243b150b1b261b03121b0)) = box27702_3_gram13_run0 := by decide +kernel

private theorem box27702_3_gram13_run : box27702_3_gram12_left.bind (run row27702Orientation.signs 18 0xb42042a7a493a263a953a65340b1b26161b021b0b490325060b243b150b1b261b03121b0) = box27702_3_gram13_run0 :=
  box27702_3_gram13_run0_eq

def box27702_3_gram13 : Tree 12 := .close 18 0xb42042a7a493a263a953a65340b1b26161b021b0b490325060b243b150b1b261b03121b0
private theorem box27702_3_gram13_checked : box27702_3_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram13_run (by decide +kernel)

private def box27702_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram12_right.bind (run row27702Orientation.signs 26 0xa493a963a653a643a472a63265b164b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b3908360b243b180b1b031))).map Grid.toRows)
private def box27702_3_gram14_run0 : Option (Grid 12) := box27702_3_gram14_run0Rows.map Grid.ofRows
private theorem box27702_3_gram14_run0_eq : (box27702_3_gram12_right.bind (run row27702Orientation.signs 26 0xa493a963a653a643a472a63265b164b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b3908360b243b180b1b031)) = box27702_3_gram14_run0 := by decide +kernel

private theorem box27702_3_gram14_run : box27702_3_gram12_right.bind (run row27702Orientation.signs 26 0xa493a963a653a643a472a63265b164b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b3908360b243b180b1b031) = box27702_3_gram14_run0 :=
  box27702_3_gram14_run0_eq

def box27702_3_gram14 : Tree 12 := .close 26 0xa493a963a653a643a472a63265b164b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b3908360b243b180b1b031
private theorem box27702_3_gram14_checked : box27702_3_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram14_run (by decide +kernel)

def box27702_3_gram12 : Tree 12 := .split 29 0x52b050b1b062608380b1b06261836083809186b9a3b852b6a6b365b361b38193ba83a9839183986363b9a3b8a6b598b365b391b3ba83ba53b031 1 11 (49984815993090) box27702_3_gram13 box27702_3_gram14
private theorem box27702_3_gram12_checked : box27702_3_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram12_run box27702_3_gram12_left_eq box27702_3_gram12_right_eq box27702_3_gram13_checked box27702_3_gram14_checked

private def box27702_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram11_right.bind (run row27702Orientation.signs 7 0xb083809386b963b9a6b598b365b3))).map Grid.toRows)
private def box27702_3_gram15_run0 : Option (Grid 12) := box27702_3_gram15_run0Rows.map Grid.ofRows
private theorem box27702_3_gram15_run0_eq : (box27702_3_gram11_right.bind (run row27702Orientation.signs 7 0xb083809386b963b9a6b598b365b3)) = box27702_3_gram15_run0 := by decide +kernel

private theorem box27702_3_gram15_run : box27702_3_gram11_right.bind (run row27702Orientation.signs 7 0xb083809386b963b9a6b598b365b3) = box27702_3_gram15_run0 :=
  box27702_3_gram15_run0_eq

private def box27702_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram15_run0 0 0 1 11 (49984815993090) false).map Grid.toRows)
private def box27702_3_gram15_left : Option (Grid 12) := box27702_3_gram15_leftRows.map Grid.ofRows
private theorem box27702_3_gram15_left_eq : splitChild? row27702Orientation.signs box27702_3_gram15_run0 0 0 1 11 (49984815993090) false = box27702_3_gram15_left := by decide +kernel

private def box27702_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram15_run0 0 0 1 11 (49984815993090) true).map Grid.toRows)
private def box27702_3_gram15_right : Option (Grid 12) := box27702_3_gram15_rightRows.map Grid.ofRows
private theorem box27702_3_gram15_right_eq : splitChild? row27702Orientation.signs box27702_3_gram15_run0 0 0 1 11 (49984815993090) true = box27702_3_gram15_right := by decide +kernel

private def box27702_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram15_left.bind (run row27702Orientation.signs 4 0x321091b021b0b031))).map Grid.toRows)
private def box27702_3_gram16_run0 : Option (Grid 12) := box27702_3_gram16_run0Rows.map Grid.ofRows
private theorem box27702_3_gram16_run0_eq : (box27702_3_gram15_left.bind (run row27702Orientation.signs 4 0x321091b021b0b031)) = box27702_3_gram16_run0 := by decide +kernel

private theorem box27702_3_gram16_run : box27702_3_gram15_left.bind (run row27702Orientation.signs 4 0x321091b021b0b031) = box27702_3_gram16_run0 :=
  box27702_3_gram16_run0_eq

private def box27702_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram16_run0 0 0 3 11 (-134274462677931) false).map Grid.toRows)
private def box27702_3_gram16_left : Option (Grid 12) := box27702_3_gram16_leftRows.map Grid.ofRows
private theorem box27702_3_gram16_left_eq : splitChild? row27702Orientation.signs box27702_3_gram16_run0 0 0 3 11 (-134274462677931) false = box27702_3_gram16_left := by decide +kernel

private def box27702_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram16_run0 0 0 3 11 (-134274462677931) true).map Grid.toRows)
private def box27702_3_gram16_right : Option (Grid 12) := box27702_3_gram16_rightRows.map Grid.ofRows
private theorem box27702_3_gram16_right_eq : splitChild? row27702Orientation.signs box27702_3_gram16_run0 0 0 3 11 (-134274462677931) true = box27702_3_gram16_right := by decide +kernel

private def box27702_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram16_left.bind (run row27702Orientation.signs 30 0x42a7a274a263a653a45365b154b143b1a2b142b1b261534121b0b490549061b9a3b8a1b565b3a4b391b361b3ba839083ba5343b180b150b140b1b031))).map Grid.toRows)
private def box27702_3_gram17_run0 : Option (Grid 12) := box27702_3_gram17_run0Rows.map Grid.ofRows
private theorem box27702_3_gram17_run0_eq : (box27702_3_gram16_left.bind (run row27702Orientation.signs 30 0x42a7a274a263a653a45365b154b143b1a2b142b1b261534121b0b490549061b9a3b8a1b565b3a4b391b361b3ba839083ba5343b180b150b140b1b031)) = box27702_3_gram17_run0 := by decide +kernel

private theorem box27702_3_gram17_run : box27702_3_gram16_left.bind (run row27702Orientation.signs 30 0x42a7a274a263a653a45365b154b143b1a2b142b1b261534121b0b490549061b9a3b8a1b565b3a4b391b361b3ba839083ba5343b180b150b140b1b031) = box27702_3_gram17_run0 :=
  box27702_3_gram17_run0_eq

def box27702_3_gram17 : Tree 12 := .close 30 0x42a7a274a263a653a45365b154b143b1a2b142b1b261534121b0b490549061b9a3b8a1b565b3a4b391b361b3ba839083ba5343b180b150b140b1b031
private theorem box27702_3_gram17_checked : box27702_3_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram17_run (by decide +kernel)

private def box27702_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram16_right.bind (run row27702Orientation.signs 19 0xb42042a7a2b3ba53a45354b1b26154b021b0531061b9a4b391b361b3ba8343b150b140b1b031))).map Grid.toRows)
private def box27702_3_gram18_run0 : Option (Grid 12) := box27702_3_gram18_run0Rows.map Grid.ofRows
private theorem box27702_3_gram18_run0_eq : (box27702_3_gram16_right.bind (run row27702Orientation.signs 19 0xb42042a7a2b3ba53a45354b1b26154b021b0531061b9a4b391b361b3ba8343b150b140b1b031)) = box27702_3_gram18_run0 := by decide +kernel

private theorem box27702_3_gram18_run : box27702_3_gram16_right.bind (run row27702Orientation.signs 19 0xb42042a7a2b3ba53a45354b1b26154b021b0531061b9a4b391b361b3ba8343b150b140b1b031) = box27702_3_gram18_run0 :=
  box27702_3_gram18_run0_eq

def box27702_3_gram18 : Tree 12 := .close 19 0xb42042a7a2b3ba53a45354b1b26154b021b0531061b9a4b391b361b3ba8343b150b140b1b031
private theorem box27702_3_gram18_checked : box27702_3_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram18_run (by decide +kernel)

def box27702_3_gram16 : Tree 12 := .split 4 0x321091b021b0b031 3 11 (-134274462677931) box27702_3_gram17 box27702_3_gram18
private theorem box27702_3_gram16_checked : box27702_3_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram16_run box27702_3_gram16_left_eq box27702_3_gram16_right_eq box27702_3_gram17_checked box27702_3_gram18_checked

private def box27702_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram15_right.bind (run row27702Orientation.signs 16 0x608380b1b062608380b15341b08354b180b18091549091b343b150b1b041b031))).map Grid.toRows)
private def box27702_3_gram19_run0 : Option (Grid 12) := box27702_3_gram19_run0Rows.map Grid.ofRows
private theorem box27702_3_gram19_run0_eq : (box27702_3_gram15_right.bind (run row27702Orientation.signs 16 0x608380b1b062608380b15341b08354b180b18091549091b343b150b1b041b031)) = box27702_3_gram19_run0 := by decide +kernel

private theorem box27702_3_gram19_run : box27702_3_gram15_right.bind (run row27702Orientation.signs 16 0x608380b1b062608380b15341b08354b180b18091549091b343b150b1b041b031) = box27702_3_gram19_run0 :=
  box27702_3_gram19_run0_eq

private def box27702_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram19_run0 0 0 3 11 (-134274462677931) false).map Grid.toRows)
private def box27702_3_gram19_left : Option (Grid 12) := box27702_3_gram19_leftRows.map Grid.ofRows
private theorem box27702_3_gram19_left_eq : splitChild? row27702Orientation.signs box27702_3_gram19_run0 0 0 3 11 (-134274462677931) false = box27702_3_gram19_left := by decide +kernel

private def box27702_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram19_run0 0 0 3 11 (-134274462677931) true).map Grid.toRows)
private def box27702_3_gram19_right : Option (Grid 12) := box27702_3_gram19_rightRows.map Grid.ofRows
private theorem box27702_3_gram19_right_eq : splitChild? row27702Orientation.signs box27702_3_gram19_run0 0 0 3 11 (-134274462677931) true = box27702_3_gram19_right := by decide +kernel

private def box27702_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7b263a263a653b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3b06280b150b1b031))).map Grid.toRows)
private def box27702_3_gram20_run0 : Option (Grid 12) := box27702_3_gram20_run0Rows.map Grid.ofRows
private theorem box27702_3_gram20_run0_eq : (box27702_3_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7b263a263a653b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3b06280b150b1b031)) = box27702_3_gram20_run0 := by decide +kernel

private theorem box27702_3_gram20_run : box27702_3_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7b263a263a653b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3b06280b150b1b031) = box27702_3_gram20_run0 :=
  box27702_3_gram20_run0_eq

def box27702_3_gram20 : Tree 12 := .close 26 0xb42042a7b263a263a653b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3b06280b150b1b031
private theorem box27702_3_gram20_checked : box27702_3_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram20_run (by decide +kernel)

private def box27702_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram19_right.bind (run row27702Orientation.signs 17 0x42a7a263a653a4b1a2b142b1b26121b0b490a1b561b565b3ba53905353b150b1b031))).map Grid.toRows)
private def box27702_3_gram21_run0 : Option (Grid 12) := box27702_3_gram21_run0Rows.map Grid.ofRows
private theorem box27702_3_gram21_run0_eq : (box27702_3_gram19_right.bind (run row27702Orientation.signs 17 0x42a7a263a653a4b1a2b142b1b26121b0b490a1b561b565b3ba53905353b150b1b031)) = box27702_3_gram21_run0 := by decide +kernel

private theorem box27702_3_gram21_run : box27702_3_gram19_right.bind (run row27702Orientation.signs 17 0x42a7a263a653a4b1a2b142b1b26121b0b490a1b561b565b3ba53905353b150b1b031) = box27702_3_gram21_run0 :=
  box27702_3_gram21_run0_eq

def box27702_3_gram21 : Tree 12 := .close 17 0x42a7a263a653a4b1a2b142b1b26121b0b490a1b561b565b3ba53905353b150b1b031
private theorem box27702_3_gram21_checked : box27702_3_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram21_run (by decide +kernel)

def box27702_3_gram19 : Tree 12 := .split 16 0x608380b1b062608380b15341b08354b180b18091549091b343b150b1b041b031 3 11 (-134274462677931) box27702_3_gram20 box27702_3_gram21
private theorem box27702_3_gram19_checked : box27702_3_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram19_run box27702_3_gram19_left_eq box27702_3_gram19_right_eq box27702_3_gram20_checked box27702_3_gram21_checked

def box27702_3_gram15 : Tree 12 := .split 7 0xb083809386b963b9a6b598b365b3 1 11 (49984815993090) box27702_3_gram16 box27702_3_gram19
private theorem box27702_3_gram15_checked : box27702_3_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram15_run box27702_3_gram15_left_eq box27702_3_gram15_right_eq box27702_3_gram16_checked box27702_3_gram19_checked

def box27702_3_gram11 : Tree 12 := .split 0 0x0 3 11 (-144416057547690) box27702_3_gram12 box27702_3_gram15
private theorem box27702_3_gram11_checked : box27702_3_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram11_run box27702_3_gram11_left_eq box27702_3_gram11_right_eq box27702_3_gram12_checked box27702_3_gram15_checked

def box27702_3_gram5 : Tree 12 := .split 2 0x82a3a3b8 1 11 (38932632380941) box27702_3_gram6 box27702_3_gram11
private theorem box27702_3_gram5_checked : box27702_3_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram5_run box27702_3_gram5_left_eq box27702_3_gram5_right_eq box27702_3_gram6_checked box27702_3_gram11_checked

def box27702_3_gram3 : Tree 12 := .split 0 0x0 3 11 (-164699247287208) box27702_3_gram4 box27702_3_gram5
private theorem box27702_3_gram3_checked : box27702_3_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram3_run box27702_3_gram3_left_eq box27702_3_gram3_right_eq box27702_3_gram4_checked box27702_3_gram5_checked

private def box27702_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram2_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031))).map Grid.toRows)
private def box27702_3_gram22_run0 : Option (Grid 12) := box27702_3_gram22_run0Rows.map Grid.ofRows
private theorem box27702_3_gram22_run0_eq : (box27702_3_gram2_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031)) = box27702_3_gram22_run0 := by decide +kernel

private theorem box27702_3_gram22_run : box27702_3_gram2_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031) = box27702_3_gram22_run0 :=
  box27702_3_gram22_run0_eq

private def box27702_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram22_run0 0 0 3 11 (-159427250870346) false).map Grid.toRows)
private def box27702_3_gram22_left : Option (Grid 12) := box27702_3_gram22_leftRows.map Grid.ofRows
private theorem box27702_3_gram22_left_eq : splitChild? row27702Orientation.signs box27702_3_gram22_run0 0 0 3 11 (-159427250870346) false = box27702_3_gram22_left := by decide +kernel

private def box27702_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram22_run0 0 0 3 11 (-159427250870346) true).map Grid.toRows)
private def box27702_3_gram22_right : Option (Grid 12) := box27702_3_gram22_rightRows.map Grid.ofRows
private theorem box27702_3_gram22_right_eq : splitChild? row27702Orientation.signs box27702_3_gram22_run0 0 0 3 11 (-159427250870346) true = box27702_3_gram22_right := by decide +kernel

private def box27702_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_3_gram23_run0 : Option (Grid 12) := box27702_3_gram23_run0Rows.map Grid.ofRows
private theorem box27702_3_gram23_run0_eq : (box27702_3_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_3_gram23_run0 := by decide +kernel

private theorem box27702_3_gram23_run : box27702_3_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_3_gram23_run0 :=
  box27702_3_gram23_run0_eq

def box27702_3_gram23 : Tree 12 := .close 1 0xb031
private theorem box27702_3_gram23_checked : box27702_3_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram23_run (by decide +kernel)

private def box27702_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram22_right.bind (run row27702Orientation.signs 7 0x63b9a9b8a3b8a6b598b365b391b3))).map Grid.toRows)
private def box27702_3_gram24_run0 : Option (Grid 12) := box27702_3_gram24_run0Rows.map Grid.ofRows
private theorem box27702_3_gram24_run0_eq : (box27702_3_gram22_right.bind (run row27702Orientation.signs 7 0x63b9a9b8a3b8a6b598b365b391b3)) = box27702_3_gram24_run0 := by decide +kernel

private theorem box27702_3_gram24_run : box27702_3_gram22_right.bind (run row27702Orientation.signs 7 0x63b9a9b8a3b8a6b598b365b391b3) = box27702_3_gram24_run0 :=
  box27702_3_gram24_run0_eq

private def box27702_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram24_run0 0 0 1 11 (83141366829539) false).map Grid.toRows)
private def box27702_3_gram24_left : Option (Grid 12) := box27702_3_gram24_leftRows.map Grid.ofRows
private theorem box27702_3_gram24_left_eq : splitChild? row27702Orientation.signs box27702_3_gram24_run0 0 0 1 11 (83141366829539) false = box27702_3_gram24_left := by decide +kernel

private def box27702_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram24_run0 0 0 1 11 (83141366829539) true).map Grid.toRows)
private def box27702_3_gram24_right : Option (Grid 12) := box27702_3_gram24_rightRows.map Grid.ofRows
private theorem box27702_3_gram24_right_eq : splitChild? row27702Orientation.signs box27702_3_gram24_run0 0 0 1 11 (83141366829539) true = box27702_3_gram24_right := by decide +kernel

private def box27702_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram24_left.bind (run row27702Orientation.signs 9 0xa091a095a953534154b1549043b150b1b031))).map Grid.toRows)
private def box27702_3_gram25_run0 : Option (Grid 12) := box27702_3_gram25_run0Rows.map Grid.ofRows
private theorem box27702_3_gram25_run0_eq : (box27702_3_gram24_left.bind (run row27702Orientation.signs 9 0xa091a095a953534154b1549043b150b1b031)) = box27702_3_gram25_run0 := by decide +kernel

private theorem box27702_3_gram25_run : box27702_3_gram24_left.bind (run row27702Orientation.signs 9 0xa091a095a953534154b1549043b150b1b031) = box27702_3_gram25_run0 :=
  box27702_3_gram25_run0_eq

private def box27702_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram25_run0 0 0 3 11 (-141780059339259) false).map Grid.toRows)
private def box27702_3_gram25_left : Option (Grid 12) := box27702_3_gram25_leftRows.map Grid.ofRows
private theorem box27702_3_gram25_left_eq : splitChild? row27702Orientation.signs box27702_3_gram25_run0 0 0 3 11 (-141780059339259) false = box27702_3_gram25_left := by decide +kernel

private def box27702_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram25_run0 0 0 3 11 (-141780059339259) true).map Grid.toRows)
private def box27702_3_gram25_right : Option (Grid 12) := box27702_3_gram25_rightRows.map Grid.ofRows
private theorem box27702_3_gram25_right_eq : splitChild? row27702Orientation.signs box27702_3_gram25_run0 0 0 3 11 (-141780059339259) true = box27702_3_gram25_right := by decide +kernel

private def box27702_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram25_left.bind (run row27702Orientation.signs 22 0x20b992b6b296b09692b3b083908360839863b2638063321086b921b698b361b380b380a3a05360b250b1b031))).map Grid.toRows)
private def box27702_3_gram26_run0 : Option (Grid 12) := box27702_3_gram26_run0Rows.map Grid.ofRows
private theorem box27702_3_gram26_run0_eq : (box27702_3_gram25_left.bind (run row27702Orientation.signs 22 0x20b992b6b296b09692b3b083908360839863b2638063321086b921b698b361b380b380a3a05360b250b1b031)) = box27702_3_gram26_run0 := by decide +kernel

private theorem box27702_3_gram26_run : box27702_3_gram25_left.bind (run row27702Orientation.signs 22 0x20b992b6b296b09692b3b083908360839863b2638063321086b921b698b361b380b380a3a05360b250b1b031) = box27702_3_gram26_run0 :=
  box27702_3_gram26_run0_eq

def box27702_3_gram26 : Tree 12 := .close 22 0x20b992b6b296b09692b3b083908360839863b2638063321086b921b698b361b380b380a3a05360b250b1b031
private theorem box27702_3_gram26_checked : box27702_3_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram26_run (by decide +kernel)

private def box27702_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram25_right.bind (run row27702Orientation.signs 13 0x52b050b1b0626183608352b686b365b38493809163b998b391b3))).map Grid.toRows)
private def box27702_3_gram27_run0 : Option (Grid 12) := box27702_3_gram27_run0Rows.map Grid.ofRows
private theorem box27702_3_gram27_run0_eq : (box27702_3_gram25_right.bind (run row27702Orientation.signs 13 0x52b050b1b0626183608352b686b365b38493809163b998b391b3)) = box27702_3_gram27_run0 := by decide +kernel

private theorem box27702_3_gram27_run : box27702_3_gram25_right.bind (run row27702Orientation.signs 13 0x52b050b1b0626183608352b686b365b38493809163b998b391b3) = box27702_3_gram27_run0 :=
  box27702_3_gram27_run0_eq

private def box27702_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram27_run0 0 0 1 11 (72089183217389) false).map Grid.toRows)
private def box27702_3_gram27_left : Option (Grid 12) := box27702_3_gram27_leftRows.map Grid.ofRows
private theorem box27702_3_gram27_left_eq : splitChild? row27702Orientation.signs box27702_3_gram27_run0 0 0 1 11 (72089183217389) false = box27702_3_gram27_left := by decide +kernel

private def box27702_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram27_run0 0 0 1 11 (72089183217389) true).map Grid.toRows)
private def box27702_3_gram27_right : Option (Grid 12) := box27702_3_gram27_rightRows.map Grid.ofRows
private theorem box27702_3_gram27_right_eq : splitChild? row27702Orientation.signs box27702_3_gram27_run0 0 0 1 11 (72089183217389) true = box27702_3_gram27_right := by decide +kernel

private def box27702_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram27_left.bind (run row27702Orientation.signs 9 0x50b152b0b0625341608354b180b150b1b031))).map Grid.toRows)
private def box27702_3_gram28_run0 : Option (Grid 12) := box27702_3_gram28_run0Rows.map Grid.ofRows
private theorem box27702_3_gram28_run0_eq : (box27702_3_gram27_left.bind (run row27702Orientation.signs 9 0x50b152b0b0625341608354b180b150b1b031)) = box27702_3_gram28_run0 := by decide +kernel

private theorem box27702_3_gram28_run : box27702_3_gram27_left.bind (run row27702Orientation.signs 9 0x50b152b0b0625341608354b180b150b1b031) = box27702_3_gram28_run0 :=
  box27702_3_gram28_run0_eq

private def box27702_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram28_run0 0 0 3 11 (-132956463573715) false).map Grid.toRows)
private def box27702_3_gram28_left : Option (Grid 12) := box27702_3_gram28_leftRows.map Grid.ofRows
private theorem box27702_3_gram28_left_eq : splitChild? row27702Orientation.signs box27702_3_gram28_run0 0 0 3 11 (-132956463573715) false = box27702_3_gram28_left := by decide +kernel

private def box27702_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram28_run0 0 0 3 11 (-132956463573715) true).map Grid.toRows)
private def box27702_3_gram28_right : Option (Grid 12) := box27702_3_gram28_rightRows.map Grid.ofRows
private theorem box27702_3_gram28_right_eq : splitChild? row27702Orientation.signs box27702_3_gram28_run0 0 0 3 11 (-132956463573715) true = box27702_3_gram28_right := by decide +kernel

private def box27702_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram28_left.bind (run row27702Orientation.signs 16 0x42a7a493a263a953a65395b065b042b0b490b2603250a3b8ba5360b250b1b031))).map Grid.toRows)
private def box27702_3_gram29_run0 : Option (Grid 12) := box27702_3_gram29_run0Rows.map Grid.ofRows
private theorem box27702_3_gram29_run0_eq : (box27702_3_gram28_left.bind (run row27702Orientation.signs 16 0x42a7a493a263a953a65395b065b042b0b490b2603250a3b8ba5360b250b1b031)) = box27702_3_gram29_run0 := by decide +kernel

private theorem box27702_3_gram29_run : box27702_3_gram28_left.bind (run row27702Orientation.signs 16 0x42a7a493a263a953a65395b065b042b0b490b2603250a3b8ba5360b250b1b031) = box27702_3_gram29_run0 :=
  box27702_3_gram29_run0_eq

def box27702_3_gram29 : Tree 12 := .close 16 0x42a7a493a263a953a65395b065b042b0b490b2603250a3b8ba5360b250b1b031
private theorem box27702_3_gram29_checked : box27702_3_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram29_run (by decide +kernel)

private def box27702_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3))).map Grid.toRows)
private def box27702_3_gram30_run0 : Option (Grid 12) := box27702_3_gram30_run0Rows.map Grid.ofRows
private theorem box27702_3_gram30_run0_eq : (box27702_3_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3)) = box27702_3_gram30_run0 := by decide +kernel

private theorem box27702_3_gram30_run : box27702_3_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3) = box27702_3_gram30_run0 :=
  box27702_3_gram30_run0_eq

def box27702_3_gram30 : Tree 12 := .close 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3
private theorem box27702_3_gram30_checked : box27702_3_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram30_run (by decide +kernel)

def box27702_3_gram28 : Tree 12 := .split 9 0x50b152b0b0625341608354b180b150b1b031 3 11 (-132956463573715) box27702_3_gram29 box27702_3_gram30
private theorem box27702_3_gram28_checked : box27702_3_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram28_run box27702_3_gram28_left_eq box27702_3_gram28_right_eq box27702_3_gram29_checked box27702_3_gram30_checked

private def box27702_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram27_right.bind (run row27702Orientation.signs 16 0xb42042a7b263a263a653a25365b1534152b03250a4b861b384b154b150b1b031))).map Grid.toRows)
private def box27702_3_gram31_run0 : Option (Grid 12) := box27702_3_gram31_run0Rows.map Grid.ofRows
private theorem box27702_3_gram31_run0_eq : (box27702_3_gram27_right.bind (run row27702Orientation.signs 16 0xb42042a7b263a263a653a25365b1534152b03250a4b861b384b154b150b1b031)) = box27702_3_gram31_run0 := by decide +kernel

private theorem box27702_3_gram31_run : box27702_3_gram27_right.bind (run row27702Orientation.signs 16 0xb42042a7b263a263a653a25365b1534152b03250a4b861b384b154b150b1b031) = box27702_3_gram31_run0 :=
  box27702_3_gram31_run0_eq

def box27702_3_gram31 : Tree 12 := .close 16 0xb42042a7b263a263a653a25365b1534152b03250a4b861b384b154b150b1b031
private theorem box27702_3_gram31_checked : box27702_3_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram31_run (by decide +kernel)

def box27702_3_gram27 : Tree 12 := .split 13 0x52b050b1b0626183608352b686b365b38493809163b998b391b3 1 11 (72089183217389) box27702_3_gram28 box27702_3_gram31
private theorem box27702_3_gram27_checked : box27702_3_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram27_run box27702_3_gram27_left_eq box27702_3_gram27_right_eq box27702_3_gram28_checked box27702_3_gram31_checked

def box27702_3_gram25 : Tree 12 := .split 9 0xa091a095a953534154b1549043b150b1b031 3 11 (-141780059339259) box27702_3_gram26 box27702_3_gram27
private theorem box27702_3_gram25_checked : box27702_3_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram25_run box27702_3_gram25_left_eq box27702_3_gram25_right_eq box27702_3_gram26_checked box27702_3_gram27_checked

private def box27702_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram24_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_3_gram32_run0 : Option (Grid 12) := box27702_3_gram32_run0Rows.map Grid.ofRows
private theorem box27702_3_gram32_run0_eq : (box27702_3_gram24_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_3_gram32_run0 := by decide +kernel

private theorem box27702_3_gram32_run : box27702_3_gram24_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_3_gram32_run0 :=
  box27702_3_gram32_run0_eq

def box27702_3_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_3_gram32_checked : box27702_3_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram32_run (by decide +kernel)

def box27702_3_gram24 : Tree 12 := .split 7 0x63b9a9b8a3b8a6b598b365b391b3 1 11 (83141366829539) box27702_3_gram25 box27702_3_gram32
private theorem box27702_3_gram24_checked : box27702_3_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram24_run box27702_3_gram24_left_eq box27702_3_gram24_right_eq box27702_3_gram25_checked box27702_3_gram32_checked

def box27702_3_gram22 : Tree 12 := .split 5 0xa051a1b550b1b041b031 3 11 (-159427250870346) box27702_3_gram23 box27702_3_gram24
private theorem box27702_3_gram22_checked : box27702_3_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram22_run box27702_3_gram22_left_eq box27702_3_gram22_right_eq box27702_3_gram23_checked box27702_3_gram24_checked

def box27702_3_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (61036999605240) box27702_3_gram3 box27702_3_gram22
theorem box27702_3_gram2_checked : box27702_3_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram2_run box27702_3_gram2_left_eq box27702_3_gram2_right_eq box27702_3_gram3_checked box27702_3_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
