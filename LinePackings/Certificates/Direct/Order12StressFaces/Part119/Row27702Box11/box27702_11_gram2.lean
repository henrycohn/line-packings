module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_11_gram2_run0 : Option (Grid 12) := box27702_11_gram2_run0Rows.map Grid.ofRows
private theorem box27702_11_gram2_run0_eq : (box27702_11_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_11_gram2_run0 := by decide +kernel

private theorem box27702_11_gram2_run : box27702_11_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_11_gram2_run0 :=
  box27702_11_gram2_run0_eq

private def box27702_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram2_run0 0 0 1 11 (66051939989892) false).map Grid.toRows)
private def box27702_11_gram2_left : Option (Grid 12) := box27702_11_gram2_leftRows.map Grid.ofRows
private theorem box27702_11_gram2_left_eq : splitChild? row27702Orientation.signs box27702_11_gram2_run0 0 0 1 11 (66051939989892) false = box27702_11_gram2_left := by decide +kernel

private def box27702_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram2_run0 0 0 1 11 (66051939989892) true).map Grid.toRows)
private def box27702_11_gram2_right : Option (Grid 12) := box27702_11_gram2_rightRows.map Grid.ofRows
private theorem box27702_11_gram2_right_eq : splitChild? row27702Orientation.signs box27702_11_gram2_run0 0 0 1 11 (66051939989892) true = box27702_11_gram2_right := by decide +kernel

private theorem box27702_11_gram3_run : box27702_11_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram2_left

private def box27702_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram2_left 0 0 3 11 (-168433684032074) false).map Grid.toRows)
private def box27702_11_gram3_left : Option (Grid 12) := box27702_11_gram3_leftRows.map Grid.ofRows
private theorem box27702_11_gram3_left_eq : splitChild? row27702Orientation.signs box27702_11_gram2_left 0 0 3 11 (-168433684032074) false = box27702_11_gram3_left := by decide +kernel

private def box27702_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram2_left 0 0 3 11 (-168433684032074) true).map Grid.toRows)
private def box27702_11_gram3_right : Option (Grid 12) := box27702_11_gram3_rightRows.map Grid.ofRows
private theorem box27702_11_gram3_right_eq : splitChild? row27702Orientation.signs box27702_11_gram2_left 0 0 3 11 (-168433684032074) true = box27702_11_gram3_right := by decide +kernel

private def box27702_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53))).map Grid.toRows)
private def box27702_11_gram4_run0 : Option (Grid 12) := box27702_11_gram4_run0Rows.map Grid.ofRows
private theorem box27702_11_gram4_run0_eq : (box27702_11_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53)) = box27702_11_gram4_run0 := by decide +kernel

private theorem box27702_11_gram4_run : box27702_11_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53) = box27702_11_gram4_run0 :=
  box27702_11_gram4_run0_eq

def box27702_11_gram4 : Tree 12 := .close 3 0xb3a8a3b5ba53
private theorem box27702_11_gram4_checked : box27702_11_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram4_run (by decide +kernel)

private def box27702_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8))).map Grid.toRows)
private def box27702_11_gram5_run0 : Option (Grid 12) := box27702_11_gram5_run0Rows.map Grid.ofRows
private theorem box27702_11_gram5_run0_eq : (box27702_11_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8)) = box27702_11_gram5_run0 := by decide +kernel

private theorem box27702_11_gram5_run : box27702_11_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8) = box27702_11_gram5_run0 :=
  box27702_11_gram5_run0_eq

private def box27702_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_run0 0 0 1 11 (45773955197495) false).map Grid.toRows)
private def box27702_11_gram5_left : Option (Grid 12) := box27702_11_gram5_leftRows.map Grid.ofRows
private theorem box27702_11_gram5_left_eq : splitChild? row27702Orientation.signs box27702_11_gram5_run0 0 0 1 11 (45773955197495) false = box27702_11_gram5_left := by decide +kernel

private def box27702_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_run0 0 0 1 11 (45773955197495) true).map Grid.toRows)
private def box27702_11_gram5_right : Option (Grid 12) := box27702_11_gram5_rightRows.map Grid.ofRows
private theorem box27702_11_gram5_right_eq : splitChild? row27702Orientation.signs box27702_11_gram5_run0 0 0 1 11 (45773955197495) true = box27702_11_gram5_right := by decide +kernel

private theorem box27702_11_gram6_run : box27702_11_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram5_left

private def box27702_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_left 0 0 3 11 (-148539969037257) false).map Grid.toRows)
private def box27702_11_gram6_left : Option (Grid 12) := box27702_11_gram6_leftRows.map Grid.ofRows
private theorem box27702_11_gram6_left_eq : splitChild? row27702Orientation.signs box27702_11_gram5_left 0 0 3 11 (-148539969037257) false = box27702_11_gram6_left := by decide +kernel

private def box27702_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_left 0 0 3 11 (-148539969037257) true).map Grid.toRows)
private def box27702_11_gram6_right : Option (Grid 12) := box27702_11_gram6_rightRows.map Grid.ofRows
private theorem box27702_11_gram6_right_eq : splitChild? row27702Orientation.signs box27702_11_gram5_left 0 0 3 11 (-148539969037257) true = box27702_11_gram6_right := by decide +kernel

private def box27702_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram6_left.bind (run row27702Orientation.signs 22 0xb062a6b3a193ba83a983a083608380b186b9a3b8ba83b0839863809163b9a3b8a1b898b391b3ba83ba53b031))).map Grid.toRows)
private def box27702_11_gram7_run0 : Option (Grid 12) := box27702_11_gram7_run0Rows.map Grid.ofRows
private theorem box27702_11_gram7_run0_eq : (box27702_11_gram6_left.bind (run row27702Orientation.signs 22 0xb062a6b3a193ba83a983a083608380b186b9a3b8ba83b0839863809163b9a3b8a1b898b391b3ba83ba53b031)) = box27702_11_gram7_run0 := by decide +kernel

private theorem box27702_11_gram7_run : box27702_11_gram6_left.bind (run row27702Orientation.signs 22 0xb062a6b3a193ba83a983a083608380b186b9a3b8ba83b0839863809163b9a3b8a1b898b391b3ba83ba53b031) = box27702_11_gram7_run0 :=
  box27702_11_gram7_run0_eq

private def box27702_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram7_run0 0 0 1 11 (35634962801296) false).map Grid.toRows)
private def box27702_11_gram7_left : Option (Grid 12) := box27702_11_gram7_leftRows.map Grid.ofRows
private theorem box27702_11_gram7_left_eq : splitChild? row27702Orientation.signs box27702_11_gram7_run0 0 0 1 11 (35634962801296) false = box27702_11_gram7_left := by decide +kernel

private def box27702_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram7_run0 0 0 1 11 (35634962801296) true).map Grid.toRows)
private def box27702_11_gram7_right : Option (Grid 12) := box27702_11_gram7_rightRows.map Grid.ofRows
private theorem box27702_11_gram7_right_eq : splitChild? row27702Orientation.signs box27702_11_gram7_run0 0 0 1 11 (35634962801296) true = box27702_11_gram7_right := by decide +kernel

private def box27702_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram7_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031))).map Grid.toRows)
private def box27702_11_gram8_run0 : Option (Grid 12) := box27702_11_gram8_run0Rows.map Grid.ofRows
private theorem box27702_11_gram8_run0_eq : (box27702_11_gram7_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031)) = box27702_11_gram8_run0 := by decide +kernel

private theorem box27702_11_gram8_run : box27702_11_gram7_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031) = box27702_11_gram8_run0 :=
  box27702_11_gram8_run0_eq

private def box27702_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram8_run0 0 0 3 11 (-158486826534666) false).map Grid.toRows)
private def box27702_11_gram8_left : Option (Grid 12) := box27702_11_gram8_leftRows.map Grid.ofRows
private theorem box27702_11_gram8_left_eq : splitChild? row27702Orientation.signs box27702_11_gram8_run0 0 0 3 11 (-158486826534666) false = box27702_11_gram8_left := by decide +kernel

private def box27702_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram8_run0 0 0 3 11 (-158486826534666) true).map Grid.toRows)
private def box27702_11_gram8_right : Option (Grid 12) := box27702_11_gram8_rightRows.map Grid.ofRows
private theorem box27702_11_gram8_right_eq : splitChild? row27702Orientation.signs box27702_11_gram8_run0 0 0 3 11 (-158486826534666) true = box27702_11_gram8_right := by decide +kernel

private def box27702_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram8_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b142b1b26161b021b0b490b260321021b6a6b5a1b5a6b365b361b3ba8360b240b1b031))).map Grid.toRows)
private def box27702_11_gram9_run0 : Option (Grid 12) := box27702_11_gram9_run0Rows.map Grid.ofRows
private theorem box27702_11_gram9_run0_eq : (box27702_11_gram8_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b142b1b26161b021b0b490b260321021b6a6b5a1b5a6b365b361b3ba8360b240b1b031)) = box27702_11_gram9_run0 := by decide +kernel

private theorem box27702_11_gram9_run : box27702_11_gram8_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b142b1b26161b021b0b490b260321021b6a6b5a1b5a6b365b361b3ba8360b240b1b031) = box27702_11_gram9_run0 :=
  box27702_11_gram9_run0_eq

def box27702_11_gram9 : Tree 12 := .close 21 0x42a7a274a263a4b142b1b26161b021b0b490b260321021b6a6b5a1b5a6b365b361b3ba8360b240b1b031
private theorem box27702_11_gram9_checked : box27702_11_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram9_run (by decide +kernel)

private def box27702_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram8_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a263b06242b140b1b26121b0b490321032b992b6619340b1b261b490216061b991b361b3a49390836083986391b086b963b9a3b8a9b398b3a6b380b1b031))).map Grid.toRows)
private def box27702_11_gram10_run0 : Option (Grid 12) := box27702_11_gram10_run0Rows.map Grid.ofRows
private theorem box27702_11_gram10_run0_eq : (box27702_11_gram8_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a263b06242b140b1b26121b0b490321032b992b6619340b1b261b490216061b991b361b3a49390836083986391b086b963b9a3b8a9b398b3a6b380b1b031)) = box27702_11_gram10_run0 := by decide +kernel

private def box27702_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram10_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_11_gram10_run32 : Option (Grid 12) := box27702_11_gram10_run32Rows.map Grid.ofRows
private theorem box27702_11_gram10_run32_eq : (box27702_11_gram10_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_11_gram10_run32 := by decide +kernel

private theorem box27702_11_gram10_run : box27702_11_gram8_right.bind (run row27702Orientation.signs 34 0xb42042a7a274a263b06242b140b1b26121b0b490321032b992b6619340b1b261b490216061b991b361b3a49390836083986391b086b963b9a3b8a9b398b3a6b380b1b031) = box27702_11_gram10_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7a274a263b06242b140b1b26121b0b490321032b992b6619340b1b261b490216061b991b361b3a49390836083986391b086b963b9a3b8a9b398b3a6b380b1b031 box27702_11_gram10_run0_eq (box27702_11_gram10_run32_eq)

def box27702_11_gram10 : Tree 12 := .close 34 0xb42042a7a274a263b06242b140b1b26121b0b490321032b992b6619340b1b261b490216061b991b361b3a49390836083986391b086b963b9a3b8a9b398b3a6b380b1b031
private theorem box27702_11_gram10_checked : box27702_11_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram10_run (by decide +kernel)

def box27702_11_gram8 : Tree 12 := .split 5 0xb062608343b180b1b031 3 11 (-158486826534666) box27702_11_gram9 box27702_11_gram10
private theorem box27702_11_gram8_checked : box27702_11_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram8_run box27702_11_gram8_left_eq box27702_11_gram8_right_eq box27702_11_gram9_checked box27702_11_gram10_checked

private def box27702_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram7_right.bind (run row27702Orientation.signs 32 0x706270b476a3a673b762b7a17620b7a573947194709475a360b297a073a0706276a39083b490739480a3a05350b197a191b071a49083b062a6b5a1b565b391b380a3a4936083a953a05353b143b1a0b180b150b140b1b031))).map Grid.toRows)
private def box27702_11_gram11_run0 : Option (Grid 12) := box27702_11_gram11_run0Rows.map Grid.ofRows
private theorem box27702_11_gram11_run0_eq : (box27702_11_gram7_right.bind (run row27702Orientation.signs 32 0x706270b476a3a673b762b7a17620b7a573947194709475a360b297a073a0706276a39083b490739480a3a05350b197a191b071a49083b062a6b5a1b565b391b380a3a4936083a953a05353b143b1a0b180b150b140b1b031)) = box27702_11_gram11_run0 := by decide +kernel

private def box27702_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram11_run0.bind (run row27702Orientation.signs 12 0x706270b476a3a673b762b7a17620b7a573947194709475a3))).map Grid.toRows)
private def box27702_11_gram11_run32 : Option (Grid 12) := box27702_11_gram11_run32Rows.map Grid.ofRows
private theorem box27702_11_gram11_run32_eq : (box27702_11_gram11_run0.bind (run row27702Orientation.signs 12 0x706270b476a3a673b762b7a17620b7a573947194709475a3)) = box27702_11_gram11_run32 := by decide +kernel

private theorem box27702_11_gram11_run : box27702_11_gram7_right.bind (run row27702Orientation.signs 44 0x706270b476a3a673b762b7a17620b7a573947194709475a360b297a073a0706276a39083b490739480a3a05350b197a191b071a49083b062a6b5a1b565b391b380a3a4936083a953a05353b143b1a0b180b150b140b1b031) = box27702_11_gram11_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0x706270b476a3a673b762b7a17620b7a573947194709475a360b297a073a0706276a39083b490739480a3a05350b197a191b071a49083b062a6b5a1b565b391b380a3a4936083a953a05353b143b1a0b180b150b140b1b031 box27702_11_gram11_run0_eq (box27702_11_gram11_run32_eq)

def box27702_11_gram11 : Tree 12 := .close 44 0x706270b476a3a673b762b7a17620b7a573947194709475a360b297a073a0706276a39083b490739480a3a05350b197a191b071a49083b062a6b5a1b565b391b380a3a4936083a953a05353b143b1a0b180b150b140b1b031
private theorem box27702_11_gram11_checked : box27702_11_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram11_run (by decide +kernel)

def box27702_11_gram7 : Tree 12 := .split 22 0xb062a6b3a193ba83a983a083608380b186b9a3b8ba83b0839863809163b9a3b8a1b898b391b3ba83ba53b031 1 11 (35634962801296) box27702_11_gram8 box27702_11_gram11
private theorem box27702_11_gram7_checked : box27702_11_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram7_run box27702_11_gram7_left_eq box27702_11_gram7_right_eq box27702_11_gram8_checked box27702_11_gram11_checked

private def box27702_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram6_right.bind (run row27702Orientation.signs 7 0xb08361b38093a983918363b998b3))).map Grid.toRows)
private def box27702_11_gram12_run0 : Option (Grid 12) := box27702_11_gram12_run0Rows.map Grid.ofRows
private theorem box27702_11_gram12_run0_eq : (box27702_11_gram6_right.bind (run row27702Orientation.signs 7 0xb08361b38093a983918363b998b3)) = box27702_11_gram12_run0 := by decide +kernel

private theorem box27702_11_gram12_run : box27702_11_gram6_right.bind (run row27702Orientation.signs 7 0xb08361b38093a983918363b998b3) = box27702_11_gram12_run0 :=
  box27702_11_gram12_run0_eq

private def box27702_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram12_run0 0 0 1 11 (35634962801296) false).map Grid.toRows)
private def box27702_11_gram12_left : Option (Grid 12) := box27702_11_gram12_leftRows.map Grid.ofRows
private theorem box27702_11_gram12_left_eq : splitChild? row27702Orientation.signs box27702_11_gram12_run0 0 0 1 11 (35634962801296) false = box27702_11_gram12_left := by decide +kernel

private def box27702_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram12_run0 0 0 1 11 (35634962801296) true).map Grid.toRows)
private def box27702_11_gram12_right : Option (Grid 12) := box27702_11_gram12_rightRows.map Grid.ofRows
private theorem box27702_11_gram12_right_eq : splitChild? row27702Orientation.signs box27702_11_gram12_run0 0 0 1 11 (35634962801296) true = box27702_11_gram12_right := by decide +kernel

private def box27702_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram12_left.bind (run row27702Orientation.signs 32 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1b261923121b0321032b942a792b6a2838163613286b182b1b26121b0321032b992b6b26121b061b381936193b263b261321061b991b321b091b8a49343b1b031))).map Grid.toRows)
private def box27702_11_gram13_run0 : Option (Grid 12) := box27702_11_gram13_run0Rows.map Grid.ofRows
private theorem box27702_11_gram13_run0_eq : (box27702_11_gram12_left.bind (run row27702Orientation.signs 32 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1b261923121b0321032b942a792b6a2838163613286b182b1b26121b0321032b992b6b26121b061b381936193b263b261321061b991b321b091b8a49343b1b031)) = box27702_11_gram13_run0 := by decide +kernel

private def box27702_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram13_run0.bind (run row27702Orientation.signs 19 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1))).map Grid.toRows)
private def box27702_11_gram13_run32 : Option (Grid 12) := box27702_11_gram13_run32Rows.map Grid.ofRows
private theorem box27702_11_gram13_run32_eq : (box27702_11_gram13_run0.bind (run row27702Orientation.signs 19 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1)) = box27702_11_gram13_run32 := by decide +kernel

private theorem box27702_11_gram13_run : box27702_11_gram12_left.bind (run row27702Orientation.signs 51 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1b261923121b0321032b942a792b6a2838163613286b182b1b26121b0321032b992b6b26121b061b381936193b263b261321061b991b321b091b8a49343b1b031) = box27702_11_gram13_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1b261923121b0321032b942a792b6a2838163613286b182b1b26121b0321032b992b6b26121b061b381936193b263b261321061b991b321b091b8a49343b1b031 box27702_11_gram13_run0_eq (box27702_11_gram13_run32_eq)

def box27702_11_gram13 : Tree 12 := .close 51 0xa493a943a972a472974242b1b421432132b942a7a29792b6a27492b3a283a472974282b142b1b261923121b0321032b942a792b6a2838163613286b182b1b26121b0321032b992b6b26121b061b381936193b263b261321061b991b321b091b8a49343b1b031
private theorem box27702_11_gram13_checked : box27702_11_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram13_run (by decide +kernel)

private theorem box27702_11_gram14_run : box27702_11_gram12_right.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram12_right :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram12_right

private def box27702_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram12_right 0 0 3 11 (-138593111539849) false).map Grid.toRows)
private def box27702_11_gram14_left : Option (Grid 12) := box27702_11_gram14_leftRows.map Grid.ofRows
private theorem box27702_11_gram14_left_eq : splitChild? row27702Orientation.signs box27702_11_gram12_right 0 0 3 11 (-138593111539849) false = box27702_11_gram14_left := by decide +kernel

private def box27702_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram12_right 0 0 3 11 (-138593111539849) true).map Grid.toRows)
private def box27702_11_gram14_right : Option (Grid 12) := box27702_11_gram14_rightRows.map Grid.ofRows
private theorem box27702_11_gram14_right_eq : splitChild? row27702Orientation.signs box27702_11_gram12_right 0 0 3 11 (-138593111539849) true = box27702_11_gram14_right := by decide +kernel

private def box27702_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7a2b140b1b26121b0b49061b36193b261b0319031216061b991b361b3a493ba83a9839183b083608380b186b963b9a3b8a1b598b381b3ba83b083ba5343b1b031))).map Grid.toRows)
private def box27702_11_gram15_run0 : Option (Grid 12) := box27702_11_gram15_run0Rows.map Grid.ofRows
private theorem box27702_11_gram15_run0_eq : (box27702_11_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7a2b140b1b26121b0b49061b36193b261b0319031216061b991b361b3a493ba83a9839183b083608380b186b963b9a3b8a1b598b381b3ba83b083ba5343b1b031)) = box27702_11_gram15_run0 := by decide +kernel

private def box27702_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram15_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_11_gram15_run32 : Option (Grid 12) := box27702_11_gram15_run32Rows.map Grid.ofRows
private theorem box27702_11_gram15_run32_eq : (box27702_11_gram15_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_11_gram15_run32 := by decide +kernel

private theorem box27702_11_gram15_run : box27702_11_gram14_left.bind (run row27702Orientation.signs 34 0xb42042a7a2b140b1b26121b0b49061b36193b261b0319031216061b991b361b3a493ba83a9839183b083608380b186b963b9a3b8a1b598b381b3ba83b083ba5343b1b031) = box27702_11_gram15_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7a2b140b1b26121b0b49061b36193b261b0319031216061b991b361b3a493ba83a9839183b083608380b186b963b9a3b8a1b598b381b3ba83b083ba5343b1b031 box27702_11_gram15_run0_eq (box27702_11_gram15_run32_eq)

def box27702_11_gram15 : Tree 12 := .close 34 0xb42042a7a2b140b1b26121b0b49061b36193b261b0319031216061b991b361b3a493ba83a9839183b083608380b186b963b9a3b8a1b598b381b3ba83b083ba5343b1b031
private theorem box27702_11_gram15_checked : box27702_11_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram15_run (by decide +kernel)

private def box27702_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram14_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b142b132b1b26121b0b490a4903210a095a6b361b3b261a051903121b063b961b991b361b350b140b1b031))).map Grid.toRows)
private def box27702_11_gram16_run0 : Option (Grid 12) := box27702_11_gram16_run0Rows.map Grid.ofRows
private theorem box27702_11_gram16_run0_eq : (box27702_11_gram14_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b142b132b1b26121b0b490a4903210a095a6b361b3b261a051903121b063b961b991b361b350b140b1b031)) = box27702_11_gram16_run0 := by decide +kernel

private theorem box27702_11_gram16_run : box27702_11_gram14_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b142b132b1b26121b0b490a4903210a095a6b361b3b261a051903121b063b961b991b361b350b140b1b031) = box27702_11_gram16_run0 :=
  box27702_11_gram16_run0_eq

def box27702_11_gram16 : Tree 12 := .close 25 0x42a7a263a65365b142b132b1b26121b0b490a4903210a095a6b361b3b261a051903121b063b961b991b361b350b140b1b031
private theorem box27702_11_gram16_checked : box27702_11_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram16_run (by decide +kernel)

def box27702_11_gram14 : Tree 12 := .split 0 0x0 3 11 (-138593111539849) box27702_11_gram15 box27702_11_gram16
private theorem box27702_11_gram14_checked : box27702_11_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram14_run box27702_11_gram14_left_eq box27702_11_gram14_right_eq box27702_11_gram15_checked box27702_11_gram16_checked

def box27702_11_gram12 : Tree 12 := .split 7 0xb08361b38093a983918363b998b3 1 11 (35634962801296) box27702_11_gram13 box27702_11_gram14
private theorem box27702_11_gram12_checked : box27702_11_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram12_run box27702_11_gram12_left_eq box27702_11_gram12_right_eq box27702_11_gram13_checked box27702_11_gram14_checked

def box27702_11_gram6 : Tree 12 := .split 0 0x0 3 11 (-148539969037257) box27702_11_gram7 box27702_11_gram12
private theorem box27702_11_gram6_checked : box27702_11_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram6_run box27702_11_gram6_left_eq box27702_11_gram6_right_eq box27702_11_gram7_checked box27702_11_gram12_checked

private theorem box27702_11_gram17_run : box27702_11_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram5_right

private def box27702_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_right 0 0 3 11 (-148539969037257) false).map Grid.toRows)
private def box27702_11_gram17_left : Option (Grid 12) := box27702_11_gram17_leftRows.map Grid.ofRows
private theorem box27702_11_gram17_left_eq : splitChild? row27702Orientation.signs box27702_11_gram5_right 0 0 3 11 (-148539969037257) false = box27702_11_gram17_left := by decide +kernel

private def box27702_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram5_right 0 0 3 11 (-148539969037257) true).map Grid.toRows)
private def box27702_11_gram17_right : Option (Grid 12) := box27702_11_gram17_rightRows.map Grid.ofRows
private theorem box27702_11_gram17_right_eq : splitChild? row27702Orientation.signs box27702_11_gram5_right 0 0 3 11 (-148539969037257) true = box27702_11_gram17_right := by decide +kernel

private def box27702_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram17_left.bind (run row27702Orientation.signs 32 0x604242b16481b261b4902160b2406140642042a7a49384938193a983b0836083a26380914031321086b963b9a3b821b6a6b598b365b391b361b3ba83ba5360b243b1b031))).map Grid.toRows)
private def box27702_11_gram18_run0 : Option (Grid 12) := box27702_11_gram18_run0Rows.map Grid.ofRows
private theorem box27702_11_gram18_run0_eq : (box27702_11_gram17_left.bind (run row27702Orientation.signs 32 0x604242b16481b261b4902160b2406140642042a7a49384938193a983b0836083a26380914031321086b963b9a3b821b6a6b598b365b391b361b3ba83ba5360b243b1b031)) = box27702_11_gram18_run0 := by decide +kernel

private def box27702_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram18_run0.bind (run row27702Orientation.signs 2 0x604242b1))).map Grid.toRows)
private def box27702_11_gram18_run32 : Option (Grid 12) := box27702_11_gram18_run32Rows.map Grid.ofRows
private theorem box27702_11_gram18_run32_eq : (box27702_11_gram18_run0.bind (run row27702Orientation.signs 2 0x604242b1)) = box27702_11_gram18_run32 := by decide +kernel

private theorem box27702_11_gram18_run : box27702_11_gram17_left.bind (run row27702Orientation.signs 34 0x604242b16481b261b4902160b2406140642042a7a49384938193a983b0836083a26380914031321086b963b9a3b821b6a6b598b365b391b361b3ba83ba5360b243b1b031) = box27702_11_gram18_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x604242b16481b261b4902160b2406140642042a7a49384938193a983b0836083a26380914031321086b963b9a3b821b6a6b598b365b391b361b3ba83ba5360b243b1b031 box27702_11_gram18_run0_eq (box27702_11_gram18_run32_eq)

def box27702_11_gram18 : Tree 12 := .close 34 0x604242b16481b261b4902160b2406140642042a7a49384938193a983b0836083a26380914031321086b963b9a3b821b6a6b598b365b391b361b3ba83ba5360b243b1b031
private theorem box27702_11_gram18_checked : box27702_11_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram18_run (by decide +kernel)

private def box27702_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3))).map Grid.toRows)
private def box27702_11_gram19_run0 : Option (Grid 12) := box27702_11_gram19_run0Rows.map Grid.ofRows
private theorem box27702_11_gram19_run0_eq : (box27702_11_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3)) = box27702_11_gram19_run0 := by decide +kernel

private theorem box27702_11_gram19_run : box27702_11_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3) = box27702_11_gram19_run0 :=
  box27702_11_gram19_run0_eq

private def box27702_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram19_run0 0 0 1 11 (55912947593693) false).map Grid.toRows)
private def box27702_11_gram19_left : Option (Grid 12) := box27702_11_gram19_leftRows.map Grid.ofRows
private theorem box27702_11_gram19_left_eq : splitChild? row27702Orientation.signs box27702_11_gram19_run0 0 0 1 11 (55912947593693) false = box27702_11_gram19_left := by decide +kernel

private def box27702_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram19_run0 0 0 1 11 (55912947593693) true).map Grid.toRows)
private def box27702_11_gram19_right : Option (Grid 12) := box27702_11_gram19_rightRows.map Grid.ofRows
private theorem box27702_11_gram19_right_eq : splitChild? row27702Orientation.signs box27702_11_gram19_run0 0 0 1 11 (55912947593693) true = box27702_11_gram19_right := by decide +kernel

private def box27702_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031))).map Grid.toRows)
private def box27702_11_gram20_run0 : Option (Grid 12) := box27702_11_gram20_run0Rows.map Grid.ofRows
private theorem box27702_11_gram20_run0_eq : (box27702_11_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031)) = box27702_11_gram20_run0 := by decide +kernel

private theorem box27702_11_gram20_run : box27702_11_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031) = box27702_11_gram20_run0 :=
  box27702_11_gram20_run0_eq

private def box27702_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram20_run0 0 0 3 11 (-138593111539849) false).map Grid.toRows)
private def box27702_11_gram20_left : Option (Grid 12) := box27702_11_gram20_leftRows.map Grid.ofRows
private theorem box27702_11_gram20_left_eq : splitChild? row27702Orientation.signs box27702_11_gram20_run0 0 0 3 11 (-138593111539849) false = box27702_11_gram20_left := by decide +kernel

private def box27702_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram20_run0 0 0 3 11 (-138593111539849) true).map Grid.toRows)
private def box27702_11_gram20_right : Option (Grid 12) := box27702_11_gram20_rightRows.map Grid.ofRows
private theorem box27702_11_gram20_right_eq : splitChild? row27702Orientation.signs box27702_11_gram20_run0 0 0 3 11 (-138593111539849) true = box27702_11_gram20_right := by decide +kernel

private def box27702_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7a493b263a263b062b2613250521050b1216052b6a6b365b361b3ba8361836083b06286b963b9a9b8a3b898b3ba836083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_11_gram21_run0 : Option (Grid 12) := box27702_11_gram21_run0Rows.map Grid.ofRows
private theorem box27702_11_gram21_run0_eq : (box27702_11_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7a493b263a263b062b2613250521050b1216052b6a6b365b361b3ba8361836083b06286b963b9a9b8a3b898b3ba836083ba5360b243b180b1b031)) = box27702_11_gram21_run0 := by decide +kernel

private theorem box27702_11_gram21_run : box27702_11_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7a493b263a263b062b2613250521050b1216052b6a6b365b361b3ba8361836083b06286b963b9a9b8a3b898b3ba836083ba5360b243b180b1b031) = box27702_11_gram21_run0 :=
  box27702_11_gram21_run0_eq

def box27702_11_gram21 : Tree 12 := .close 31 0xb42042a7a493b263a263b062b2613250521050b1216052b6a6b365b361b3ba8361836083b06286b963b9a9b8a3b898b3ba836083ba5360b243b180b1b031
private theorem box27702_11_gram21_checked : box27702_11_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram21_run (by decide +kernel)

private def box27702_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram20_right.bind (run row27702Orientation.signs 30 0xb42042a7a493a2b1b261403121b061b3b26343b1b261b490321061b991b3a983908380b1403121b063b9a1b891b8a1b598b381b361b3ba8343b1b031))).map Grid.toRows)
private def box27702_11_gram22_run0 : Option (Grid 12) := box27702_11_gram22_run0Rows.map Grid.ofRows
private theorem box27702_11_gram22_run0_eq : (box27702_11_gram20_right.bind (run row27702Orientation.signs 30 0xb42042a7a493a2b1b261403121b061b3b26343b1b261b490321061b991b3a983908380b1403121b063b9a1b891b8a1b598b381b361b3ba8343b1b031)) = box27702_11_gram22_run0 := by decide +kernel

private theorem box27702_11_gram22_run : box27702_11_gram20_right.bind (run row27702Orientation.signs 30 0xb42042a7a493a2b1b261403121b061b3b26343b1b261b490321061b991b3a983908380b1403121b063b9a1b891b8a1b598b381b361b3ba8343b1b031) = box27702_11_gram22_run0 :=
  box27702_11_gram22_run0_eq

def box27702_11_gram22 : Tree 12 := .close 30 0xb42042a7a493a2b1b261403121b061b3b26343b1b261b490321061b991b3a983908380b1403121b063b9a1b891b8a1b598b381b361b3ba8343b1b031
private theorem box27702_11_gram22_checked : box27702_11_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram22_run (by decide +kernel)

def box27702_11_gram20 : Tree 12 := .split 5 0xb062608380b1b083b031 3 11 (-138593111539849) box27702_11_gram21 box27702_11_gram22
private theorem box27702_11_gram20_checked : box27702_11_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram20_run box27702_11_gram20_left_eq box27702_11_gram20_right_eq box27702_11_gram21_checked box27702_11_gram22_checked

private def box27702_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram19_right.bind (run row27702Orientation.signs 10 0x5490908380b150b1b062608343b180b1b041b031))).map Grid.toRows)
private def box27702_11_gram23_run0 : Option (Grid 12) := box27702_11_gram23_run0Rows.map Grid.ofRows
private theorem box27702_11_gram23_run0_eq : (box27702_11_gram19_right.bind (run row27702Orientation.signs 10 0x5490908380b150b1b062608343b180b1b041b031)) = box27702_11_gram23_run0 := by decide +kernel

private theorem box27702_11_gram23_run : box27702_11_gram19_right.bind (run row27702Orientation.signs 10 0x5490908380b150b1b062608343b180b1b041b031) = box27702_11_gram23_run0 :=
  box27702_11_gram23_run0_eq

private def box27702_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram23_run0 0 0 3 11 (-138593111539849) false).map Grid.toRows)
private def box27702_11_gram23_left : Option (Grid 12) := box27702_11_gram23_leftRows.map Grid.ofRows
private theorem box27702_11_gram23_left_eq : splitChild? row27702Orientation.signs box27702_11_gram23_run0 0 0 3 11 (-138593111539849) false = box27702_11_gram23_left := by decide +kernel

private def box27702_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram23_run0 0 0 3 11 (-138593111539849) true).map Grid.toRows)
private def box27702_11_gram23_right : Option (Grid 12) := box27702_11_gram23_rightRows.map Grid.ofRows
private theorem box27702_11_gram23_right_eq : splitChild? row27702Orientation.signs box27702_11_gram23_run0 0 0 3 11 (-138593111539849) true = box27702_11_gram23_right := by decide +kernel

private def box27702_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3))).map Grid.toRows)
private def box27702_11_gram24_run0 : Option (Grid 12) := box27702_11_gram24_run0Rows.map Grid.ofRows
private theorem box27702_11_gram24_run0_eq : (box27702_11_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3)) = box27702_11_gram24_run0 := by decide +kernel

private theorem box27702_11_gram24_run : box27702_11_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3) = box27702_11_gram24_run0 :=
  box27702_11_gram24_run0_eq

def box27702_11_gram24 : Tree 12 := .close 7 0x312032b992b6b263321021b661b3
private theorem box27702_11_gram24_checked : box27702_11_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram24_run (by decide +kernel)

private def box27702_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram23_right.bind (run row27702Orientation.signs 25 0xb062b24042a7a263a6535341325052b665b354b150b1534152b0b490b06254b1b490a4939083608386b963b9a9b898b380b3))).map Grid.toRows)
private def box27702_11_gram25_run0 : Option (Grid 12) := box27702_11_gram25_run0Rows.map Grid.ofRows
private theorem box27702_11_gram25_run0_eq : (box27702_11_gram23_right.bind (run row27702Orientation.signs 25 0xb062b24042a7a263a6535341325052b665b354b150b1534152b0b490b06254b1b490a4939083608386b963b9a9b898b380b3)) = box27702_11_gram25_run0 := by decide +kernel

private theorem box27702_11_gram25_run : box27702_11_gram23_right.bind (run row27702Orientation.signs 25 0xb062b24042a7a263a6535341325052b665b354b150b1534152b0b490b06254b1b490a4939083608386b963b9a9b898b380b3) = box27702_11_gram25_run0 :=
  box27702_11_gram25_run0_eq

def box27702_11_gram25 : Tree 12 := .close 25 0xb062b24042a7a263a6535341325052b665b354b150b1534152b0b490b06254b1b490a4939083608386b963b9a9b898b380b3
private theorem box27702_11_gram25_checked : box27702_11_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram25_run (by decide +kernel)

def box27702_11_gram23 : Tree 12 := .split 10 0x5490908380b150b1b062608343b180b1b041b031 3 11 (-138593111539849) box27702_11_gram24 box27702_11_gram25
private theorem box27702_11_gram23_checked : box27702_11_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram23_run box27702_11_gram23_left_eq box27702_11_gram23_right_eq box27702_11_gram24_checked box27702_11_gram25_checked

def box27702_11_gram19 : Tree 12 := .split 5 0x809186b963b998b391b3 1 11 (55912947593693) box27702_11_gram20 box27702_11_gram23
private theorem box27702_11_gram19_checked : box27702_11_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram19_run box27702_11_gram19_left_eq box27702_11_gram19_right_eq box27702_11_gram20_checked box27702_11_gram23_checked

def box27702_11_gram17 : Tree 12 := .split 0 0x0 3 11 (-148539969037257) box27702_11_gram18 box27702_11_gram19
private theorem box27702_11_gram17_checked : box27702_11_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram17_run box27702_11_gram17_left_eq box27702_11_gram17_right_eq box27702_11_gram18_checked box27702_11_gram19_checked

def box27702_11_gram5 : Tree 12 := .split 7 0xa6b565b382a39863a95363b9a3b8 1 11 (45773955197495) box27702_11_gram6 box27702_11_gram17
private theorem box27702_11_gram5_checked : box27702_11_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram5_run box27702_11_gram5_left_eq box27702_11_gram5_right_eq box27702_11_gram6_checked box27702_11_gram17_checked

def box27702_11_gram3 : Tree 12 := .split 0 0x0 3 11 (-168433684032074) box27702_11_gram4 box27702_11_gram5
private theorem box27702_11_gram3_checked : box27702_11_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram3_run box27702_11_gram3_left_eq box27702_11_gram3_right_eq box27702_11_gram4_checked box27702_11_gram5_checked

private def box27702_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram2_right.bind (run row27702Orientation.signs 4 0xa6b565b343b1b041))).map Grid.toRows)
private def box27702_11_gram26_run0 : Option (Grid 12) := box27702_11_gram26_run0Rows.map Grid.ofRows
private theorem box27702_11_gram26_run0_eq : (box27702_11_gram2_right.bind (run row27702Orientation.signs 4 0xa6b565b343b1b041)) = box27702_11_gram26_run0 := by decide +kernel

private theorem box27702_11_gram26_run : box27702_11_gram2_right.bind (run row27702Orientation.signs 4 0xa6b565b343b1b041) = box27702_11_gram26_run0 :=
  box27702_11_gram26_run0_eq

private def box27702_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram26_run0 0 0 3 11 (-155464391601840) false).map Grid.toRows)
private def box27702_11_gram26_left : Option (Grid 12) := box27702_11_gram26_leftRows.map Grid.ofRows
private theorem box27702_11_gram26_left_eq : splitChild? row27702Orientation.signs box27702_11_gram26_run0 0 0 3 11 (-155464391601840) false = box27702_11_gram26_left := by decide +kernel

private def box27702_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram26_run0 0 0 3 11 (-155464391601840) true).map Grid.toRows)
private def box27702_11_gram26_right : Option (Grid 12) := box27702_11_gram26_rightRows.map Grid.ofRows
private theorem box27702_11_gram26_right_eq : splitChild? row27702Orientation.signs box27702_11_gram26_run0 0 0 3 11 (-155464391601840) true = box27702_11_gram26_right := by decide +kernel

private def box27702_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram26_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_11_gram27_run0 : Option (Grid 12) := box27702_11_gram27_run0Rows.map Grid.ofRows
private theorem box27702_11_gram27_run0_eq : (box27702_11_gram26_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_11_gram27_run0 := by decide +kernel

private theorem box27702_11_gram27_run : box27702_11_gram26_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_11_gram27_run0 :=
  box27702_11_gram27_run0_eq

def box27702_11_gram27 : Tree 12 := .close 1 0xb031
private theorem box27702_11_gram27_checked : box27702_11_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram27_run (by decide +kernel)

private def box27702_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram26_right.bind (run row27702Orientation.signs 4 0x8091a3b898b391b3))).map Grid.toRows)
private def box27702_11_gram28_run0 : Option (Grid 12) := box27702_11_gram28_run0Rows.map Grid.ofRows
private theorem box27702_11_gram28_run0_eq : (box27702_11_gram26_right.bind (run row27702Orientation.signs 4 0x8091a3b898b391b3)) = box27702_11_gram28_run0 := by decide +kernel

private theorem box27702_11_gram28_run : box27702_11_gram26_right.bind (run row27702Orientation.signs 4 0x8091a3b898b391b3) = box27702_11_gram28_run0 :=
  box27702_11_gram28_run0_eq

private def box27702_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram28_run0 0 0 1 11 (86329924782289) false).map Grid.toRows)
private def box27702_11_gram28_left : Option (Grid 12) := box27702_11_gram28_leftRows.map Grid.ofRows
private theorem box27702_11_gram28_left_eq : splitChild? row27702Orientation.signs box27702_11_gram28_run0 0 0 1 11 (86329924782289) false = box27702_11_gram28_left := by decide +kernel

private def box27702_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram28_run0 0 0 1 11 (86329924782289) true).map Grid.toRows)
private def box27702_11_gram28_right : Option (Grid 12) := box27702_11_gram28_rightRows.map Grid.ofRows
private theorem box27702_11_gram28_right_eq : splitChild? row27702Orientation.signs box27702_11_gram28_run0 0 0 1 11 (86329924782289) true = box27702_11_gram28_right := by decide +kernel

private def box27702_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram28_left.bind (run row27702Orientation.signs 4 0x541060b250b1b031))).map Grid.toRows)
private def box27702_11_gram29_run0 : Option (Grid 12) := box27702_11_gram29_run0Rows.map Grid.ofRows
private theorem box27702_11_gram29_run0_eq : (box27702_11_gram28_left.bind (run row27702Orientation.signs 4 0x541060b250b1b031)) = box27702_11_gram29_run0 := by decide +kernel

private theorem box27702_11_gram29_run : box27702_11_gram28_left.bind (run row27702Orientation.signs 4 0x541060b250b1b031) = box27702_11_gram29_run0 :=
  box27702_11_gram29_run0_eq

private def box27702_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram29_run0 0 0 3 11 (-142055322822140) false).map Grid.toRows)
private def box27702_11_gram29_left : Option (Grid 12) := box27702_11_gram29_leftRows.map Grid.ofRows
private theorem box27702_11_gram29_left_eq : splitChild? row27702Orientation.signs box27702_11_gram29_run0 0 0 3 11 (-142055322822140) false = box27702_11_gram29_left := by decide +kernel

private def box27702_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram29_run0 0 0 3 11 (-142055322822140) true).map Grid.toRows)
private def box27702_11_gram29_right : Option (Grid 12) := box27702_11_gram29_rightRows.map Grid.ofRows
private theorem box27702_11_gram29_right_eq : splitChild? row27702Orientation.signs box27702_11_gram29_run0 0 0 3 11 (-142055322822140) true = box27702_11_gram29_right := by decide +kernel

private def box27702_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram29_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_11_gram30_run0 : Option (Grid 12) := box27702_11_gram30_run0Rows.map Grid.ofRows
private theorem box27702_11_gram30_run0_eq : (box27702_11_gram29_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_11_gram30_run0 := by decide +kernel

private theorem box27702_11_gram30_run : box27702_11_gram29_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_11_gram30_run0 :=
  box27702_11_gram30_run0_eq

def box27702_11_gram30 : Tree 12 := .close 1 0xb031
private theorem box27702_11_gram30_checked : box27702_11_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram30_run (by decide +kernel)

private def box27702_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram29_right.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a65365b1b261534132505210a4b852b665b3b06284b154b15341b490216061b38493819361839083608354b186b963b998b391b380b3b493ba83))).map Grid.toRows)
private def box27702_11_gram31_run0 : Option (Grid 12) := box27702_11_gram31_run0Rows.map Grid.ofRows
private theorem box27702_11_gram31_run0_eq : (box27702_11_gram29_right.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a65365b1b261534132505210a4b852b665b3b06284b154b15341b490216061b38493819361839083608354b186b963b998b391b380b3b493ba83)) = box27702_11_gram31_run0 := by decide +kernel

private def box27702_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram31_run0.bind (run row27702Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27702_11_gram31_run32 : Option (Grid 12) := box27702_11_gram31_run32Rows.map Grid.ofRows
private theorem box27702_11_gram31_run32_eq : (box27702_11_gram31_run0.bind (run row27702Orientation.signs 1 0xb420)) = box27702_11_gram31_run32 := by decide +kernel

private theorem box27702_11_gram31_run : box27702_11_gram29_right.bind (run row27702Orientation.signs 33 0xb42042a7b263a263a65365b1b261534132505210a4b852b665b3b06284b154b15341b490216061b38493819361839083608354b186b963b998b391b380b3b493ba83) = box27702_11_gram31_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb42042a7b263a263a65365b1b261534132505210a4b852b665b3b06284b154b15341b490216061b38493819361839083608354b186b963b998b391b380b3b493ba83 box27702_11_gram31_run0_eq (box27702_11_gram31_run32_eq)

def box27702_11_gram31 : Tree 12 := .close 33 0xb42042a7b263a263a65365b1b261534132505210a4b852b665b3b06284b154b15341b490216061b38493819361839083608354b186b963b998b391b380b3b493ba83
private theorem box27702_11_gram31_checked : box27702_11_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram31_run (by decide +kernel)

def box27702_11_gram29 : Tree 12 := .split 4 0x541060b250b1b031 3 11 (-142055322822140) box27702_11_gram30 box27702_11_gram31
private theorem box27702_11_gram29_checked : box27702_11_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram29_run box27702_11_gram29_left_eq box27702_11_gram29_right_eq box27702_11_gram30_checked box27702_11_gram31_checked

private def box27702_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram28_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_11_gram32_run0 : Option (Grid 12) := box27702_11_gram32_run0Rows.map Grid.ofRows
private theorem box27702_11_gram32_run0_eq : (box27702_11_gram28_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_11_gram32_run0 := by decide +kernel

private theorem box27702_11_gram32_run : box27702_11_gram28_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_11_gram32_run0 :=
  box27702_11_gram32_run0_eq

def box27702_11_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_11_gram32_checked : box27702_11_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram32_run (by decide +kernel)

def box27702_11_gram28 : Tree 12 := .split 4 0x8091a3b898b391b3 1 11 (86329924782289) box27702_11_gram29 box27702_11_gram32
private theorem box27702_11_gram28_checked : box27702_11_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram28_run box27702_11_gram28_left_eq box27702_11_gram28_right_eq box27702_11_gram29_checked box27702_11_gram32_checked

def box27702_11_gram26 : Tree 12 := .split 4 0xa6b565b343b1b041 3 11 (-155464391601840) box27702_11_gram27 box27702_11_gram28
private theorem box27702_11_gram26_checked : box27702_11_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram26_run box27702_11_gram26_left_eq box27702_11_gram26_right_eq box27702_11_gram27_checked box27702_11_gram28_checked

def box27702_11_gram2 : Tree 12 := .split 1 0xba53 1 11 (66051939989892) box27702_11_gram3 box27702_11_gram26
theorem box27702_11_gram2_checked : box27702_11_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram2_run box27702_11_gram2_left_eq box27702_11_gram2_right_eq box27702_11_gram3_checked box27702_11_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
