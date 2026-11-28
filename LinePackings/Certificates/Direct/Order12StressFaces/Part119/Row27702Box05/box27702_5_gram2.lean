module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_5_gram2_run0 : Option (Grid 12) := box27702_5_gram2_run0Rows.map Grid.ofRows
private theorem box27702_5_gram2_run0_eq : (box27702_5_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_5_gram2_run0 := by decide +kernel

private theorem box27702_5_gram2_run : box27702_5_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_5_gram2_run0 :=
  box27702_5_gram2_run0_eq

private def box27702_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_run0 0 0 1 11 (62299897151799) false).map Grid.toRows)
private def box27702_5_gram2_left : Option (Grid 12) := box27702_5_gram2_leftRows.map Grid.ofRows
private theorem box27702_5_gram2_left_eq : splitChild? row27702Orientation.signs box27702_5_gram2_run0 0 0 1 11 (62299897151799) false = box27702_5_gram2_left := by decide +kernel

private def box27702_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_run0 0 0 1 11 (62299897151799) true).map Grid.toRows)
private def box27702_5_gram2_right : Option (Grid 12) := box27702_5_gram2_rightRows.map Grid.ofRows
private theorem box27702_5_gram2_right_eq : splitChild? row27702Orientation.signs box27702_5_gram2_run0 0 0 1 11 (62299897151799) true = box27702_5_gram2_right := by decide +kernel

private theorem box27702_5_gram3_run : box27702_5_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram2_left

private def box27702_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_left 0 0 3 11 (-165628955677367) false).map Grid.toRows)
private def box27702_5_gram3_left : Option (Grid 12) := box27702_5_gram3_leftRows.map Grid.ofRows
private theorem box27702_5_gram3_left_eq : splitChild? row27702Orientation.signs box27702_5_gram2_left 0 0 3 11 (-165628955677367) false = box27702_5_gram3_left := by decide +kernel

private def box27702_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_left 0 0 3 11 (-165628955677367) true).map Grid.toRows)
private def box27702_5_gram3_right : Option (Grid 12) := box27702_5_gram3_rightRows.map Grid.ofRows
private theorem box27702_5_gram3_right_eq : splitChild? row27702Orientation.signs box27702_5_gram2_left 0 0 3 11 (-165628955677367) true = box27702_5_gram3_right := by decide +kernel

private def box27702_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram3_left.bind (run row27702Orientation.signs 32 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b391b361b3a493b193a1938193ba83a98391836183a0836083809153ba86b963b9a9b8a3b8a1b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5343b1))).map Grid.toRows)
private def box27702_5_gram4_run0 : Option (Grid 12) := box27702_5_gram4_run0Rows.map Grid.ofRows
private theorem box27702_5_gram4_run0_eq : (box27702_5_gram3_left.bind (run row27702Orientation.signs 32 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b391b361b3a493b193a1938193ba83a98391836183a0836083809153ba86b963b9a9b8a3b8a1b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5343b1)) = box27702_5_gram4_run0 := by decide +kernel

private def box27702_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram4_run0.bind (run row27702Orientation.signs 27 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b3))).map Grid.toRows)
private def box27702_5_gram4_run32 : Option (Grid 12) := box27702_5_gram4_run32Rows.map Grid.ofRows
private theorem box27702_5_gram4_run32_eq : (box27702_5_gram4_run0.bind (run row27702Orientation.signs 27 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b3)) = box27702_5_gram4_run32 := by decide +kernel

private theorem box27702_5_gram4_run : box27702_5_gram3_left.bind (run row27702Orientation.signs 59 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b391b361b3a493b193a1938193ba83a98391836183a0836083809153ba86b963b9a9b8a3b8a1b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5343b1) = box27702_5_gram4_run32 :=
  run_from_eq row27702Orientation.signs 32 27 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b391b361b3a493b193a1938193ba83a98391836183a0836083809153ba86b963b9a9b8a3b8a1b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5343b1 box27702_5_gram4_run0_eq (box27702_5_gram4_run32_eq)

def box27702_5_gram4 : Tree 12 := .close 59 0x20a77094a0749074a0b390839863a263b062706297a176a180314031321063b9a3b8a1b821b6a6b5b3a571a4a194a094a9b3a6b365b391b361b3a493b193a1938193ba83a98391836183a0836083809153ba86b963b9a9b8a3b8a1b8b3a598b391b3ba839183986363b9a3b8b3a898b3ba83ba5343b1
private theorem box27702_5_gram4_checked : box27702_5_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram4_run (by decide +kernel)

private def box27702_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8))).map Grid.toRows)
private def box27702_5_gram5_run0 : Option (Grid 12) := box27702_5_gram5_run0Rows.map Grid.ofRows
private theorem box27702_5_gram5_run0_eq : (box27702_5_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8)) = box27702_5_gram5_run0 := by decide +kernel

private theorem box27702_5_gram5_run : box27702_5_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8) = box27702_5_gram5_run0 :=
  box27702_5_gram5_run0_eq

private def box27702_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram5_run0 0 0 1 11 (40641725694742) false).map Grid.toRows)
private def box27702_5_gram5_left : Option (Grid 12) := box27702_5_gram5_leftRows.map Grid.ofRows
private theorem box27702_5_gram5_left_eq : splitChild? row27702Orientation.signs box27702_5_gram5_run0 0 0 1 11 (40641725694742) false = box27702_5_gram5_left := by decide +kernel

private def box27702_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram5_run0 0 0 1 11 (40641725694742) true).map Grid.toRows)
private def box27702_5_gram5_right : Option (Grid 12) := box27702_5_gram5_rightRows.map Grid.ofRows
private theorem box27702_5_gram5_right_eq : splitChild? row27702Orientation.signs box27702_5_gram5_run0 0 0 1 11 (40641725694742) true = box27702_5_gram5_right := by decide +kernel

private theorem box27702_5_gram6_run : box27702_5_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram5_left

private def box27702_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram5_left 0 0 3 11 (-145441184225995) false).map Grid.toRows)
private def box27702_5_gram6_left : Option (Grid 12) := box27702_5_gram6_leftRows.map Grid.ofRows
private theorem box27702_5_gram6_left_eq : splitChild? row27702Orientation.signs box27702_5_gram5_left 0 0 3 11 (-145441184225995) false = box27702_5_gram6_left := by decide +kernel

private def box27702_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram5_left 0 0 3 11 (-145441184225995) true).map Grid.toRows)
private def box27702_5_gram6_right : Option (Grid 12) := box27702_5_gram6_rightRows.map Grid.ofRows
private theorem box27702_5_gram6_right_eq : splitChild? row27702Orientation.signs box27702_5_gram5_left 0 0 3 11 (-145441184225995) true = box27702_5_gram6_right := by decide +kernel

private def box27702_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031))).map Grid.toRows)
private def box27702_5_gram7_run0 : Option (Grid 12) := box27702_5_gram7_run0Rows.map Grid.ofRows
private theorem box27702_5_gram7_run0_eq : (box27702_5_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031)) = box27702_5_gram7_run0 := by decide +kernel

private theorem box27702_5_gram7_run : box27702_5_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031) = box27702_5_gram7_run0 :=
  box27702_5_gram7_run0_eq

private def box27702_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram7_run0 0 0 1 11 (29812639966214) false).map Grid.toRows)
private def box27702_5_gram7_left : Option (Grid 12) := box27702_5_gram7_leftRows.map Grid.ofRows
private theorem box27702_5_gram7_left_eq : splitChild? row27702Orientation.signs box27702_5_gram7_run0 0 0 1 11 (29812639966214) false = box27702_5_gram7_left := by decide +kernel

private def box27702_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram7_run0 0 0 1 11 (29812639966214) true).map Grid.toRows)
private def box27702_5_gram7_right : Option (Grid 12) := box27702_5_gram7_rightRows.map Grid.ofRows
private theorem box27702_5_gram7_right_eq : splitChild? row27702Orientation.signs box27702_5_gram7_run0 0 0 1 11 (29812639966214) true = box27702_5_gram7_right := by decide +kernel

private def box27702_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram7_left.bind (run row27702Orientation.signs 26 0xb42142b021b0b240b42042a7a493a263b26121b04310321040b1b26121b06193b26161b991b391b021b0b062608343b180b1b031))).map Grid.toRows)
private def box27702_5_gram8_run0 : Option (Grid 12) := box27702_5_gram8_run0Rows.map Grid.ofRows
private theorem box27702_5_gram8_run0_eq : (box27702_5_gram7_left.bind (run row27702Orientation.signs 26 0xb42142b021b0b240b42042a7a493a263b26121b04310321040b1b26121b06193b26161b991b391b021b0b062608343b180b1b031)) = box27702_5_gram8_run0 := by decide +kernel

private theorem box27702_5_gram8_run : box27702_5_gram7_left.bind (run row27702Orientation.signs 26 0xb42142b021b0b240b42042a7a493a263b26121b04310321040b1b26121b06193b26161b991b391b021b0b062608343b180b1b031) = box27702_5_gram8_run0 :=
  box27702_5_gram8_run0_eq

def box27702_5_gram8 : Tree 12 := .close 26 0xb42142b021b0b240b42042a7a493a263b26121b04310321040b1b26121b06193b26161b991b391b021b0b062608343b180b1b031
private theorem box27702_5_gram8_checked : box27702_5_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram8_run (by decide +kernel)

private def box27702_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031))).map Grid.toRows)
private def box27702_5_gram9_run0 : Option (Grid 12) := box27702_5_gram9_run0Rows.map Grid.ofRows
private theorem box27702_5_gram9_run0_eq : (box27702_5_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031)) = box27702_5_gram9_run0 := by decide +kernel

private theorem box27702_5_gram9_run : box27702_5_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031) = box27702_5_gram9_run0 :=
  box27702_5_gram9_run0_eq

private def box27702_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram9_run0 0 0 3 11 (-155535069951681) false).map Grid.toRows)
private def box27702_5_gram9_left : Option (Grid 12) := box27702_5_gram9_leftRows.map Grid.ofRows
private theorem box27702_5_gram9_left_eq : splitChild? row27702Orientation.signs box27702_5_gram9_run0 0 0 3 11 (-155535069951681) false = box27702_5_gram9_left := by decide +kernel

private def box27702_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram9_run0 0 0 3 11 (-155535069951681) true).map Grid.toRows)
private def box27702_5_gram9_right : Option (Grid 12) := box27702_5_gram9_rightRows.map Grid.ofRows
private theorem box27702_5_gram9_right_eq : splitChild? row27702Orientation.signs box27702_5_gram9_run0 0 0 3 11 (-155535069951681) true = box27702_5_gram9_right := by decide +kernel

private def box27702_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram9_left.bind (run row27702Orientation.signs 17 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba83ba5360b2b031))).map Grid.toRows)
private def box27702_5_gram10_run0 : Option (Grid 12) := box27702_5_gram10_run0Rows.map Grid.ofRows
private theorem box27702_5_gram10_run0_eq : (box27702_5_gram9_left.bind (run row27702Orientation.signs 17 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba83ba5360b2b031)) = box27702_5_gram10_run0 := by decide +kernel

private theorem box27702_5_gram10_run : box27702_5_gram9_left.bind (run row27702Orientation.signs 17 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba83ba5360b2b031) = box27702_5_gram10_run0 :=
  box27702_5_gram10_run0_eq

def box27702_5_gram10 : Tree 12 := .close 17 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba83ba5360b2b031
private theorem box27702_5_gram10_checked : box27702_5_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram10_run (by decide +kernel)

private def box27702_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram9_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26340b14391b261b49063b961b9a3b898b3a6b391b361b3))).map Grid.toRows)
private def box27702_5_gram11_run0 : Option (Grid 12) := box27702_5_gram11_run0Rows.map Grid.ofRows
private theorem box27702_5_gram11_run0_eq : (box27702_5_gram9_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26340b14391b261b49063b961b9a3b898b3a6b391b361b3)) = box27702_5_gram11_run0 := by decide +kernel

private theorem box27702_5_gram11_run : box27702_5_gram9_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26340b14391b261b49063b961b9a3b898b3a6b391b361b3) = box27702_5_gram11_run0 :=
  box27702_5_gram11_run0_eq

def box27702_5_gram11 : Tree 12 := .close 16 0xb42042a7a493a983a26340b14391b261b49063b961b9a3b898b3a6b391b361b3
private theorem box27702_5_gram11_checked : box27702_5_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram11_run (by decide +kernel)

def box27702_5_gram9 : Tree 12 := .split 7 0x321091b021b0b062608380b1b031 3 11 (-155535069951681) box27702_5_gram10 box27702_5_gram11
private theorem box27702_5_gram9_checked : box27702_5_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram9_run box27702_5_gram9_left_eq box27702_5_gram9_right_eq box27702_5_gram10_checked box27702_5_gram11_checked

def box27702_5_gram7 : Tree 12 := .split 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031 1 11 (29812639966214) box27702_5_gram8 box27702_5_gram9
private theorem box27702_5_gram7_checked : box27702_5_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram7_run box27702_5_gram7_left_eq box27702_5_gram7_right_eq box27702_5_gram8_checked box27702_5_gram9_checked

private def box27702_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram6_right.bind (run row27702Orientation.signs 32 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1b2612130321032b992b68163613286b1b26121b0321032b992b68163b26121b061b36193b26121b086b961b991b361b3b03163b991b898b3a4b3ba83b04343b1))).map Grid.toRows)
private def box27702_5_gram12_run0 : Option (Grid 12) := box27702_5_gram12_run0Rows.map Grid.ofRows
private theorem box27702_5_gram12_run0_eq : (box27702_5_gram6_right.bind (run row27702Orientation.signs 32 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1b2612130321032b992b68163613286b1b26121b0321032b992b68163b26121b061b36193b26121b086b961b991b361b3b03163b991b898b3a4b3ba83b04343b1)) = box27702_5_gram12_run0 := by decide +kernel

private def box27702_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram12_run0.bind (run row27702Orientation.signs 17 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1))).map Grid.toRows)
private def box27702_5_gram12_run32 : Option (Grid 12) := box27702_5_gram12_run32Rows.map Grid.ofRows
private theorem box27702_5_gram12_run32_eq : (box27702_5_gram12_run0.bind (run row27702Orientation.signs 17 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1)) = box27702_5_gram12_run32 := by decide +kernel

private theorem box27702_5_gram12_run : box27702_5_gram6_right.bind (run row27702Orientation.signs 49 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1b2612130321032b992b68163613286b1b26121b0321032b992b68163b26121b061b36193b26121b086b961b991b361b3b03163b991b898b3a4b3ba83b04343b1) = box27702_5_gram12_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1b2612130321032b992b68163613286b1b26121b0321032b992b68163b26121b061b36193b26121b086b961b991b361b3b03163b991b898b3a4b3ba83b04343b1 box27702_5_gram12_run0_eq (box27702_5_gram12_run32_eq)

def box27702_5_gram12 : Tree 12 := .close 49 0x42a7a4b3a28343b282b142b1b2612130321032b942a792b6a2838163613286b182b1b2612130321032b992b68163613286b1b26121b0321032b992b68163b26121b061b36193b26121b086b961b991b361b3b03163b991b898b3a4b3ba83b04343b1
private theorem box27702_5_gram12_checked : box27702_5_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram12_run (by decide +kernel)

def box27702_5_gram6 : Tree 12 := .split 0 0x0 3 11 (-145441184225995) box27702_5_gram7 box27702_5_gram12
private theorem box27702_5_gram6_checked : box27702_5_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram6_run box27702_5_gram6_left_eq box27702_5_gram6_right_eq box27702_5_gram7_checked box27702_5_gram12_checked

private def box27702_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram5_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_5_gram13_run0 : Option (Grid 12) := box27702_5_gram13_run0Rows.map Grid.ofRows
private theorem box27702_5_gram13_run0_eq : (box27702_5_gram5_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_5_gram13_run0 := by decide +kernel

private theorem box27702_5_gram13_run : box27702_5_gram5_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_5_gram13_run0 :=
  box27702_5_gram13_run0_eq

private def box27702_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram13_run0 0 0 3 11 (-145441184225995) false).map Grid.toRows)
private def box27702_5_gram13_left : Option (Grid 12) := box27702_5_gram13_leftRows.map Grid.ofRows
private theorem box27702_5_gram13_left_eq : splitChild? row27702Orientation.signs box27702_5_gram13_run0 0 0 3 11 (-145441184225995) false = box27702_5_gram13_left := by decide +kernel

private def box27702_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram13_run0 0 0 3 11 (-145441184225995) true).map Grid.toRows)
private def box27702_5_gram13_right : Option (Grid 12) := box27702_5_gram13_rightRows.map Grid.ofRows
private theorem box27702_5_gram13_right_eq : splitChild? row27702Orientation.signs box27702_5_gram13_run0 0 0 3 11 (-145441184225995) true = box27702_5_gram13_right := by decide +kernel

private def box27702_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram13_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b062b2612160a6b3a493ba83a98361836083a65386b952b665b361b380a39863a053a091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031))).map Grid.toRows)
private def box27702_5_gram14_run0 : Option (Grid 12) := box27702_5_gram14_run0Rows.map Grid.ofRows
private theorem box27702_5_gram14_run0_eq : (box27702_5_gram13_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b062b2612160a6b3a493ba83a98361836083a65386b952b665b361b380a39863a053a091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031)) = box27702_5_gram14_run0 := by decide +kernel

private def box27702_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram14_run0.bind (run row27702Orientation.signs 6 0xb062b24042a7a263325050b1))).map Grid.toRows)
private def box27702_5_gram14_run32 : Option (Grid 12) := box27702_5_gram14_run32Rows.map Grid.ofRows
private theorem box27702_5_gram14_run32_eq : (box27702_5_gram14_run0.bind (run row27702Orientation.signs 6 0xb062b24042a7a263325050b1)) = box27702_5_gram14_run32 := by decide +kernel

private theorem box27702_5_gram14_run : box27702_5_gram13_left.bind (run row27702Orientation.signs 38 0xb062b24042a7a263325050b152b0b062b2612160a6b3a493ba83a98361836083a65386b952b665b361b380a39863a053a091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031) = box27702_5_gram14_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xb062b24042a7a263325050b152b0b062b2612160a6b3a493ba83a98361836083a65386b952b665b361b380a39863a053a091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031 box27702_5_gram14_run0_eq (box27702_5_gram14_run32_eq)

def box27702_5_gram14 : Tree 12 := .close 38 0xb062b24042a7a263325050b152b0b062b2612160a6b3a493ba83a98361836083a65386b952b665b361b380a39863a053a091a05163b9a9b8a3b8a1b598b391b3ba83ba5360b243b150b1b031
private theorem box27702_5_gram14_checked : box27702_5_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram14_run (by decide +kernel)

private def box27702_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram13_right.bind (run row27702Orientation.signs 5 0xb08386b9809363b998b3))).map Grid.toRows)
private def box27702_5_gram15_run0 : Option (Grid 12) := box27702_5_gram15_run0Rows.map Grid.ofRows
private theorem box27702_5_gram15_run0_eq : (box27702_5_gram13_right.bind (run row27702Orientation.signs 5 0xb08386b9809363b998b3)) = box27702_5_gram15_run0 := by decide +kernel

private theorem box27702_5_gram15_run : box27702_5_gram13_right.bind (run row27702Orientation.signs 5 0xb08386b9809363b998b3) = box27702_5_gram15_run0 :=
  box27702_5_gram15_run0_eq

private def box27702_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram15_run0 0 0 1 11 (51470811423270) false).map Grid.toRows)
private def box27702_5_gram15_left : Option (Grid 12) := box27702_5_gram15_leftRows.map Grid.ofRows
private theorem box27702_5_gram15_left_eq : splitChild? row27702Orientation.signs box27702_5_gram15_run0 0 0 1 11 (51470811423270) false = box27702_5_gram15_left := by decide +kernel

private def box27702_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram15_run0 0 0 1 11 (51470811423270) true).map Grid.toRows)
private def box27702_5_gram15_right : Option (Grid 12) := box27702_5_gram15_rightRows.map Grid.ofRows
private theorem box27702_5_gram15_right_eq : splitChild? row27702Orientation.signs box27702_5_gram15_run0 0 0 1 11 (51470811423270) true = box27702_5_gram15_right := by decide +kernel

private def box27702_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram15_left.bind (run row27702Orientation.signs 5 0x91b8a1b5b08380b1b031))).map Grid.toRows)
private def box27702_5_gram16_run0 : Option (Grid 12) := box27702_5_gram16_run0Rows.map Grid.ofRows
private theorem box27702_5_gram16_run0_eq : (box27702_5_gram15_left.bind (run row27702Orientation.signs 5 0x91b8a1b5b08380b1b031)) = box27702_5_gram16_run0 := by decide +kernel

private theorem box27702_5_gram16_run : box27702_5_gram15_left.bind (run row27702Orientation.signs 5 0x91b8a1b5b08380b1b031) = box27702_5_gram16_run0 :=
  box27702_5_gram16_run0_eq

private def box27702_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram16_run0 0 0 3 11 (-135347298500309) false).map Grid.toRows)
private def box27702_5_gram16_left : Option (Grid 12) := box27702_5_gram16_leftRows.map Grid.ofRows
private theorem box27702_5_gram16_left_eq : splitChild? row27702Orientation.signs box27702_5_gram16_run0 0 0 3 11 (-135347298500309) false = box27702_5_gram16_left := by decide +kernel

private def box27702_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram16_run0 0 0 3 11 (-135347298500309) true).map Grid.toRows)
private def box27702_5_gram16_right : Option (Grid 12) := box27702_5_gram16_rightRows.map Grid.ofRows
private theorem box27702_5_gram16_right_eq : splitChild? row27702Orientation.signs box27702_5_gram16_run0 0 0 3 11 (-135347298500309) true = box27702_5_gram16_right := by decide +kernel

private def box27702_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram16_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263a653b2615341321061b9a6b365b391b361b3a493ba83a98354b191b021b0b490549063b9a3b898b39083ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_5_gram17_run0 : Option (Grid 12) := box27702_5_gram17_run0Rows.map Grid.ofRows
private theorem box27702_5_gram17_run0_eq : (box27702_5_gram16_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263a653b2615341321061b9a6b365b391b361b3a493ba83a98354b191b021b0b490549063b9a3b898b39083ba5343b180b150b1b031)) = box27702_5_gram17_run0 := by decide +kernel

private theorem box27702_5_gram17_run : box27702_5_gram16_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263a653b2615341321061b9a6b365b391b361b3a493ba83a98354b191b021b0b490549063b9a3b898b39083ba5343b180b150b1b031) = box27702_5_gram17_run0 :=
  box27702_5_gram17_run0_eq

def box27702_5_gram17 : Tree 12 := .close 30 0xb42042a7b263a263a653b2615341321061b9a6b365b391b361b3a493ba83a98354b191b021b0b490549063b9a3b898b39083ba5343b180b150b1b031
private theorem box27702_5_gram17_checked : box27702_5_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram17_run (by decide +kernel)

private def box27702_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram16_right.bind (run row27702Orientation.signs 32 0x605465a364a354a3a653a453a643a472a63265b1a4b164b154b143b1a2b142b1ba816481b2613261ba5121b0b49054903210a1b861b384938193b2619031403121b0531063b961b998b3a6b391b361b343b150b1b031))).map Grid.toRows)
private def box27702_5_gram18_run0 : Option (Grid 12) := box27702_5_gram18_run0Rows.map Grid.ofRows
private theorem box27702_5_gram18_run0_eq : (box27702_5_gram16_right.bind (run row27702Orientation.signs 32 0x605465a364a354a3a653a453a643a472a63265b1a4b164b154b143b1a2b142b1ba816481b2613261ba5121b0b49054903210a1b861b384938193b2619031403121b0531063b961b998b3a6b391b361b343b150b1b031)) = box27702_5_gram18_run0 := by decide +kernel

private def box27702_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram18_run0.bind (run row27702Orientation.signs 11 0x605465a364a354a3a653a453a643a472a63265b1a4b1))).map Grid.toRows)
private def box27702_5_gram18_run32 : Option (Grid 12) := box27702_5_gram18_run32Rows.map Grid.ofRows
private theorem box27702_5_gram18_run32_eq : (box27702_5_gram18_run0.bind (run row27702Orientation.signs 11 0x605465a364a354a3a653a453a643a472a63265b1a4b1)) = box27702_5_gram18_run32 := by decide +kernel

private theorem box27702_5_gram18_run : box27702_5_gram16_right.bind (run row27702Orientation.signs 43 0x605465a364a354a3a653a453a643a472a63265b1a4b164b154b143b1a2b142b1ba816481b2613261ba5121b0b49054903210a1b861b384938193b2619031403121b0531063b961b998b3a6b391b361b343b150b1b031) = box27702_5_gram18_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x605465a364a354a3a653a453a643a472a63265b1a4b164b154b143b1a2b142b1ba816481b2613261ba5121b0b49054903210a1b861b384938193b2619031403121b0531063b961b998b3a6b391b361b343b150b1b031 box27702_5_gram18_run0_eq (box27702_5_gram18_run32_eq)

def box27702_5_gram18 : Tree 12 := .close 43 0x605465a364a354a3a653a453a643a472a63265b1a4b164b154b143b1a2b142b1ba816481b2613261ba5121b0b49054903210a1b861b384938193b2619031403121b0531063b961b998b3a6b391b361b343b150b1b031
private theorem box27702_5_gram18_checked : box27702_5_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram18_run (by decide +kernel)

def box27702_5_gram16 : Tree 12 := .split 5 0x91b8a1b5b08380b1b031 3 11 (-135347298500309) box27702_5_gram17 box27702_5_gram18
private theorem box27702_5_gram16_checked : box27702_5_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram16_run box27702_5_gram16_left_eq box27702_5_gram16_right_eq box27702_5_gram17_checked box27702_5_gram18_checked

private def box27702_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031))).map Grid.toRows)
private def box27702_5_gram19_run0 : Option (Grid 12) := box27702_5_gram19_run0Rows.map Grid.ofRows
private theorem box27702_5_gram19_run0_eq : (box27702_5_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031)) = box27702_5_gram19_run0 := by decide +kernel

private theorem box27702_5_gram19_run : box27702_5_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031) = box27702_5_gram19_run0 :=
  box27702_5_gram19_run0_eq

private def box27702_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram19_run0 0 0 3 11 (-135347298500309) false).map Grid.toRows)
private def box27702_5_gram19_left : Option (Grid 12) := box27702_5_gram19_leftRows.map Grid.ofRows
private theorem box27702_5_gram19_left_eq : splitChild? row27702Orientation.signs box27702_5_gram19_run0 0 0 3 11 (-135347298500309) false = box27702_5_gram19_left := by decide +kernel

private def box27702_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram19_run0 0 0 3 11 (-135347298500309) true).map Grid.toRows)
private def box27702_5_gram19_right : Option (Grid 12) := box27702_5_gram19_rightRows.map Grid.ofRows
private theorem box27702_5_gram19_right_eq : splitChild? row27702Orientation.signs box27702_5_gram19_run0 0 0 3 11 (-135347298500309) true = box27702_5_gram19_right := by decide +kernel

private def box27702_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram19_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653b062b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3ba53b06280b150b1b031))).map Grid.toRows)
private def box27702_5_gram20_run0 : Option (Grid 12) := box27702_5_gram20_run0Rows.map Grid.ofRows
private theorem box27702_5_gram20_run0_eq : (box27702_5_gram19_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653b062b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3ba53b06280b150b1b031)) = box27702_5_gram20_run0 := by decide +kernel

private theorem box27702_5_gram20_run : box27702_5_gram19_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653b062b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3ba53b06280b150b1b031) = box27702_5_gram20_run0 :=
  box27702_5_gram20_run0_eq

def box27702_5_gram20 : Tree 12 := .close 27 0xb42042a7a263a653b062b2612160325052b665b361b3a493a98361836083a95350b152b086b963b9a3b898b3ba53b06280b150b1b031
private theorem box27702_5_gram20_checked : box27702_5_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram20_run (by decide +kernel)

private def box27702_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram19_right.bind (run row27702Orientation.signs 26 0x42a7a4b3a263a65343b1a2b142b021b0b49032109083ba5380b1b2615341403121b063b9a1b561b598b365b381b361b343b1b031))).map Grid.toRows)
private def box27702_5_gram21_run0 : Option (Grid 12) := box27702_5_gram21_run0Rows.map Grid.ofRows
private theorem box27702_5_gram21_run0_eq : (box27702_5_gram19_right.bind (run row27702Orientation.signs 26 0x42a7a4b3a263a65343b1a2b142b021b0b49032109083ba5380b1b2615341403121b063b9a1b561b598b365b381b361b343b1b031)) = box27702_5_gram21_run0 := by decide +kernel

private theorem box27702_5_gram21_run : box27702_5_gram19_right.bind (run row27702Orientation.signs 26 0x42a7a4b3a263a65343b1a2b142b021b0b49032109083ba5380b1b2615341403121b063b9a1b561b598b365b381b361b343b1b031) = box27702_5_gram21_run0 :=
  box27702_5_gram21_run0_eq

def box27702_5_gram21 : Tree 12 := .close 26 0x42a7a4b3a263a65343b1a2b142b021b0b49032109083ba5380b1b2615341403121b063b9a1b561b598b365b381b361b343b1b031
private theorem box27702_5_gram21_checked : box27702_5_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram21_run (by decide +kernel)

def box27702_5_gram19 : Tree 12 := .split 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031 3 11 (-135347298500309) box27702_5_gram20 box27702_5_gram21
private theorem box27702_5_gram19_checked : box27702_5_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram19_run box27702_5_gram19_left_eq box27702_5_gram19_right_eq box27702_5_gram20_checked box27702_5_gram21_checked

def box27702_5_gram15 : Tree 12 := .split 5 0xb08386b9809363b998b3 1 11 (51470811423270) box27702_5_gram16 box27702_5_gram19
private theorem box27702_5_gram15_checked : box27702_5_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram15_run box27702_5_gram15_left_eq box27702_5_gram15_right_eq box27702_5_gram16_checked box27702_5_gram19_checked

def box27702_5_gram13 : Tree 12 := .split 1 0xb041 3 11 (-145441184225995) box27702_5_gram14 box27702_5_gram15
private theorem box27702_5_gram13_checked : box27702_5_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram13_run box27702_5_gram13_left_eq box27702_5_gram13_right_eq box27702_5_gram14_checked box27702_5_gram15_checked

def box27702_5_gram5 : Tree 12 := .split 5 0xa6b565b382a3a953a3b8 1 11 (40641725694742) box27702_5_gram6 box27702_5_gram13
private theorem box27702_5_gram5_checked : box27702_5_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram5_run box27702_5_gram5_left_eq box27702_5_gram5_right_eq box27702_5_gram6_checked box27702_5_gram13_checked

def box27702_5_gram3 : Tree 12 := .split 0 0x0 3 11 (-165628955677367) box27702_5_gram4 box27702_5_gram5
private theorem box27702_5_gram3_checked : box27702_5_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram3_run box27702_5_gram3_left_eq box27702_5_gram3_right_eq box27702_5_gram4_checked box27702_5_gram5_checked

private theorem box27702_5_gram22_run : box27702_5_gram2_right.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram2_right :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram2_right

private def box27702_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_right 0 0 3 11 (-158962668175100) false).map Grid.toRows)
private def box27702_5_gram22_left : Option (Grid 12) := box27702_5_gram22_leftRows.map Grid.ofRows
private theorem box27702_5_gram22_left_eq : splitChild? row27702Orientation.signs box27702_5_gram2_right 0 0 3 11 (-158962668175100) false = box27702_5_gram22_left := by decide +kernel

private def box27702_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram2_right 0 0 3 11 (-158962668175100) true).map Grid.toRows)
private def box27702_5_gram22_right : Option (Grid 12) := box27702_5_gram22_rightRows.map Grid.ofRows
private theorem box27702_5_gram22_right_eq : splitChild? row27702Orientation.signs box27702_5_gram2_right 0 0 3 11 (-158962668175100) true = box27702_5_gram22_right := by decide +kernel

private def box27702_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_5_gram23_run0 : Option (Grid 12) := box27702_5_gram23_run0Rows.map Grid.ofRows
private theorem box27702_5_gram23_run0_eq : (box27702_5_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_5_gram23_run0 := by decide +kernel

private theorem box27702_5_gram23_run : box27702_5_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_5_gram23_run0 :=
  box27702_5_gram23_run0_eq

def box27702_5_gram23 : Tree 12 := .close 1 0xb031
private theorem box27702_5_gram23_checked : box27702_5_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram23_run (by decide +kernel)

private def box27702_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram22_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3))).map Grid.toRows)
private def box27702_5_gram24_run0 : Option (Grid 12) := box27702_5_gram24_run0Rows.map Grid.ofRows
private theorem box27702_5_gram24_run0_eq : (box27702_5_gram22_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3)) = box27702_5_gram24_run0 := by decide +kernel

private theorem box27702_5_gram24_run : box27702_5_gram22_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3) = box27702_5_gram24_run0 :=
  box27702_5_gram24_run0_eq

private def box27702_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram24_run0 0 0 1 11 (83958068608856) false).map Grid.toRows)
private def box27702_5_gram24_left : Option (Grid 12) := box27702_5_gram24_leftRows.map Grid.ofRows
private theorem box27702_5_gram24_left_eq : splitChild? row27702Orientation.signs box27702_5_gram24_run0 0 0 1 11 (83958068608856) false = box27702_5_gram24_left := by decide +kernel

private def box27702_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram24_run0 0 0 1 11 (83958068608856) true).map Grid.toRows)
private def box27702_5_gram24_right : Option (Grid 12) := box27702_5_gram24_rightRows.map Grid.ofRows
private theorem box27702_5_gram24_right_eq : splitChild? row27702Orientation.signs box27702_5_gram24_run0 0 0 1 11 (83958068608856) true = box27702_5_gram24_right := by decide +kernel

private def box27702_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031))).map Grid.toRows)
private def box27702_5_gram25_run0 : Option (Grid 12) := box27702_5_gram25_run0Rows.map Grid.ofRows
private theorem box27702_5_gram25_run0_eq : (box27702_5_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031)) = box27702_5_gram25_run0 := by decide +kernel

private theorem box27702_5_gram25_run : box27702_5_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031) = box27702_5_gram25_run0 :=
  box27702_5_gram25_run0_eq

private def box27702_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram25_run0 0 0 3 11 (-142108040474862) false).map Grid.toRows)
private def box27702_5_gram25_left : Option (Grid 12) := box27702_5_gram25_leftRows.map Grid.ofRows
private theorem box27702_5_gram25_left_eq : splitChild? row27702Orientation.signs box27702_5_gram25_run0 0 0 3 11 (-142108040474862) false = box27702_5_gram25_left := by decide +kernel

private def box27702_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram25_run0 0 0 3 11 (-142108040474862) true).map Grid.toRows)
private def box27702_5_gram25_right : Option (Grid 12) := box27702_5_gram25_rightRows.map Grid.ofRows
private theorem box27702_5_gram25_right_eq : splitChild? row27702Orientation.signs box27702_5_gram25_run0 0 0 3 11 (-142108040474862) true = box27702_5_gram25_right := by decide +kernel

private def box27702_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram25_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_5_gram26_run0 : Option (Grid 12) := box27702_5_gram26_run0Rows.map Grid.ofRows
private theorem box27702_5_gram26_run0_eq : (box27702_5_gram25_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_5_gram26_run0 := by decide +kernel

private theorem box27702_5_gram26_run : box27702_5_gram25_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_5_gram26_run0 :=
  box27702_5_gram26_run0_eq

def box27702_5_gram26 : Tree 12 := .close 1 0xb031
private theorem box27702_5_gram26_checked : box27702_5_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram26_run (by decide +kernel)

private def box27702_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram25_right.bind (run row27702Orientation.signs 11 0xb0626083809184938193918386b963b998b391b3ba83))).map Grid.toRows)
private def box27702_5_gram27_run0 : Option (Grid 12) := box27702_5_gram27_run0Rows.map Grid.ofRows
private theorem box27702_5_gram27_run0_eq : (box27702_5_gram25_right.bind (run row27702Orientation.signs 11 0xb0626083809184938193918386b963b998b391b3ba83)) = box27702_5_gram27_run0 := by decide +kernel

private theorem box27702_5_gram27_run : box27702_5_gram25_right.bind (run row27702Orientation.signs 11 0xb0626083809184938193918386b963b998b391b3ba83) = box27702_5_gram27_run0 :=
  box27702_5_gram27_run0_eq

private def box27702_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram27_run0 0 0 1 11 (73128982880327) false).map Grid.toRows)
private def box27702_5_gram27_left : Option (Grid 12) := box27702_5_gram27_leftRows.map Grid.ofRows
private theorem box27702_5_gram27_left_eq : splitChild? row27702Orientation.signs box27702_5_gram27_run0 0 0 1 11 (73128982880327) false = box27702_5_gram27_left := by decide +kernel

private def box27702_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram27_run0 0 0 1 11 (73128982880327) true).map Grid.toRows)
private def box27702_5_gram27_right : Option (Grid 12) := box27702_5_gram27_rightRows.map Grid.ofRows
private theorem box27702_5_gram27_right_eq : splitChild? row27702Orientation.signs box27702_5_gram27_run0 0 0 1 11 (73128982880327) true = box27702_5_gram27_right := by decide +kernel

private def box27702_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram27_left.bind (run row27702Orientation.signs 23 0xb062b24042a7a263a253a4b85263b49032509083a65350b152b052b665b3b0625341608384b154b180b150b1b031))).map Grid.toRows)
private def box27702_5_gram28_run0 : Option (Grid 12) := box27702_5_gram28_run0Rows.map Grid.ofRows
private theorem box27702_5_gram28_run0_eq : (box27702_5_gram27_left.bind (run row27702Orientation.signs 23 0xb062b24042a7a263a253a4b85263b49032509083a65350b152b052b665b3b0625341608384b154b180b150b1b031)) = box27702_5_gram28_run0 := by decide +kernel

private theorem box27702_5_gram28_run : box27702_5_gram27_left.bind (run row27702Orientation.signs 23 0xb062b24042a7a263a253a4b85263b49032509083a65350b152b052b665b3b0625341608384b154b180b150b1b031) = box27702_5_gram28_run0 :=
  box27702_5_gram28_run0_eq

def box27702_5_gram28 : Tree 12 := .close 23 0xb062b24042a7a263a253a4b85263b49032509083a65350b152b052b665b3b0625341608384b154b180b150b1b031
private theorem box27702_5_gram28_checked : box27702_5_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram28_run (by decide +kernel)

private def box27702_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram27_right.bind (run row27702Orientation.signs 26 0x42a7a263a653a25365b1534152b042b061b0b490b2603210a4b821b661b3b49390836083846360b254b143b180b150b140b1b031))).map Grid.toRows)
private def box27702_5_gram29_run0 : Option (Grid 12) := box27702_5_gram29_run0Rows.map Grid.ofRows
private theorem box27702_5_gram29_run0_eq : (box27702_5_gram27_right.bind (run row27702Orientation.signs 26 0x42a7a263a653a25365b1534152b042b061b0b490b2603210a4b821b661b3b49390836083846360b254b143b180b150b140b1b031)) = box27702_5_gram29_run0 := by decide +kernel

private theorem box27702_5_gram29_run : box27702_5_gram27_right.bind (run row27702Orientation.signs 26 0x42a7a263a653a25365b1534152b042b061b0b490b2603210a4b821b661b3b49390836083846360b254b143b180b150b140b1b031) = box27702_5_gram29_run0 :=
  box27702_5_gram29_run0_eq

def box27702_5_gram29 : Tree 12 := .close 26 0x42a7a263a653a25365b1534152b042b061b0b490b2603210a4b821b661b3b49390836083846360b254b143b180b150b140b1b031
private theorem box27702_5_gram29_checked : box27702_5_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram29_run (by decide +kernel)

def box27702_5_gram27 : Tree 12 := .split 11 0xb0626083809184938193918386b963b998b391b3ba83 1 11 (73128982880327) box27702_5_gram28 box27702_5_gram29
private theorem box27702_5_gram27_checked : box27702_5_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram27_run box27702_5_gram27_left_eq box27702_5_gram27_right_eq box27702_5_gram28_checked box27702_5_gram29_checked

def box27702_5_gram25 : Tree 12 := .split 4 0x549043b150b1b031 3 11 (-142108040474862) box27702_5_gram26 box27702_5_gram27
private theorem box27702_5_gram25_checked : box27702_5_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram25_run box27702_5_gram25_left_eq box27702_5_gram25_right_eq box27702_5_gram26_checked box27702_5_gram27_checked

private def box27702_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram24_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_5_gram30_run0 : Option (Grid 12) := box27702_5_gram30_run0Rows.map Grid.ofRows
private theorem box27702_5_gram30_run0_eq : (box27702_5_gram24_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_5_gram30_run0 := by decide +kernel

private theorem box27702_5_gram30_run : box27702_5_gram24_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_5_gram30_run0 :=
  box27702_5_gram30_run0_eq

def box27702_5_gram30 : Tree 12 := .close 1 0xb031
private theorem box27702_5_gram30_checked : box27702_5_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram30_run (by decide +kernel)

def box27702_5_gram24 : Tree 12 := .split 3 0xa3b8a6b565b3 1 11 (83958068608856) box27702_5_gram25 box27702_5_gram30
private theorem box27702_5_gram24_checked : box27702_5_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram24_run box27702_5_gram24_left_eq box27702_5_gram24_right_eq box27702_5_gram25_checked box27702_5_gram30_checked

def box27702_5_gram22 : Tree 12 := .split 0 0x0 3 11 (-158962668175100) box27702_5_gram23 box27702_5_gram24
private theorem box27702_5_gram22_checked : box27702_5_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram22_run box27702_5_gram22_left_eq box27702_5_gram22_right_eq box27702_5_gram23_checked box27702_5_gram24_checked

def box27702_5_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (62299897151799) box27702_5_gram3 box27702_5_gram22
theorem box27702_5_gram2_checked : box27702_5_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram2_run box27702_5_gram2_left_eq box27702_5_gram2_right_eq box27702_5_gram3_checked box27702_5_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
