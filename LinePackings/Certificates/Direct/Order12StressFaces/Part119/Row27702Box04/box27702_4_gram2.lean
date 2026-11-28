module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

/-! # Gram checks for row 27702 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_4_gram2_run0 : Option (Grid 12) := box27702_4_gram2_run0Rows.map Grid.ofRows
private theorem box27702_4_gram2_run0_eq : (box27702_4_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_4_gram2_run0 := by decide +kernel

private theorem box27702_4_gram2_run : box27702_4_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_4_gram2_run0 :=
  box27702_4_gram2_run0_eq

private def box27702_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_run0 0 0 1 11 (61669135916082) false).map Grid.toRows)
private def box27702_4_gram2_left : Option (Grid 12) := box27702_4_gram2_leftRows.map Grid.ofRows
private theorem box27702_4_gram2_left_eq : splitChild? row27702Orientation.signs box27702_4_gram2_run0 0 0 1 11 (61669135916082) false = box27702_4_gram2_left := by decide +kernel

private def box27702_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_run0 0 0 1 11 (61669135916082) true).map Grid.toRows)
private def box27702_4_gram2_right : Option (Grid 12) := box27702_4_gram2_rightRows.map Grid.ofRows
private theorem box27702_4_gram2_right_eq : splitChild? row27702Orientation.signs box27702_4_gram2_run0 0 0 1 11 (61669135916082) true = box27702_4_gram2_right := by decide +kernel

private theorem box27702_4_gram3_run : box27702_4_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram2_left

private def box27702_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_left 0 0 3 11 (-165163782314925) false).map Grid.toRows)
private def box27702_4_gram3_left : Option (Grid 12) := box27702_4_gram3_leftRows.map Grid.ofRows
private theorem box27702_4_gram3_left_eq : splitChild? row27702Orientation.signs box27702_4_gram2_left 0 0 3 11 (-165163782314925) false = box27702_4_gram3_left := by decide +kernel

private def box27702_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_left 0 0 3 11 (-165163782314925) true).map Grid.toRows)
private def box27702_4_gram3_right : Option (Grid 12) := box27702_4_gram3_rightRows.map Grid.ofRows
private theorem box27702_4_gram3_right_eq : splitChild? row27702Orientation.signs box27702_4_gram2_left 0 0 3 11 (-165163782314925) true = box27702_4_gram3_right := by decide +kernel

private def box27702_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram3_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a263b06263b9b3a5a6b3ba83a98360838091a3b8b3a598b386b391b3ba8363b9a3b8b3a8ba83ba5343b1b031))).map Grid.toRows)
private def box27702_4_gram4_run0 : Option (Grid 12) := box27702_4_gram4_run0Rows.map Grid.ofRows
private theorem box27702_4_gram4_run0_eq : (box27702_4_gram3_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a263b06263b9b3a5a6b3ba83a98360838091a3b8b3a598b386b391b3ba8363b9a3b8b3a8ba83ba5343b1b031)) = box27702_4_gram4_run0 := by decide +kernel

private theorem box27702_4_gram4_run : box27702_4_gram3_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a263b06263b9b3a5a6b3ba83a98360838091a3b8b3a598b386b391b3ba8363b9a3b8b3a8ba83ba5343b1b031) = box27702_4_gram4_run0 :=
  box27702_4_gram4_run0_eq

def box27702_4_gram4 : Tree 12 := .close 26 0xb062b24042a7a493a263b06263b9b3a5a6b3ba83a98360838091a3b8b3a598b386b391b3ba8363b9a3b8b3a8ba83ba5343b1b031
private theorem box27702_4_gram4_checked : box27702_4_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram4_run (by decide +kernel)

private def box27702_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram3_right.bind (run row27702Orientation.signs 4 0xa6b565b382a3a3b8))).map Grid.toRows)
private def box27702_4_gram5_run0 : Option (Grid 12) := box27702_4_gram5_run0Rows.map Grid.ofRows
private theorem box27702_4_gram5_run0_eq : (box27702_4_gram3_right.bind (run row27702Orientation.signs 4 0xa6b565b382a3a3b8)) = box27702_4_gram5_run0 := by decide +kernel

private theorem box27702_4_gram5_run : box27702_4_gram3_right.bind (run row27702Orientation.signs 4 0xa6b565b382a3a3b8) = box27702_4_gram5_run0 :=
  box27702_4_gram5_run0_eq

private def box27702_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_run0 0 0 1 11 (39787037921996) false).map Grid.toRows)
private def box27702_4_gram5_left : Option (Grid 12) := box27702_4_gram5_leftRows.map Grid.ofRows
private theorem box27702_4_gram5_left_eq : splitChild? row27702Orientation.signs box27702_4_gram5_run0 0 0 1 11 (39787037921996) false = box27702_4_gram5_left := by decide +kernel

private def box27702_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_run0 0 0 1 11 (39787037921996) true).map Grid.toRows)
private def box27702_4_gram5_right : Option (Grid 12) := box27702_4_gram5_rightRows.map Grid.ofRows
private theorem box27702_4_gram5_right_eq : splitChild? row27702Orientation.signs box27702_4_gram5_run0 0 0 1 11 (39787037921996) true = box27702_4_gram5_right := by decide +kernel

private theorem box27702_4_gram6_run : box27702_4_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram5_left

private def box27702_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_left 0 0 3 11 (-144928142135799) false).map Grid.toRows)
private def box27702_4_gram6_left : Option (Grid 12) := box27702_4_gram6_leftRows.map Grid.ofRows
private theorem box27702_4_gram6_left_eq : splitChild? row27702Orientation.signs box27702_4_gram5_left 0 0 3 11 (-144928142135799) false = box27702_4_gram6_left := by decide +kernel

private def box27702_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_left 0 0 3 11 (-144928142135799) true).map Grid.toRows)
private def box27702_4_gram6_right : Option (Grid 12) := box27702_4_gram6_rightRows.map Grid.ofRows
private theorem box27702_4_gram6_right_eq : splitChild? row27702Orientation.signs box27702_4_gram5_left 0 0 3 11 (-144928142135799) true = box27702_4_gram6_right := by decide +kernel

private def box27702_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031))).map Grid.toRows)
private def box27702_4_gram7_run0 : Option (Grid 12) := box27702_4_gram7_run0Rows.map Grid.ofRows
private theorem box27702_4_gram7_run0_eq : (box27702_4_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031)) = box27702_4_gram7_run0 := by decide +kernel

private theorem box27702_4_gram7_run : box27702_4_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031) = box27702_4_gram7_run0 :=
  box27702_4_gram7_run0_eq

private def box27702_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram7_run0 0 0 1 11 (28845988924953) false).map Grid.toRows)
private def box27702_4_gram7_left : Option (Grid 12) := box27702_4_gram7_leftRows.map Grid.ofRows
private theorem box27702_4_gram7_left_eq : splitChild? row27702Orientation.signs box27702_4_gram7_run0 0 0 1 11 (28845988924953) false = box27702_4_gram7_left := by decide +kernel

private def box27702_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram7_run0 0 0 1 11 (28845988924953) true).map Grid.toRows)
private def box27702_4_gram7_right : Option (Grid 12) := box27702_4_gram7_rightRows.map Grid.ofRows
private theorem box27702_4_gram7_right_eq : splitChild? row27702Orientation.signs box27702_4_gram7_run0 0 0 1 11 (28845988924953) true = box27702_4_gram7_right := by decide +kernel

private def box27702_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram7_left.bind (run row27702Orientation.signs 19 0x42a7a493a26342b121b03210b26121b06193b26121b061b991b3b06291b0608343b180b1b031))).map Grid.toRows)
private def box27702_4_gram8_run0 : Option (Grid 12) := box27702_4_gram8_run0Rows.map Grid.ofRows
private theorem box27702_4_gram8_run0_eq : (box27702_4_gram7_left.bind (run row27702Orientation.signs 19 0x42a7a493a26342b121b03210b26121b06193b26121b061b991b3b06291b0608343b180b1b031)) = box27702_4_gram8_run0 := by decide +kernel

private theorem box27702_4_gram8_run : box27702_4_gram7_left.bind (run row27702Orientation.signs 19 0x42a7a493a26342b121b03210b26121b06193b26121b061b991b3b06291b0608343b180b1b031) = box27702_4_gram8_run0 :=
  box27702_4_gram8_run0_eq

def box27702_4_gram8 : Tree 12 := .close 19 0x42a7a493a26342b121b03210b26121b06193b26121b061b991b3b06291b0608343b180b1b031
private theorem box27702_4_gram8_checked : box27702_4_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram8_run (by decide +kernel)

private def box27702_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031))).map Grid.toRows)
private def box27702_4_gram9_run0 : Option (Grid 12) := box27702_4_gram9_run0Rows.map Grid.ofRows
private theorem box27702_4_gram9_run0_eq : (box27702_4_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031)) = box27702_4_gram9_run0 := by decide +kernel

private theorem box27702_4_gram9_run : box27702_4_gram7_right.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031) = box27702_4_gram9_run0 :=
  box27702_4_gram9_run0_eq

private def box27702_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram9_run0 0 0 3 11 (-155045962225362) false).map Grid.toRows)
private def box27702_4_gram9_left : Option (Grid 12) := box27702_4_gram9_leftRows.map Grid.ofRows
private theorem box27702_4_gram9_left_eq : splitChild? row27702Orientation.signs box27702_4_gram9_run0 0 0 3 11 (-155045962225362) false = box27702_4_gram9_left := by decide +kernel

private def box27702_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram9_run0 0 0 3 11 (-155045962225362) true).map Grid.toRows)
private def box27702_4_gram9_right : Option (Grid 12) := box27702_4_gram9_rightRows.map Grid.ofRows
private theorem box27702_4_gram9_right_eq : splitChild? row27702Orientation.signs box27702_4_gram9_run0 0 0 3 11 (-155045962225362) true = box27702_4_gram9_right := by decide +kernel

private def box27702_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram9_left.bind (run row27702Orientation.signs 20 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba839083ba5360b280b140b1b031))).map Grid.toRows)
private def box27702_4_gram10_run0 : Option (Grid 12) := box27702_4_gram10_run0Rows.map Grid.ofRows
private theorem box27702_4_gram10_run0_eq : (box27702_4_gram9_left.bind (run row27702Orientation.signs 20 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba839083ba5360b280b140b1b031)) = box27702_4_gram10_run0 := by decide +kernel

private theorem box27702_4_gram10_run : box27702_4_gram9_left.bind (run row27702Orientation.signs 20 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba839083ba5360b280b140b1b031) = box27702_4_gram10_run0 :=
  box27702_4_gram10_run0_eq

def box27702_4_gram10 : Tree 12 := .close 20 0xa472a4b1a2b142b1b26161b021b0b490b260a1b821b6a1b561b3ba839083ba5360b280b140b1b031
private theorem box27702_4_gram10_checked : box27702_4_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram10_run (by decide +kernel)

private def box27702_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram9_right.bind (run row27702Orientation.signs 13 0xb42042a7a493a26343b140b14391b261b49063b961b9a3b891b3))).map Grid.toRows)
private def box27702_4_gram11_run0 : Option (Grid 12) := box27702_4_gram11_run0Rows.map Grid.ofRows
private theorem box27702_4_gram11_run0_eq : (box27702_4_gram9_right.bind (run row27702Orientation.signs 13 0xb42042a7a493a26343b140b14391b261b49063b961b9a3b891b3)) = box27702_4_gram11_run0 := by decide +kernel

private theorem box27702_4_gram11_run : box27702_4_gram9_right.bind (run row27702Orientation.signs 13 0xb42042a7a493a26343b140b14391b261b49063b961b9a3b891b3) = box27702_4_gram11_run0 :=
  box27702_4_gram11_run0_eq

def box27702_4_gram11 : Tree 12 := .close 13 0xb42042a7a493a26343b140b14391b261b49063b961b9a3b891b3
private theorem box27702_4_gram11_checked : box27702_4_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram11_run (by decide +kernel)

def box27702_4_gram9 : Tree 12 := .split 7 0x321091b021b0b062608380b1b031 3 11 (-155045962225362) box27702_4_gram10 box27702_4_gram11
private theorem box27702_4_gram9_checked : box27702_4_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram9_run box27702_4_gram9_left_eq box27702_4_gram9_right_eq box27702_4_gram10_checked box27702_4_gram11_checked

def box27702_4_gram7 : Tree 12 := .split 19 0xb062608380b1a6b3ba83a983b083a65386b9a3b865b361b38093ba83986363b998b3ba53b031 1 11 (28845988924953) box27702_4_gram8 box27702_4_gram9
private theorem box27702_4_gram7_checked : box27702_4_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram7_run box27702_4_gram7_left_eq box27702_4_gram7_right_eq box27702_4_gram8_checked box27702_4_gram9_checked

private def box27702_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram6_right.bind (run row27702Orientation.signs 32 0xb421213032b942a792b6a28382b142b1b2612130321032b992b681636132b26121b03210b26121b061b36193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1))).map Grid.toRows)
private def box27702_4_gram12_run0 : Option (Grid 12) := box27702_4_gram12_run0Rows.map Grid.ofRows
private theorem box27702_4_gram12_run0_eq : (box27702_4_gram6_right.bind (run row27702Orientation.signs 32 0xb421213032b942a792b6a28382b142b1b2612130321032b992b681636132b26121b03210b26121b061b36193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1)) = box27702_4_gram12_run0 := by decide +kernel

private def box27702_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram12_run0.bind (run row27702Orientation.signs 3 0xb421213032b9))).map Grid.toRows)
private def box27702_4_gram12_run32 : Option (Grid 12) := box27702_4_gram12_run32Rows.map Grid.ofRows
private theorem box27702_4_gram12_run32_eq : (box27702_4_gram12_run0.bind (run row27702Orientation.signs 3 0xb421213032b9)) = box27702_4_gram12_run32 := by decide +kernel

private theorem box27702_4_gram12_run : box27702_4_gram6_right.bind (run row27702Orientation.signs 35 0xb421213032b942a792b6a28382b142b1b2612130321032b992b681636132b26121b03210b26121b061b36193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1) = box27702_4_gram12_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xb421213032b942a792b6a28382b142b1b2612130321032b992b681636132b26121b03210b26121b061b36193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1 box27702_4_gram12_run0_eq (box27702_4_gram12_run32_eq)

def box27702_4_gram12 : Tree 12 := .close 35 0xb421213032b942a792b6a28382b142b1b2612130321032b992b681636132b26121b03210b26121b061b36193b26121b061b991b361b3b03163b991b898b3a4b3ba83b04343b1
private theorem box27702_4_gram12_checked : box27702_4_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram12_run (by decide +kernel)

def box27702_4_gram6 : Tree 12 := .split 0 0x0 3 11 (-144928142135799) box27702_4_gram7 box27702_4_gram12
private theorem box27702_4_gram6_checked : box27702_4_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram6_run box27702_4_gram6_left_eq box27702_4_gram6_right_eq box27702_4_gram7_checked box27702_4_gram12_checked

private theorem box27702_4_gram13_run : box27702_4_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram5_right

private def box27702_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_right 0 0 3 11 (-144928142135799) false).map Grid.toRows)
private def box27702_4_gram13_left : Option (Grid 12) := box27702_4_gram13_leftRows.map Grid.ofRows
private theorem box27702_4_gram13_left_eq : splitChild? row27702Orientation.signs box27702_4_gram5_right 0 0 3 11 (-144928142135799) false = box27702_4_gram13_left := by decide +kernel

private def box27702_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram5_right 0 0 3 11 (-144928142135799) true).map Grid.toRows)
private def box27702_4_gram13_right : Option (Grid 12) := box27702_4_gram13_rightRows.map Grid.ofRows
private theorem box27702_4_gram13_right_eq : splitChild? row27702Orientation.signs box27702_4_gram5_right 0 0 3 11 (-144928142135799) true = box27702_4_gram13_right := by decide +kernel

private def box27702_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram13_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b06250b16083b062a6b380a3a493a9836083a653a03186b9a3b852b665b380a3ba839863a053a091a05163b9a9b8a3b8a1b8a1b598b391b3ba83ba5343b150b1b031))).map Grid.toRows)
private def box27702_4_gram14_run0 : Option (Grid 12) := box27702_4_gram14_run0Rows.map Grid.ofRows
private theorem box27702_4_gram14_run0_eq : (box27702_4_gram13_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263325050b152b0b06250b16083b062a6b380a3a493a9836083a653a03186b9a3b852b665b380a3ba839863a053a091a05163b9a9b8a3b8a1b8a1b598b391b3ba83ba5343b150b1b031)) = box27702_4_gram14_run0 := by decide +kernel

private def box27702_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram14_run0.bind (run row27702Orientation.signs 8 0xb062b24042a7a263325050b152b0b062))).map Grid.toRows)
private def box27702_4_gram14_run32 : Option (Grid 12) := box27702_4_gram14_run32Rows.map Grid.ofRows
private theorem box27702_4_gram14_run32_eq : (box27702_4_gram14_run0.bind (run row27702Orientation.signs 8 0xb062b24042a7a263325050b152b0b062)) = box27702_4_gram14_run32 := by decide +kernel

private theorem box27702_4_gram14_run : box27702_4_gram13_left.bind (run row27702Orientation.signs 40 0xb062b24042a7a263325050b152b0b06250b16083b062a6b380a3a493a9836083a653a03186b9a3b852b665b380a3ba839863a053a091a05163b9a9b8a3b8a1b8a1b598b391b3ba83ba5343b150b1b031) = box27702_4_gram14_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb062b24042a7a263325050b152b0b06250b16083b062a6b380a3a493a9836083a653a03186b9a3b852b665b380a3ba839863a053a091a05163b9a9b8a3b8a1b8a1b598b391b3ba83ba5343b150b1b031 box27702_4_gram14_run0_eq (box27702_4_gram14_run32_eq)

def box27702_4_gram14 : Tree 12 := .close 40 0xb062b24042a7a263325050b152b0b06250b16083b062a6b380a3a493a9836083a653a03186b9a3b852b665b380a3ba839863a053a091a05163b9a9b8a3b8a1b8a1b598b391b3ba83ba5343b150b1b031
private theorem box27702_4_gram14_checked : box27702_4_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram14_run (by decide +kernel)

private def box27702_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram13_right.bind (run row27702Orientation.signs 6 0xb0838093986386b963b998b3))).map Grid.toRows)
private def box27702_4_gram15_run0 : Option (Grid 12) := box27702_4_gram15_run0Rows.map Grid.ofRows
private theorem box27702_4_gram15_run0_eq : (box27702_4_gram13_right.bind (run row27702Orientation.signs 6 0xb0838093986386b963b998b3)) = box27702_4_gram15_run0 := by decide +kernel

private theorem box27702_4_gram15_run : box27702_4_gram13_right.bind (run row27702Orientation.signs 6 0xb0838093986386b963b998b3) = box27702_4_gram15_run0 :=
  box27702_4_gram15_run0_eq

private def box27702_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram15_run0 0 0 1 11 (50728086919039) false).map Grid.toRows)
private def box27702_4_gram15_left : Option (Grid 12) := box27702_4_gram15_leftRows.map Grid.ofRows
private theorem box27702_4_gram15_left_eq : splitChild? row27702Orientation.signs box27702_4_gram15_run0 0 0 1 11 (50728086919039) false = box27702_4_gram15_left := by decide +kernel

private def box27702_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram15_run0 0 0 1 11 (50728086919039) true).map Grid.toRows)
private def box27702_4_gram15_right : Option (Grid 12) := box27702_4_gram15_rightRows.map Grid.ofRows
private theorem box27702_4_gram15_right_eq : splitChild? row27702Orientation.signs box27702_4_gram15_run0 0 0 1 11 (50728086919039) true = box27702_4_gram15_right := by decide +kernel

private def box27702_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram15_left.bind (run row27702Orientation.signs 5 0x321091b021b0a1b5b031))).map Grid.toRows)
private def box27702_4_gram16_run0 : Option (Grid 12) := box27702_4_gram16_run0Rows.map Grid.ofRows
private theorem box27702_4_gram16_run0_eq : (box27702_4_gram15_left.bind (run row27702Orientation.signs 5 0x321091b021b0a1b5b031)) = box27702_4_gram16_run0 := by decide +kernel

private theorem box27702_4_gram16_run : box27702_4_gram15_left.bind (run row27702Orientation.signs 5 0x321091b021b0a1b5b031) = box27702_4_gram16_run0 :=
  box27702_4_gram16_run0_eq

private def box27702_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram16_run0 0 0 3 11 (-134810322046236) false).map Grid.toRows)
private def box27702_4_gram16_left : Option (Grid 12) := box27702_4_gram16_leftRows.map Grid.ofRows
private theorem box27702_4_gram16_left_eq : splitChild? row27702Orientation.signs box27702_4_gram16_run0 0 0 3 11 (-134810322046236) false = box27702_4_gram16_left := by decide +kernel

private def box27702_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram16_run0 0 0 3 11 (-134810322046236) true).map Grid.toRows)
private def box27702_4_gram16_right : Option (Grid 12) := box27702_4_gram16_rightRows.map Grid.ofRows
private theorem box27702_4_gram16_right_eq : splitChild? row27702Orientation.signs box27702_4_gram16_run0 0 0 3 11 (-134810322046236) true = box27702_4_gram16_right := by decide +kernel

private def box27702_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram16_left.bind (run row27702Orientation.signs 32 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba839083b263a45354b143b1a2b180b1b2615341403121b0b490549063b961b9a3b8a1b8a1b598b3a4b391b381b361b380b3ba839083ba5343b180b150b140b1b031))).map Grid.toRows)
private def box27702_4_gram17_run0 : Option (Grid 12) := box27702_4_gram17_run0Rows.map Grid.ofRows
private theorem box27702_4_gram17_run0_eq : (box27702_4_gram16_left.bind (run row27702Orientation.signs 32 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba839083b263a45354b143b1a2b180b1b2615341403121b0b490549063b961b9a3b8a1b8a1b598b3a4b391b381b361b380b3ba839083ba5343b180b150b140b1b031)) = box27702_4_gram17_run0 := by decide +kernel

private def box27702_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram17_run0.bind (run row27702Orientation.signs 14 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba83))).map Grid.toRows)
private def box27702_4_gram17_run32 : Option (Grid 12) := box27702_4_gram17_run32Rows.map Grid.ofRows
private theorem box27702_4_gram17_run32_eq : (box27702_4_gram17_run0.bind (run row27702Orientation.signs 14 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba83)) = box27702_4_gram17_run32 := by decide +kernel

private theorem box27702_4_gram17_run : box27702_4_gram16_left.bind (run row27702Orientation.signs 46 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba839083b263a45354b143b1a2b180b1b2615341403121b0b490549063b961b9a3b8a1b8a1b598b3a4b391b381b361b380b3ba839083ba5343b180b150b140b1b031) = box27702_4_gram17_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba839083b263a45354b143b1a2b180b1b2615341403121b0b490549063b961b9a3b8a1b8a1b598b3a4b391b381b361b380b3ba839083ba5343b180b150b140b1b031 box27702_4_gram17_run0_eq (box27702_4_gram17_run32_eq)

def box27702_4_gram17 : Tree 12 := .close 46 0x54a3a453a47254b143b1a2b142b1b261534121b0b49042a761b3ba839083b263a45354b143b1a2b180b1b2615341403121b0b490549063b961b9a3b8a1b8a1b598b3a4b391b381b361b380b3ba839083ba5343b180b150b140b1b031
private theorem box27702_4_gram17_checked : box27702_4_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram17_run (by decide +kernel)

private def box27702_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram16_right.bind (run row27702Orientation.signs 29 0xa453a47254b143b1a2b142b1ba81b26121b0b4905490a1b842a761b38193a2b1b261903121b061b998b3a4b391b361b3ba8343b150b140b1b031))).map Grid.toRows)
private def box27702_4_gram18_run0 : Option (Grid 12) := box27702_4_gram18_run0Rows.map Grid.ofRows
private theorem box27702_4_gram18_run0_eq : (box27702_4_gram16_right.bind (run row27702Orientation.signs 29 0xa453a47254b143b1a2b142b1ba81b26121b0b4905490a1b842a761b38193a2b1b261903121b061b998b3a4b391b361b3ba8343b150b140b1b031)) = box27702_4_gram18_run0 := by decide +kernel

private theorem box27702_4_gram18_run : box27702_4_gram16_right.bind (run row27702Orientation.signs 29 0xa453a47254b143b1a2b142b1ba81b26121b0b4905490a1b842a761b38193a2b1b261903121b061b998b3a4b391b361b3ba8343b150b140b1b031) = box27702_4_gram18_run0 :=
  box27702_4_gram18_run0_eq

def box27702_4_gram18 : Tree 12 := .close 29 0xa453a47254b143b1a2b142b1ba81b26121b0b4905490a1b842a761b38193a2b1b261903121b061b998b3a4b391b361b3ba8343b150b140b1b031
private theorem box27702_4_gram18_checked : box27702_4_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram18_run (by decide +kernel)

def box27702_4_gram16 : Tree 12 := .split 5 0x321091b021b0a1b5b031 3 11 (-134810322046236) box27702_4_gram17 box27702_4_gram18
private theorem box27702_4_gram16_checked : box27702_4_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram16_run box27702_4_gram16_left_eq box27702_4_gram16_right_eq box27702_4_gram17_checked box27702_4_gram18_checked

private def box27702_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031))).map Grid.toRows)
private def box27702_4_gram19_run0 : Option (Grid 12) := box27702_4_gram19_run0Rows.map Grid.ofRows
private theorem box27702_4_gram19_run0_eq : (box27702_4_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031)) = box27702_4_gram19_run0 := by decide +kernel

private theorem box27702_4_gram19_run : box27702_4_gram15_right.bind (run row27702Orientation.signs 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031) = box27702_4_gram19_run0 :=
  box27702_4_gram19_run0_eq

private def box27702_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram19_run0 0 0 3 11 (-134810322046236) false).map Grid.toRows)
private def box27702_4_gram19_left : Option (Grid 12) := box27702_4_gram19_leftRows.map Grid.ofRows
private theorem box27702_4_gram19_left_eq : splitChild? row27702Orientation.signs box27702_4_gram19_run0 0 0 3 11 (-134810322046236) false = box27702_4_gram19_left := by decide +kernel

private def box27702_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram19_run0 0 0 3 11 (-134810322046236) true).map Grid.toRows)
private def box27702_4_gram19_right : Option (Grid 12) := box27702_4_gram19_rightRows.map Grid.ofRows
private theorem box27702_4_gram19_right_eq : splitChild? row27702Orientation.signs box27702_4_gram19_run0 0 0 3 11 (-134810322046236) true = box27702_4_gram19_right := by decide +kernel

private def box27702_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b3ba53b06280b150b1b031))).map Grid.toRows)
private def box27702_4_gram20_run0 : Option (Grid 12) := box27702_4_gram20_run0Rows.map Grid.ofRows
private theorem box27702_4_gram20_run0_eq : (box27702_4_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b3ba53b06280b150b1b031)) = box27702_4_gram20_run0 := by decide +kernel

private theorem box27702_4_gram20_run : box27702_4_gram19_left.bind (run row27702Orientation.signs 26 0xb42042a7a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b3ba53b06280b150b1b031) = box27702_4_gram20_run0 :=
  box27702_4_gram20_run0_eq

def box27702_4_gram20 : Tree 12 := .close 26 0xb42042a7a263a653b062b2612160325052b665b361b3a493a9836183608350b152b086b963b9a3b898b3ba53b06280b150b1b031
private theorem box27702_4_gram20_checked : box27702_4_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram20_run (by decide +kernel)

private def box27702_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram19_right.bind (run row27702Orientation.signs 12 0xb42042a7a4b3a2b1b26121b0a1b561b565b3ba5353b1b031))).map Grid.toRows)
private def box27702_4_gram21_run0 : Option (Grid 12) := box27702_4_gram21_run0Rows.map Grid.ofRows
private theorem box27702_4_gram21_run0_eq : (box27702_4_gram19_right.bind (run row27702Orientation.signs 12 0xb42042a7a4b3a2b1b26121b0a1b561b565b3ba5353b1b031)) = box27702_4_gram21_run0 := by decide +kernel

private theorem box27702_4_gram21_run : box27702_4_gram19_right.bind (run row27702Orientation.signs 12 0xb42042a7a4b3a2b1b26121b0a1b561b565b3ba5353b1b031) = box27702_4_gram21_run0 :=
  box27702_4_gram21_run0_eq

def box27702_4_gram21 : Tree 12 := .close 12 0xb42042a7a4b3a2b1b26121b0a1b561b565b3ba5353b1b031
private theorem box27702_4_gram21_checked : box27702_4_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram21_run (by decide +kernel)

def box27702_4_gram19 : Tree 12 := .split 14 0x608380b1b062608380b15341b08354b18091549091b343b150b1b031 3 11 (-134810322046236) box27702_4_gram20 box27702_4_gram21
private theorem box27702_4_gram19_checked : box27702_4_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram19_run box27702_4_gram19_left_eq box27702_4_gram19_right_eq box27702_4_gram20_checked box27702_4_gram21_checked

def box27702_4_gram15 : Tree 12 := .split 6 0xb0838093986386b963b998b3 1 11 (50728086919039) box27702_4_gram16 box27702_4_gram19
private theorem box27702_4_gram15_checked : box27702_4_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram15_run box27702_4_gram15_left_eq box27702_4_gram15_right_eq box27702_4_gram16_checked box27702_4_gram19_checked

def box27702_4_gram13 : Tree 12 := .split 0 0x0 3 11 (-144928142135799) box27702_4_gram14 box27702_4_gram15
private theorem box27702_4_gram13_checked : box27702_4_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram13_run box27702_4_gram13_left_eq box27702_4_gram13_right_eq box27702_4_gram14_checked box27702_4_gram15_checked

def box27702_4_gram5 : Tree 12 := .split 4 0xa6b565b382a3a3b8 1 11 (39787037921996) box27702_4_gram6 box27702_4_gram13
private theorem box27702_4_gram5_checked : box27702_4_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram5_run box27702_4_gram5_left_eq box27702_4_gram5_right_eq box27702_4_gram6_checked box27702_4_gram13_checked

def box27702_4_gram3 : Tree 12 := .split 0 0x0 3 11 (-165163782314925) box27702_4_gram4 box27702_4_gram5
private theorem box27702_4_gram3_checked : box27702_4_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram3_run box27702_4_gram3_left_eq box27702_4_gram3_right_eq box27702_4_gram4_checked box27702_4_gram5_checked

private theorem box27702_4_gram22_run : box27702_4_gram2_right.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram2_right :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram2_right

private def box27702_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_right 0 0 3 11 (-159200564145845) false).map Grid.toRows)
private def box27702_4_gram22_left : Option (Grid 12) := box27702_4_gram22_leftRows.map Grid.ofRows
private theorem box27702_4_gram22_left_eq : splitChild? row27702Orientation.signs box27702_4_gram2_right 0 0 3 11 (-159200564145845) false = box27702_4_gram22_left := by decide +kernel

private def box27702_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram2_right 0 0 3 11 (-159200564145845) true).map Grid.toRows)
private def box27702_4_gram22_right : Option (Grid 12) := box27702_4_gram22_rightRows.map Grid.ofRows
private theorem box27702_4_gram22_right_eq : splitChild? row27702Orientation.signs box27702_4_gram2_right 0 0 3 11 (-159200564145845) true = box27702_4_gram22_right := by decide +kernel

private def box27702_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_4_gram23_run0 : Option (Grid 12) := box27702_4_gram23_run0Rows.map Grid.ofRows
private theorem box27702_4_gram23_run0_eq : (box27702_4_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_4_gram23_run0 := by decide +kernel

private theorem box27702_4_gram23_run : box27702_4_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_4_gram23_run0 :=
  box27702_4_gram23_run0_eq

def box27702_4_gram23 : Tree 12 := .close 1 0xb031
private theorem box27702_4_gram23_checked : box27702_4_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram23_run (by decide +kernel)

private def box27702_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram22_right.bind (run row27702Orientation.signs 4 0x63b9a3b8a6b565b3))).map Grid.toRows)
private def box27702_4_gram24_run0 : Option (Grid 12) := box27702_4_gram24_run0Rows.map Grid.ofRows
private theorem box27702_4_gram24_run0_eq : (box27702_4_gram22_right.bind (run row27702Orientation.signs 4 0x63b9a3b8a6b565b3)) = box27702_4_gram24_run0 := by decide +kernel

private theorem box27702_4_gram24_run : box27702_4_gram22_right.bind (run row27702Orientation.signs 4 0x63b9a3b8a6b565b3) = box27702_4_gram24_run0 :=
  box27702_4_gram24_run0_eq

private def box27702_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram24_run0 0 0 1 11 (83551233910168) false).map Grid.toRows)
private def box27702_4_gram24_left : Option (Grid 12) := box27702_4_gram24_leftRows.map Grid.ofRows
private theorem box27702_4_gram24_left_eq : splitChild? row27702Orientation.signs box27702_4_gram24_run0 0 0 1 11 (83551233910168) false = box27702_4_gram24_left := by decide +kernel

private def box27702_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram24_run0 0 0 1 11 (83551233910168) true).map Grid.toRows)
private def box27702_4_gram24_right : Option (Grid 12) := box27702_4_gram24_rightRows.map Grid.ofRows
private theorem box27702_4_gram24_right_eq : splitChild? row27702Orientation.signs box27702_4_gram24_run0 0 0 1 11 (83551233910168) true = box27702_4_gram24_right := by decide +kernel

private def box27702_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031))).map Grid.toRows)
private def box27702_4_gram25_run0 : Option (Grid 12) := box27702_4_gram25_run0Rows.map Grid.ofRows
private theorem box27702_4_gram25_run0_eq : (box27702_4_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031)) = box27702_4_gram25_run0 := by decide +kernel

private theorem box27702_4_gram25_run : box27702_4_gram24_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031) = box27702_4_gram25_run0 :=
  box27702_4_gram25_run0_eq

private def box27702_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram25_run0 0 0 3 11 (-141946533051259) false).map Grid.toRows)
private def box27702_4_gram25_left : Option (Grid 12) := box27702_4_gram25_leftRows.map Grid.ofRows
private theorem box27702_4_gram25_left_eq : splitChild? row27702Orientation.signs box27702_4_gram25_run0 0 0 3 11 (-141946533051259) false = box27702_4_gram25_left := by decide +kernel

private def box27702_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram25_run0 0 0 3 11 (-141946533051259) true).map Grid.toRows)
private def box27702_4_gram25_right : Option (Grid 12) := box27702_4_gram25_rightRows.map Grid.ofRows
private theorem box27702_4_gram25_right_eq : splitChild? row27702Orientation.signs box27702_4_gram25_run0 0 0 3 11 (-141946533051259) true = box27702_4_gram25_right := by decide +kernel

private def box27702_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram25_left.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a963a263a653a632a23142312130321063b9a3b821b6a6b5a1b598b3a6b361b3ba83ba53))).map Grid.toRows)
private def box27702_4_gram26_run0 : Option (Grid 12) := box27702_4_gram26_run0Rows.map Grid.ofRows
private theorem box27702_4_gram26_run0_eq : (box27702_4_gram25_left.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a963a263a653a632a23142312130321063b9a3b821b6a6b5a1b598b3a6b361b3ba83ba53)) = box27702_4_gram26_run0 := by decide +kernel

private theorem box27702_4_gram26_run : box27702_4_gram25_left.bind (run row27702Orientation.signs 22 0x42a7a274a493a983a963a263a653a632a23142312130321063b9a3b821b6a6b5a1b598b3a6b361b3ba83ba53) = box27702_4_gram26_run0 :=
  box27702_4_gram26_run0_eq

def box27702_4_gram26 : Tree 12 := .close 22 0x42a7a274a493a983a963a263a653a632a23142312130321063b9a3b821b6a6b5a1b598b3a6b361b3ba83ba53
private theorem box27702_4_gram26_checked : box27702_4_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram26_run (by decide +kernel)

private def box27702_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram25_right.bind (run row27702Orientation.signs 11 0xb062849361836083809186b963b952b698b365b391b3))).map Grid.toRows)
private def box27702_4_gram27_run0 : Option (Grid 12) := box27702_4_gram27_run0Rows.map Grid.ofRows
private theorem box27702_4_gram27_run0_eq : (box27702_4_gram25_right.bind (run row27702Orientation.signs 11 0xb062849361836083809186b963b952b698b365b391b3)) = box27702_4_gram27_run0 := by decide +kernel

private theorem box27702_4_gram27_run : box27702_4_gram25_right.bind (run row27702Orientation.signs 11 0xb062849361836083809186b963b952b698b365b391b3) = box27702_4_gram27_run0 :=
  box27702_4_gram27_run0_eq

private def box27702_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram27_run0 0 0 1 11 (72610184913125) false).map Grid.toRows)
private def box27702_4_gram27_left : Option (Grid 12) := box27702_4_gram27_leftRows.map Grid.ofRows
private theorem box27702_4_gram27_left_eq : splitChild? row27702Orientation.signs box27702_4_gram27_run0 0 0 1 11 (72610184913125) false = box27702_4_gram27_left := by decide +kernel

private def box27702_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram27_run0 0 0 1 11 (72610184913125) true).map Grid.toRows)
private def box27702_4_gram27_right : Option (Grid 12) := box27702_4_gram27_rightRows.map Grid.ofRows
private theorem box27702_4_gram27_right_eq : splitChild? row27702Orientation.signs box27702_4_gram27_run0 0 0 1 11 (72610184913125) true = box27702_4_gram27_right := by decide +kernel

private def box27702_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram27_left.bind (run row27702Orientation.signs 8 0x52b0b0625341608354b180b150b1b031))).map Grid.toRows)
private def box27702_4_gram28_run0 : Option (Grid 12) := box27702_4_gram28_run0Rows.map Grid.ofRows
private theorem box27702_4_gram28_run0_eq : (box27702_4_gram27_left.bind (run row27702Orientation.signs 8 0x52b0b0625341608354b180b150b1b031)) = box27702_4_gram28_run0 := by decide +kernel

private theorem box27702_4_gram28_run : box27702_4_gram27_left.bind (run row27702Orientation.signs 8 0x52b0b0625341608354b180b150b1b031) = box27702_4_gram28_run0 :=
  box27702_4_gram28_run0_eq

private def box27702_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram28_run0 0 0 3 11 (-133319517503966) false).map Grid.toRows)
private def box27702_4_gram28_left : Option (Grid 12) := box27702_4_gram28_leftRows.map Grid.ofRows
private theorem box27702_4_gram28_left_eq : splitChild? row27702Orientation.signs box27702_4_gram28_run0 0 0 3 11 (-133319517503966) false = box27702_4_gram28_left := by decide +kernel

private def box27702_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram28_run0 0 0 3 11 (-133319517503966) true).map Grid.toRows)
private def box27702_4_gram28_right : Option (Grid 12) := box27702_4_gram28_rightRows.map Grid.ofRows
private theorem box27702_4_gram28_right_eq : splitChild? row27702Orientation.signs box27702_4_gram28_run0 0 0 3 11 (-133319517503966) true = box27702_4_gram28_right := by decide +kernel

private def box27702_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram28_left.bind (run row27702Orientation.signs 21 0x42a7a48686b38493a463a263a65365b042b0b490b2603250a3b852b698b365b364b360b243b150b1b031))).map Grid.toRows)
private def box27702_4_gram29_run0 : Option (Grid 12) := box27702_4_gram29_run0Rows.map Grid.ofRows
private theorem box27702_4_gram29_run0_eq : (box27702_4_gram28_left.bind (run row27702Orientation.signs 21 0x42a7a48686b38493a463a263a65365b042b0b490b2603250a3b852b698b365b364b360b243b150b1b031)) = box27702_4_gram29_run0 := by decide +kernel

private theorem box27702_4_gram29_run : box27702_4_gram28_left.bind (run row27702Orientation.signs 21 0x42a7a48686b38493a463a263a65365b042b0b490b2603250a3b852b698b365b364b360b243b150b1b031) = box27702_4_gram29_run0 :=
  box27702_4_gram29_run0_eq

def box27702_4_gram29 : Tree 12 := .close 21 0x42a7a48686b38493a463a263a65365b042b0b490b2603250a3b852b698b365b364b360b243b150b1b031
private theorem box27702_4_gram29_checked : box27702_4_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram29_run (by decide +kernel)

private def box27702_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3))).map Grid.toRows)
private def box27702_4_gram30_run0 : Option (Grid 12) := box27702_4_gram30_run0Rows.map Grid.ofRows
private theorem box27702_4_gram30_run0_eq : (box27702_4_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3)) = box27702_4_gram30_run0 := by decide +kernel

private theorem box27702_4_gram30_run : box27702_4_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3) = box27702_4_gram30_run0 :=
  box27702_4_gram30_run0_eq

def box27702_4_gram30 : Tree 12 := .close 23 0xb42042a7b263a263a653a253b26121603250a4b852b665b361b38493618360835263325086b963b952b698b365b3
private theorem box27702_4_gram30_checked : box27702_4_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram30_run (by decide +kernel)

def box27702_4_gram28 : Tree 12 := .split 8 0x52b0b0625341608354b180b150b1b031 3 11 (-133319517503966) box27702_4_gram29 box27702_4_gram30
private theorem box27702_4_gram28_checked : box27702_4_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram28_run box27702_4_gram28_left_eq box27702_4_gram28_right_eq box27702_4_gram29_checked box27702_4_gram30_checked

private def box27702_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram27_right.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653a25365b1534152b0b2603210a4b821b661b3608360b284b154b180b150b1b031))).map Grid.toRows)
private def box27702_4_gram31_run0 : Option (Grid 12) := box27702_4_gram31_run0Rows.map Grid.ofRows
private theorem box27702_4_gram31_run0_eq : (box27702_4_gram27_right.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653a25365b1534152b0b2603210a4b821b661b3608360b284b154b180b150b1b031)) = box27702_4_gram31_run0 := by decide +kernel

private theorem box27702_4_gram31_run : box27702_4_gram27_right.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653a25365b1534152b0b2603210a4b821b661b3608360b284b154b180b150b1b031) = box27702_4_gram31_run0 :=
  box27702_4_gram31_run0_eq

def box27702_4_gram31 : Tree 12 := .close 21 0xb42042a7b263a263a653a25365b1534152b0b2603210a4b821b661b3608360b284b154b180b150b1b031
private theorem box27702_4_gram31_checked : box27702_4_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram31_run (by decide +kernel)

def box27702_4_gram27 : Tree 12 := .split 11 0xb062849361836083809186b963b952b698b365b391b3 1 11 (72610184913125) box27702_4_gram28 box27702_4_gram31
private theorem box27702_4_gram27_checked : box27702_4_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram27_run box27702_4_gram27_left_eq box27702_4_gram27_right_eq box27702_4_gram28_checked box27702_4_gram31_checked

def box27702_4_gram25 : Tree 12 := .split 4 0x549043b150b1b031 3 11 (-141946533051259) box27702_4_gram26 box27702_4_gram27
private theorem box27702_4_gram25_checked : box27702_4_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram25_run box27702_4_gram25_left_eq box27702_4_gram25_right_eq box27702_4_gram26_checked box27702_4_gram27_checked

private def box27702_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram24_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_4_gram32_run0 : Option (Grid 12) := box27702_4_gram32_run0Rows.map Grid.ofRows
private theorem box27702_4_gram32_run0_eq : (box27702_4_gram24_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_4_gram32_run0 := by decide +kernel

private theorem box27702_4_gram32_run : box27702_4_gram24_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_4_gram32_run0 :=
  box27702_4_gram32_run0_eq

def box27702_4_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_4_gram32_checked : box27702_4_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram32_run (by decide +kernel)

def box27702_4_gram24 : Tree 12 := .split 4 0x63b9a3b8a6b565b3 1 11 (83551233910168) box27702_4_gram25 box27702_4_gram32
private theorem box27702_4_gram24_checked : box27702_4_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram24_run box27702_4_gram24_left_eq box27702_4_gram24_right_eq box27702_4_gram25_checked box27702_4_gram32_checked

def box27702_4_gram22 : Tree 12 := .split 0 0x0 3 11 (-159200564145845) box27702_4_gram23 box27702_4_gram24
private theorem box27702_4_gram22_checked : box27702_4_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram22_run box27702_4_gram22_left_eq box27702_4_gram22_right_eq box27702_4_gram23_checked box27702_4_gram24_checked

def box27702_4_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (61669135916082) box27702_4_gram3 box27702_4_gram22
theorem box27702_4_gram2_checked : box27702_4_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram2_run box27702_4_gram2_left_eq box27702_4_gram2_right_eq box27702_4_gram3_checked box27702_4_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
