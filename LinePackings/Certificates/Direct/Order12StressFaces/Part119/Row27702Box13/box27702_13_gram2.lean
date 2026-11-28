module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_13_gram2_run0 : Option (Grid 12) := box27702_13_gram2_run0Rows.map Grid.ofRows
private theorem box27702_13_gram2_run0_eq : (box27702_13_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_13_gram2_run0 := by decide +kernel

private theorem box27702_13_gram2_run : box27702_13_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_13_gram2_run0 :=
  box27702_13_gram2_run0_eq

private def box27702_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram2_run0 0 0 1 11 (67288500582735) false).map Grid.toRows)
private def box27702_13_gram2_left : Option (Grid 12) := box27702_13_gram2_leftRows.map Grid.ofRows
private theorem box27702_13_gram2_left_eq : splitChild? row27702Orientation.signs box27702_13_gram2_run0 0 0 1 11 (67288500582735) false = box27702_13_gram2_left := by decide +kernel

private def box27702_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram2_run0 0 0 1 11 (67288500582735) true).map Grid.toRows)
private def box27702_13_gram2_right : Option (Grid 12) := box27702_13_gram2_rightRows.map Grid.ofRows
private theorem box27702_13_gram2_right_eq : splitChild? row27702Orientation.signs box27702_13_gram2_run0 0 0 1 11 (67288500582735) true = box27702_13_gram2_right := by decide +kernel

private theorem box27702_13_gram3_run : box27702_13_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram2_left

private def box27702_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram2_left 0 0 3 11 (-166813700258021) false).map Grid.toRows)
private def box27702_13_gram3_left : Option (Grid 12) := box27702_13_gram3_leftRows.map Grid.ofRows
private theorem box27702_13_gram3_left_eq : splitChild? row27702Orientation.signs box27702_13_gram2_left 0 0 3 11 (-166813700258021) false = box27702_13_gram3_left := by decide +kernel

private def box27702_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram2_left 0 0 3 11 (-166813700258021) true).map Grid.toRows)
private def box27702_13_gram3_right : Option (Grid 12) := box27702_13_gram3_rightRows.map Grid.ofRows
private theorem box27702_13_gram3_right_eq : splitChild? row27702Orientation.signs box27702_13_gram2_left 0 0 3 11 (-166813700258021) true = box27702_13_gram3_right := by decide +kernel

private def box27702_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53))).map Grid.toRows)
private def box27702_13_gram4_run0 : Option (Grid 12) := box27702_13_gram4_run0Rows.map Grid.ofRows
private theorem box27702_13_gram4_run0_eq : (box27702_13_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53)) = box27702_13_gram4_run0 := by decide +kernel

private theorem box27702_13_gram4_run : box27702_13_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53) = box27702_13_gram4_run0 :=
  box27702_13_gram4_run0_eq

def box27702_13_gram4 : Tree 12 := .close 3 0xb3a8a3b5ba53
private theorem box27702_13_gram4_checked : box27702_13_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram4_run (by decide +kernel)

private def box27702_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram3_right.bind (run row27702Orientation.signs 8 0xa3b8ba839863a95363b9a3b8a6b565b3))).map Grid.toRows)
private def box27702_13_gram5_run0 : Option (Grid 12) := box27702_13_gram5_run0Rows.map Grid.ofRows
private theorem box27702_13_gram5_run0_eq : (box27702_13_gram3_right.bind (run row27702Orientation.signs 8 0xa3b8ba839863a95363b9a3b8a6b565b3)) = box27702_13_gram5_run0 := by decide +kernel

private theorem box27702_13_gram5_run : box27702_13_gram3_right.bind (run row27702Orientation.signs 8 0xa3b8ba839863a95363b9a3b8a6b565b3) = box27702_13_gram5_run0 :=
  box27702_13_gram5_run0_eq

private def box27702_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_run0 0 0 1 11 (47485396342531) false).map Grid.toRows)
private def box27702_13_gram5_left : Option (Grid 12) := box27702_13_gram5_leftRows.map Grid.ofRows
private theorem box27702_13_gram5_left_eq : splitChild? row27702Orientation.signs box27702_13_gram5_run0 0 0 1 11 (47485396342531) false = box27702_13_gram5_left := by decide +kernel

private def box27702_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_run0 0 0 1 11 (47485396342531) true).map Grid.toRows)
private def box27702_13_gram5_right : Option (Grid 12) := box27702_13_gram5_rightRows.map Grid.ofRows
private theorem box27702_13_gram5_right_eq : splitChild? row27702Orientation.signs box27702_13_gram5_run0 0 0 1 11 (47485396342531) true = box27702_13_gram5_right := by decide +kernel

private theorem box27702_13_gram6_run : box27702_13_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram5_left

private def box27702_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_left 0 0 3 11 (-148300785629297) false).map Grid.toRows)
private def box27702_13_gram6_left : Option (Grid 12) := box27702_13_gram6_leftRows.map Grid.ofRows
private theorem box27702_13_gram6_left_eq : splitChild? row27702Orientation.signs box27702_13_gram5_left 0 0 3 11 (-148300785629297) false = box27702_13_gram6_left := by decide +kernel

private def box27702_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_left 0 0 3 11 (-148300785629297) true).map Grid.toRows)
private def box27702_13_gram6_right : Option (Grid 12) := box27702_13_gram6_rightRows.map Grid.ofRows
private theorem box27702_13_gram6_right_eq : splitChild? row27702Orientation.signs box27702_13_gram5_left 0 0 3 11 (-148300785629297) true = box27702_13_gram6_right := by decide +kernel

private def box27702_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram6_left.bind (run row27702Orientation.signs 18 0xba83a09186b9a3b8a1b5a193ba83a983b083a0839863809163b9a3b898b391b3ba83ba53))).map Grid.toRows)
private def box27702_13_gram7_run0 : Option (Grid 12) := box27702_13_gram7_run0Rows.map Grid.ofRows
private theorem box27702_13_gram7_run0_eq : (box27702_13_gram6_left.bind (run row27702Orientation.signs 18 0xba83a09186b9a3b8a1b5a193ba83a983b083a0839863809163b9a3b898b391b3ba83ba53)) = box27702_13_gram7_run0 := by decide +kernel

private theorem box27702_13_gram7_run : box27702_13_gram6_left.bind (run row27702Orientation.signs 18 0xba83a09186b9a3b8a1b5a193ba83a983b083a0839863809163b9a3b898b391b3ba83ba53) = box27702_13_gram7_run0 :=
  box27702_13_gram7_run0_eq

private def box27702_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram7_run0 0 0 1 11 (37583844222429) false).map Grid.toRows)
private def box27702_13_gram7_left : Option (Grid 12) := box27702_13_gram7_leftRows.map Grid.ofRows
private theorem box27702_13_gram7_left_eq : splitChild? row27702Orientation.signs box27702_13_gram7_run0 0 0 1 11 (37583844222429) false = box27702_13_gram7_left := by decide +kernel

private def box27702_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram7_run0 0 0 1 11 (37583844222429) true).map Grid.toRows)
private def box27702_13_gram7_right : Option (Grid 12) := box27702_13_gram7_rightRows.map Grid.ofRows
private theorem box27702_13_gram7_right_eq : splitChild? row27702Orientation.signs box27702_13_gram7_run0 0 0 1 11 (37583844222429) true = box27702_13_gram7_right := by decide +kernel

private def box27702_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram7_left.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031))).map Grid.toRows)
private def box27702_13_gram8_run0 : Option (Grid 12) := box27702_13_gram8_run0Rows.map Grid.ofRows
private theorem box27702_13_gram8_run0_eq : (box27702_13_gram7_left.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031)) = box27702_13_gram8_run0 := by decide +kernel

private theorem box27702_13_gram8_run : box27702_13_gram7_left.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031) = box27702_13_gram8_run0 :=
  box27702_13_gram8_run0_eq

private def box27702_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram8_run0 0 0 3 11 (-157557242943659) false).map Grid.toRows)
private def box27702_13_gram8_left : Option (Grid 12) := box27702_13_gram8_leftRows.map Grid.ofRows
private theorem box27702_13_gram8_left_eq : splitChild? row27702Orientation.signs box27702_13_gram8_run0 0 0 3 11 (-157557242943659) false = box27702_13_gram8_left := by decide +kernel

private def box27702_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram8_run0 0 0 3 11 (-157557242943659) true).map Grid.toRows)
private def box27702_13_gram8_right : Option (Grid 12) := box27702_13_gram8_rightRows.map Grid.ofRows
private theorem box27702_13_gram8_right_eq : splitChild? row27702Orientation.signs box27702_13_gram8_run0 0 0 3 11 (-157557242943659) true = box27702_13_gram8_right := by decide +kernel

private def box27702_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram8_left.bind (run row27702Orientation.signs 14 0x312032b992b621b6b3a5ba83b263b260321063b921b661b360b2b031))).map Grid.toRows)
private def box27702_13_gram9_run0 : Option (Grid 12) := box27702_13_gram9_run0Rows.map Grid.ofRows
private theorem box27702_13_gram9_run0_eq : (box27702_13_gram8_left.bind (run row27702Orientation.signs 14 0x312032b992b621b6b3a5ba83b263b260321063b921b661b360b2b031)) = box27702_13_gram9_run0 := by decide +kernel

private theorem box27702_13_gram9_run : box27702_13_gram8_left.bind (run row27702Orientation.signs 14 0x312032b992b621b6b3a5ba83b263b260321063b921b661b360b2b031) = box27702_13_gram9_run0 :=
  box27702_13_gram9_run0_eq

def box27702_13_gram9 : Tree 12 := .close 14 0x312032b992b621b6b3a5ba83b263b260321063b921b661b360b2b031
private theorem box27702_13_gram9_checked : box27702_13_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram9_run (by decide +kernel)

private def box27702_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram8_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a263b06242b140b1b26161b021b0b49032109083608360b2b06280b140b1b26121b0b49080b3618390836083b06280b1b261216042a7a6b386b361b3a4938193ba83a9836183608386b963b998b3))).map Grid.toRows)
private def box27702_13_gram10_run0 : Option (Grid 12) := box27702_13_gram10_run0Rows.map Grid.ofRows
private theorem box27702_13_gram10_run0_eq : (box27702_13_gram8_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a263b06242b140b1b26161b021b0b49032109083608360b2b06280b140b1b26121b0b49080b3618390836083b06280b1b261216042a7a6b386b361b3a4938193ba83a9836183608386b963b998b3)) = box27702_13_gram10_run0 := by decide +kernel

private def box27702_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram10_run0.bind (run row27702Orientation.signs 10 0xb42042a7a274a263b06242b140b1b26161b021b0))).map Grid.toRows)
private def box27702_13_gram10_run32 : Option (Grid 12) := box27702_13_gram10_run32Rows.map Grid.ofRows
private theorem box27702_13_gram10_run32_eq : (box27702_13_gram10_run0.bind (run row27702Orientation.signs 10 0xb42042a7a274a263b06242b140b1b26161b021b0)) = box27702_13_gram10_run32 := by decide +kernel

private theorem box27702_13_gram10_run : box27702_13_gram8_right.bind (run row27702Orientation.signs 42 0xb42042a7a274a263b06242b140b1b26161b021b0b49032109083608360b2b06280b140b1b26121b0b49080b3618390836083b06280b1b261216042a7a6b386b361b3a4938193ba83a9836183608386b963b998b3) = box27702_13_gram10_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xb42042a7a274a263b06242b140b1b26161b021b0b49032109083608360b2b06280b140b1b26121b0b49080b3618390836083b06280b1b261216042a7a6b386b361b3a4938193ba83a9836183608386b963b998b3 box27702_13_gram10_run0_eq (box27702_13_gram10_run32_eq)

def box27702_13_gram10 : Tree 12 := .close 42 0xb42042a7a274a263b06242b140b1b26161b021b0b49032109083608360b2b06280b140b1b26121b0b49080b3618390836083b06280b1b261216042a7a6b386b361b3a4938193ba83a9836183608386b963b998b3
private theorem box27702_13_gram10_checked : box27702_13_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram10_run (by decide +kernel)

def box27702_13_gram8 : Tree 12 := .split 6 0xb062608360b243b180b1b031 3 11 (-157557242943659) box27702_13_gram9 box27702_13_gram10
private theorem box27702_13_gram8_checked : box27702_13_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram8_run box27702_13_gram8_left_eq box27702_13_gram8_right_eq box27702_13_gram9_checked box27702_13_gram10_checked

private def box27702_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram7_right.bind (run row27702Orientation.signs 32 0x706270b476a3a673b76273b1b7a1b26121607620732071b470b4618370b1b7a1b741b49071a481939083b062a6b5a1b565b391b361b380a3a4936083a953a05360b253b143b1a0b180b150b140b1b031))).map Grid.toRows)
private def box27702_13_gram11_run0 : Option (Grid 12) := box27702_13_gram11_run0Rows.map Grid.ofRows
private theorem box27702_13_gram11_run0_eq : (box27702_13_gram7_right.bind (run row27702Orientation.signs 32 0x706270b476a3a673b76273b1b7a1b26121607620732071b470b4618370b1b7a1b741b49071a481939083b062a6b5a1b565b391b361b380a3a4936083a953a05360b253b143b1a0b180b150b140b1b031)) = box27702_13_gram11_run0 := by decide +kernel

private def box27702_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram11_run0.bind (run row27702Orientation.signs 8 0x706270b476a3a673b76273b1b7a1b261))).map Grid.toRows)
private def box27702_13_gram11_run32 : Option (Grid 12) := box27702_13_gram11_run32Rows.map Grid.ofRows
private theorem box27702_13_gram11_run32_eq : (box27702_13_gram11_run0.bind (run row27702Orientation.signs 8 0x706270b476a3a673b76273b1b7a1b261)) = box27702_13_gram11_run32 := by decide +kernel

private theorem box27702_13_gram11_run : box27702_13_gram7_right.bind (run row27702Orientation.signs 40 0x706270b476a3a673b76273b1b7a1b26121607620732071b470b4618370b1b7a1b741b49071a481939083b062a6b5a1b565b391b361b380a3a4936083a953a05360b253b143b1a0b180b150b140b1b031) = box27702_13_gram11_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x706270b476a3a673b76273b1b7a1b26121607620732071b470b4618370b1b7a1b741b49071a481939083b062a6b5a1b565b391b361b380a3a4936083a953a05360b253b143b1a0b180b150b140b1b031 box27702_13_gram11_run0_eq (box27702_13_gram11_run32_eq)

def box27702_13_gram11 : Tree 12 := .close 40 0x706270b476a3a673b76273b1b7a1b26121607620732071b470b4618370b1b7a1b741b49071a481939083b062a6b5a1b565b391b361b380a3a4936083a953a05360b253b143b1a0b180b150b140b1b031
private theorem box27702_13_gram11_checked : box27702_13_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram11_run (by decide +kernel)

def box27702_13_gram7 : Tree 12 := .split 18 0xba83a09186b9a3b8a1b5a193ba83a983b083a0839863809163b9a3b898b391b3ba83ba53 1 11 (37583844222429) box27702_13_gram8 box27702_13_gram11
private theorem box27702_13_gram7_checked : box27702_13_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram7_run box27702_13_gram7_left_eq box27702_13_gram7_right_eq box27702_13_gram8_checked box27702_13_gram11_checked

private def box27702_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram6_right.bind (run row27702Orientation.signs 6 0xa6b3a98363b998b361b3ba83))).map Grid.toRows)
private def box27702_13_gram12_run0 : Option (Grid 12) := box27702_13_gram12_run0Rows.map Grid.ofRows
private theorem box27702_13_gram12_run0_eq : (box27702_13_gram6_right.bind (run row27702Orientation.signs 6 0xa6b3a98363b998b361b3ba83)) = box27702_13_gram12_run0 := by decide +kernel

private theorem box27702_13_gram12_run : box27702_13_gram6_right.bind (run row27702Orientation.signs 6 0xa6b3a98363b998b361b3ba83) = box27702_13_gram12_run0 :=
  box27702_13_gram12_run0_eq

private def box27702_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram12_run0 0 0 1 11 (37583844222429) false).map Grid.toRows)
private def box27702_13_gram12_left : Option (Grid 12) := box27702_13_gram12_leftRows.map Grid.ofRows
private theorem box27702_13_gram12_left_eq : splitChild? row27702Orientation.signs box27702_13_gram12_run0 0 0 1 11 (37583844222429) false = box27702_13_gram12_left := by decide +kernel

private def box27702_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram12_run0 0 0 1 11 (37583844222429) true).map Grid.toRows)
private def box27702_13_gram12_right : Option (Grid 12) := box27702_13_gram12_rightRows.map Grid.ofRows
private theorem box27702_13_gram12_right_eq : splitChild? row27702Orientation.signs box27702_13_gram12_run0 0 0 1 11 (37583844222429) true = box27702_13_gram12_right := by decide +kernel

private def box27702_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram12_left.bind (run row27702Orientation.signs 32 0x431043b940b2b42142a7a263a632321032b992b6a274a26342b1b26121b0321032b9b26121b092b6b26121b061b36193b26161b991b321b091b881b3a49343b1b031))).map Grid.toRows)
private def box27702_13_gram13_run0 : Option (Grid 12) := box27702_13_gram13_run0Rows.map Grid.ofRows
private theorem box27702_13_gram13_run0_eq : (box27702_13_gram12_left.bind (run row27702Orientation.signs 32 0x431043b940b2b42142a7a263a632321032b992b6a274a26342b1b26121b0321032b9b26121b092b6b26121b061b36193b26161b991b321b091b881b3a49343b1b031)) = box27702_13_gram13_run0 := by decide +kernel

private def box27702_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram13_run0.bind (run row27702Orientation.signs 1 0x4310))).map Grid.toRows)
private def box27702_13_gram13_run32 : Option (Grid 12) := box27702_13_gram13_run32Rows.map Grid.ofRows
private theorem box27702_13_gram13_run32_eq : (box27702_13_gram13_run0.bind (run row27702Orientation.signs 1 0x4310)) = box27702_13_gram13_run32 := by decide +kernel

private theorem box27702_13_gram13_run : box27702_13_gram12_left.bind (run row27702Orientation.signs 33 0x431043b940b2b42142a7a263a632321032b992b6a274a26342b1b26121b0321032b9b26121b092b6b26121b061b36193b26161b991b321b091b881b3a49343b1b031) = box27702_13_gram13_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x431043b940b2b42142a7a263a632321032b992b6a274a26342b1b26121b0321032b9b26121b092b6b26121b061b36193b26161b991b321b091b881b3a49343b1b031 box27702_13_gram13_run0_eq (box27702_13_gram13_run32_eq)

def box27702_13_gram13 : Tree 12 := .close 33 0x431043b940b2b42142a7a263a632321032b992b6a274a26342b1b26121b0321032b9b26121b092b6b26121b061b36193b26161b991b321b091b881b3a49343b1b031
private theorem box27702_13_gram13_checked : box27702_13_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram13_run (by decide +kernel)

private def box27702_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram12_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_13_gram14_run0 : Option (Grid 12) := box27702_13_gram14_run0Rows.map Grid.ofRows
private theorem box27702_13_gram14_run0_eq : (box27702_13_gram12_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_13_gram14_run0 := by decide +kernel

private theorem box27702_13_gram14_run : box27702_13_gram12_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_13_gram14_run0 :=
  box27702_13_gram14_run0_eq

private def box27702_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram14_run0 0 0 3 11 (-139044328314935) false).map Grid.toRows)
private def box27702_13_gram14_left : Option (Grid 12) := box27702_13_gram14_leftRows.map Grid.ofRows
private theorem box27702_13_gram14_left_eq : splitChild? row27702Orientation.signs box27702_13_gram14_run0 0 0 3 11 (-139044328314935) false = box27702_13_gram14_left := by decide +kernel

private def box27702_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram14_run0 0 0 3 11 (-139044328314935) true).map Grid.toRows)
private def box27702_13_gram14_right : Option (Grid 12) := box27702_13_gram14_rightRows.map Grid.ofRows
private theorem box27702_13_gram14_right_eq : splitChild? row27702Orientation.signs box27702_13_gram14_run0 0 0 3 11 (-139044328314935) true = box27702_13_gram14_right := by decide +kernel

private def box27702_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3b062b26121b06083b26121b080b3b062b261216061839083608380b1b031a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1))).map Grid.toRows)
private def box27702_13_gram15_run0 : Option (Grid 12) := box27702_13_gram15_run0Rows.map Grid.ofRows
private theorem box27702_13_gram15_run0_eq : (box27702_13_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3b062b26121b06083b26121b080b3b062b261216061839083608380b1b031a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1)) = box27702_13_gram15_run0 := by decide +kernel

private def box27702_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram15_run0.bind (run row27702Orientation.signs 23 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3))).map Grid.toRows)
private def box27702_13_gram15_run32 : Option (Grid 12) := box27702_13_gram15_run32Rows.map Grid.ofRows
private theorem box27702_13_gram15_run32_eq : (box27702_13_gram15_run0.bind (run row27702Orientation.signs 23 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3)) = box27702_13_gram15_run32 := by decide +kernel

private theorem box27702_13_gram15_run : box27702_13_gram14_left.bind (run row27702Orientation.signs 55 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3b062b26121b06083b26121b080b3b062b261216061839083608380b1b031a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1) = box27702_13_gram15_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3b062b26121b06083b26121b080b3b062b261216061839083608380b1b031a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1 box27702_13_gram15_run0_eq (box27702_13_gram15_run32_eq)

def box27702_13_gram15 : Tree 12 := .close 55 0xb42042a7b263a263321021b4b263b26142b061b942a791b3a26391b021b0b4903210b06221b06083b26121b080b3b062b26121b06083b26121b080b3b062b261216061839083608380b1b031a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1
private theorem box27702_13_gram15_checked : box27702_13_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram15_run (by decide +kernel)

private def box27702_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram14_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a65365b143b1b2613261b4903210a6b361b3a9836183908380b121b086b963b998b381b340b1b031))).map Grid.toRows)
private def box27702_13_gram16_run0 : Option (Grid 12) := box27702_13_gram16_run0Rows.map Grid.ofRows
private theorem box27702_13_gram16_run0_eq : (box27702_13_gram14_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a65365b143b1b2613261b4903210a6b361b3a9836183908380b121b086b963b998b381b340b1b031)) = box27702_13_gram16_run0 := by decide +kernel

private theorem box27702_13_gram16_run : box27702_13_gram14_right.bind (run row27702Orientation.signs 24 0xb42042a7a493a263a65365b143b1b2613261b4903210a6b361b3a9836183908380b121b086b963b998b381b340b1b031) = box27702_13_gram16_run0 :=
  box27702_13_gram16_run0_eq

def box27702_13_gram16 : Tree 12 := .close 24 0xb42042a7a493a263a65365b143b1b2613261b4903210a6b361b3a9836183908380b121b086b963b998b381b340b1b031
private theorem box27702_13_gram16_checked : box27702_13_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram16_run (by decide +kernel)

def box27702_13_gram14 : Tree 12 := .split 1 0xb041 3 11 (-139044328314935) box27702_13_gram15 box27702_13_gram16
private theorem box27702_13_gram14_checked : box27702_13_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram14_run box27702_13_gram14_left_eq box27702_13_gram14_right_eq box27702_13_gram15_checked box27702_13_gram16_checked

def box27702_13_gram12 : Tree 12 := .split 6 0xa6b3a98363b998b361b3ba83 1 11 (37583844222429) box27702_13_gram13 box27702_13_gram14
private theorem box27702_13_gram12_checked : box27702_13_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram12_run box27702_13_gram12_left_eq box27702_13_gram12_right_eq box27702_13_gram13_checked box27702_13_gram14_checked

def box27702_13_gram6 : Tree 12 := .split 0 0x0 3 11 (-148300785629297) box27702_13_gram7 box27702_13_gram12
private theorem box27702_13_gram6_checked : box27702_13_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram6_run box27702_13_gram6_left_eq box27702_13_gram6_right_eq box27702_13_gram7_checked box27702_13_gram12_checked

private theorem box27702_13_gram17_run : box27702_13_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram5_right

private def box27702_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_right 0 0 3 11 (-148300785629297) false).map Grid.toRows)
private def box27702_13_gram17_left : Option (Grid 12) := box27702_13_gram17_leftRows.map Grid.ofRows
private theorem box27702_13_gram17_left_eq : splitChild? row27702Orientation.signs box27702_13_gram5_right 0 0 3 11 (-148300785629297) false = box27702_13_gram17_left := by decide +kernel

private def box27702_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram5_right 0 0 3 11 (-148300785629297) true).map Grid.toRows)
private def box27702_13_gram17_right : Option (Grid 12) := box27702_13_gram17_rightRows.map Grid.ofRows
private theorem box27702_13_gram17_right_eq : splitChild? row27702Orientation.signs box27702_13_gram5_right 0 0 3 11 (-148300785629297) true = box27702_13_gram17_right := by decide +kernel

private def box27702_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram17_left.bind (run row27702Orientation.signs 26 0x6041642042a761b3a493a9836083a2634031321086b963b9a3b821b6a6b580b498b365b361b38493ba83ba5360b253b143b1b031))).map Grid.toRows)
private def box27702_13_gram18_run0 : Option (Grid 12) := box27702_13_gram18_run0Rows.map Grid.ofRows
private theorem box27702_13_gram18_run0_eq : (box27702_13_gram17_left.bind (run row27702Orientation.signs 26 0x6041642042a761b3a493a9836083a2634031321086b963b9a3b821b6a6b580b498b365b361b38493ba83ba5360b253b143b1b031)) = box27702_13_gram18_run0 := by decide +kernel

private theorem box27702_13_gram18_run : box27702_13_gram17_left.bind (run row27702Orientation.signs 26 0x6041642042a761b3a493a9836083a2634031321086b963b9a3b821b6a6b580b498b365b361b38493ba83ba5360b253b143b1b031) = box27702_13_gram18_run0 :=
  box27702_13_gram18_run0_eq

def box27702_13_gram18 : Tree 12 := .close 26 0x6041642042a761b3a493a9836083a2634031321086b963b9a3b821b6a6b580b498b365b361b38493ba83ba5360b253b143b1b031
private theorem box27702_13_gram18_checked : box27702_13_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram18_run (by decide +kernel)

private def box27702_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3))).map Grid.toRows)
private def box27702_13_gram19_run0 : Option (Grid 12) := box27702_13_gram19_run0Rows.map Grid.ofRows
private theorem box27702_13_gram19_run0_eq : (box27702_13_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3)) = box27702_13_gram19_run0 := by decide +kernel

private theorem box27702_13_gram19_run : box27702_13_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3) = box27702_13_gram19_run0 :=
  box27702_13_gram19_run0_eq

private def box27702_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram19_run0 0 0 1 11 (57386948462633) false).map Grid.toRows)
private def box27702_13_gram19_left : Option (Grid 12) := box27702_13_gram19_leftRows.map Grid.ofRows
private theorem box27702_13_gram19_left_eq : splitChild? row27702Orientation.signs box27702_13_gram19_run0 0 0 1 11 (57386948462633) false = box27702_13_gram19_left := by decide +kernel

private def box27702_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram19_run0 0 0 1 11 (57386948462633) true).map Grid.toRows)
private def box27702_13_gram19_right : Option (Grid 12) := box27702_13_gram19_rightRows.map Grid.ofRows
private theorem box27702_13_gram19_right_eq : splitChild? row27702Orientation.signs box27702_13_gram19_run0 0 0 1 11 (57386948462633) true = box27702_13_gram19_right := by decide +kernel

private def box27702_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031))).map Grid.toRows)
private def box27702_13_gram20_run0 : Option (Grid 12) := box27702_13_gram20_run0Rows.map Grid.ofRows
private theorem box27702_13_gram20_run0_eq : (box27702_13_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031)) = box27702_13_gram20_run0 := by decide +kernel

private theorem box27702_13_gram20_run : box27702_13_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031) = box27702_13_gram20_run0 :=
  box27702_13_gram20_run0_eq

private def box27702_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram20_run0 0 0 3 11 (-139044328314935) false).map Grid.toRows)
private def box27702_13_gram20_left : Option (Grid 12) := box27702_13_gram20_leftRows.map Grid.ofRows
private theorem box27702_13_gram20_left_eq : splitChild? row27702Orientation.signs box27702_13_gram20_run0 0 0 3 11 (-139044328314935) false = box27702_13_gram20_left := by decide +kernel

private def box27702_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram20_run0 0 0 3 11 (-139044328314935) true).map Grid.toRows)
private def box27702_13_gram20_right : Option (Grid 12) := box27702_13_gram20_rightRows.map Grid.ofRows
private theorem box27702_13_gram20_right_eq : splitChild? row27702Orientation.signs box27702_13_gram20_run0 0 0 3 11 (-139044328314935) true = box27702_13_gram20_right := by decide +kernel

private def box27702_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b2612160a9836183608386b963b9a3b852b698b3a6b365b361b3ba83b083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_13_gram21_run0 : Option (Grid 12) := box27702_13_gram21_run0Rows.map Grid.ofRows
private theorem box27702_13_gram21_run0_eq : (box27702_13_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b2612160a9836183608386b963b9a3b852b698b3a6b365b361b3ba83b083ba5360b243b180b1b031)) = box27702_13_gram21_run0 := by decide +kernel

private theorem box27702_13_gram21_run : box27702_13_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b2612160a9836183608386b963b9a3b852b698b3a6b365b361b3ba83b083ba5360b243b180b1b031) = box27702_13_gram21_run0 :=
  box27702_13_gram21_run0_eq

def box27702_13_gram21 : Tree 12 := .close 29 0xb42042a7a493b263a263b0623250521050b1b2612160a9836183608386b963b9a3b852b698b3a6b365b361b3ba83b083ba5360b243b180b1b031
private theorem box27702_13_gram21_checked : box27702_13_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram21_run (by decide +kernel)

private def box27702_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram20_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261b4905490216061b3a98361839083608386b963b998b3a6b381b380b3ba8380b150b1b031))).map Grid.toRows)
private def box27702_13_gram22_run0 : Option (Grid 12) := box27702_13_gram22_run0Rows.map Grid.ofRows
private theorem box27702_13_gram22_run0_eq : (box27702_13_gram20_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261b4905490216061b3a98361839083608386b963b998b3a6b381b380b3ba8380b150b1b031)) = box27702_13_gram22_run0 := by decide +kernel

private def box27702_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram22_run0.bind (run row27702Orientation.signs 3 0xb26121b0b261))).map Grid.toRows)
private def box27702_13_gram22_run32 : Option (Grid 12) := box27702_13_gram22_run32Rows.map Grid.ofRows
private theorem box27702_13_gram22_run32_eq : (box27702_13_gram22_run0.bind (run row27702Orientation.signs 3 0xb26121b0b261)) = box27702_13_gram22_run32 := by decide +kernel

private theorem box27702_13_gram22_run : box27702_13_gram20_right.bind (run row27702Orientation.signs 35 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261b4905490216061b3a98361839083608386b963b998b3a6b381b380b3ba8380b150b1b031) = box27702_13_gram22_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261b4905490216061b3a98361839083608386b963b998b3a6b381b380b3ba8380b150b1b031 box27702_13_gram22_run0_eq (box27702_13_gram22_run32_eq)

private def box27702_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram22_run32 0 0 1 11 (52436172402582) false).map Grid.toRows)
private def box27702_13_gram22_left : Option (Grid 12) := box27702_13_gram22_leftRows.map Grid.ofRows
private theorem box27702_13_gram22_left_eq : splitChild? row27702Orientation.signs box27702_13_gram22_run32 0 0 1 11 (52436172402582) false = box27702_13_gram22_left := by decide +kernel

private def box27702_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram22_run32 0 0 1 11 (52436172402582) true).map Grid.toRows)
private def box27702_13_gram22_right : Option (Grid 12) := box27702_13_gram22_rightRows.map Grid.ofRows
private theorem box27702_13_gram22_right_eq : splitChild? row27702Orientation.signs box27702_13_gram22_run32 0 0 1 11 (52436172402582) true = box27702_13_gram22_right := by decide +kernel

private def box27702_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram22_left.bind (run row27702Orientation.signs 32 0x32a5a274a453a253a47254b143b1a2b152b142b1b261534154b052b021b0b490549061b942a7a1b591b3a4939083b263a26343b180b150b140b1b261b03191b021b03210))).map Grid.toRows)
private def box27702_13_gram23_run0 : Option (Grid 12) := box27702_13_gram23_run0Rows.map Grid.ofRows
private theorem box27702_13_gram23_run0_eq : (box27702_13_gram22_left.bind (run row27702Orientation.signs 32 0x32a5a274a453a253a47254b143b1a2b152b142b1b261534154b052b021b0b490549061b942a7a1b591b3a4939083b263a26343b180b150b140b1b261b03191b021b03210)) = box27702_13_gram23_run0 := by decide +kernel

private def box27702_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram23_run0.bind (run row27702Orientation.signs 2 0x32a5a274))).map Grid.toRows)
private def box27702_13_gram23_run32 : Option (Grid 12) := box27702_13_gram23_run32Rows.map Grid.ofRows
private theorem box27702_13_gram23_run32_eq : (box27702_13_gram23_run0.bind (run row27702Orientation.signs 2 0x32a5a274)) = box27702_13_gram23_run32 := by decide +kernel

private theorem box27702_13_gram23_run : box27702_13_gram22_left.bind (run row27702Orientation.signs 34 0x32a5a274a453a253a47254b143b1a2b152b142b1b261534154b052b021b0b490549061b942a7a1b591b3a4939083b263a26343b180b150b140b1b261b03191b021b03210) = box27702_13_gram23_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x32a5a274a453a253a47254b143b1a2b152b142b1b261534154b052b021b0b490549061b942a7a1b591b3a4939083b263a26343b180b150b140b1b261b03191b021b03210 box27702_13_gram23_run0_eq (box27702_13_gram23_run32_eq)

def box27702_13_gram23 : Tree 12 := .close 34 0x32a5a274a453a253a47254b143b1a2b152b142b1b261534154b052b021b0b490549061b942a7a1b591b3a4939083b263a26343b180b150b140b1b261b03191b021b03210
private theorem box27702_13_gram23_checked : box27702_13_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram23_run (by decide +kernel)

private def box27702_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram22_right.bind (run row27702Orientation.signs 22 0x42a7a453a25354b143b152b1534152b042b021b0b490a4939083b26354b143b180b150b1b261b03121b03210))).map Grid.toRows)
private def box27702_13_gram24_run0 : Option (Grid 12) := box27702_13_gram24_run0Rows.map Grid.ofRows
private theorem box27702_13_gram24_run0_eq : (box27702_13_gram22_right.bind (run row27702Orientation.signs 22 0x42a7a453a25354b143b152b1534152b042b021b0b490a4939083b26354b143b180b150b1b261b03121b03210)) = box27702_13_gram24_run0 := by decide +kernel

private theorem box27702_13_gram24_run : box27702_13_gram22_right.bind (run row27702Orientation.signs 22 0x42a7a453a25354b143b152b1534152b042b021b0b490a4939083b26354b143b180b150b1b261b03121b03210) = box27702_13_gram24_run0 :=
  box27702_13_gram24_run0_eq

def box27702_13_gram24 : Tree 12 := .close 22 0x42a7a453a25354b143b152b1534152b042b021b0b490a4939083b26354b143b180b150b1b261b03121b03210
private theorem box27702_13_gram24_checked : box27702_13_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram24_run (by decide +kernel)

def box27702_13_gram22 : Tree 12 := .split 35 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261b4905490216061b3a98361839083608386b963b998b3a6b381b380b3ba8380b150b1b031 1 11 (52436172402582) box27702_13_gram23 box27702_13_gram24
private theorem box27702_13_gram22_checked : box27702_13_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram22_run box27702_13_gram22_left_eq box27702_13_gram22_right_eq box27702_13_gram23_checked box27702_13_gram24_checked

def box27702_13_gram20 : Tree 12 := .split 5 0xb062608380b1b083b031 3 11 (-139044328314935) box27702_13_gram21 box27702_13_gram22
private theorem box27702_13_gram20_checked : box27702_13_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram20_run box27702_13_gram20_left_eq box27702_13_gram20_right_eq box27702_13_gram21_checked box27702_13_gram22_checked

private def box27702_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram19_right.bind (run row27702Orientation.signs 19 0x534154b150b1b49054908193b0625041403191b39083608360b254b143b180b150b1b041b031))).map Grid.toRows)
private def box27702_13_gram25_run0 : Option (Grid 12) := box27702_13_gram25_run0Rows.map Grid.ofRows
private theorem box27702_13_gram25_run0_eq : (box27702_13_gram19_right.bind (run row27702Orientation.signs 19 0x534154b150b1b49054908193b0625041403191b39083608360b254b143b180b150b1b041b031)) = box27702_13_gram25_run0 := by decide +kernel

private theorem box27702_13_gram25_run : box27702_13_gram19_right.bind (run row27702Orientation.signs 19 0x534154b150b1b49054908193b0625041403191b39083608360b254b143b180b150b1b041b031) = box27702_13_gram25_run0 :=
  box27702_13_gram25_run0_eq

private def box27702_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram25_run0 0 0 3 11 (-139044328314935) false).map Grid.toRows)
private def box27702_13_gram25_left : Option (Grid 12) := box27702_13_gram25_leftRows.map Grid.ofRows
private theorem box27702_13_gram25_left_eq : splitChild? row27702Orientation.signs box27702_13_gram25_run0 0 0 3 11 (-139044328314935) false = box27702_13_gram25_left := by decide +kernel

private def box27702_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram25_run0 0 0 3 11 (-139044328314935) true).map Grid.toRows)
private def box27702_13_gram25_right : Option (Grid 12) := box27702_13_gram25_rightRows.map Grid.ofRows
private theorem box27702_13_gram25_right_eq : splitChild? row27702Orientation.signs box27702_13_gram25_run0 0 0 3 11 (-139044328314935) true = box27702_13_gram25_right := by decide +kernel

private def box27702_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram25_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3))).map Grid.toRows)
private def box27702_13_gram26_run0 : Option (Grid 12) := box27702_13_gram26_run0Rows.map Grid.ofRows
private theorem box27702_13_gram26_run0_eq : (box27702_13_gram25_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3)) = box27702_13_gram26_run0 := by decide +kernel

private theorem box27702_13_gram26_run : box27702_13_gram25_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3) = box27702_13_gram26_run0 :=
  box27702_13_gram26_run0_eq

def box27702_13_gram26 : Tree 12 := .close 7 0x312032b992b6b263321021b661b3
private theorem box27702_13_gram26_checked : box27702_13_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram26_run (by decide +kernel)

private def box27702_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram25_right.bind (run row27702Orientation.signs 32 0xb241b2402130b42032b942a792b6b263a263a653b261534132505210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53))).map Grid.toRows)
private def box27702_13_gram27_run0 : Option (Grid 12) := box27702_13_gram27_run0Rows.map Grid.ofRows
private theorem box27702_13_gram27_run0_eq : (box27702_13_gram25_right.bind (run row27702Orientation.signs 32 0xb241b2402130b42032b942a792b6b263a263a653b261534132505210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53)) = box27702_13_gram27_run0 := by decide +kernel

private def box27702_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram27_run0.bind (run row27702Orientation.signs 2 0xb241b240))).map Grid.toRows)
private def box27702_13_gram27_run32 : Option (Grid 12) := box27702_13_gram27_run32Rows.map Grid.ofRows
private theorem box27702_13_gram27_run32_eq : (box27702_13_gram27_run0.bind (run row27702Orientation.signs 2 0xb241b240)) = box27702_13_gram27_run32 := by decide +kernel

private theorem box27702_13_gram27_run : box27702_13_gram25_right.bind (run row27702Orientation.signs 34 0xb241b2402130b42032b942a792b6b263a263a653b261534132505210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53) = box27702_13_gram27_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb241b2402130b42032b942a792b6b263a263a653b261534132505210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53 box27702_13_gram27_run0_eq (box27702_13_gram27_run32_eq)

def box27702_13_gram27 : Tree 12 := .close 34 0xb241b2402130b42032b942a792b6b263a263a653b261534132505210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53
private theorem box27702_13_gram27_checked : box27702_13_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram27_run (by decide +kernel)

def box27702_13_gram25 : Tree 12 := .split 19 0x534154b150b1b49054908193b0625041403191b39083608360b254b143b180b150b1b041b031 3 11 (-139044328314935) box27702_13_gram26 box27702_13_gram27
private theorem box27702_13_gram25_checked : box27702_13_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram25_run box27702_13_gram25_left_eq box27702_13_gram25_right_eq box27702_13_gram26_checked box27702_13_gram27_checked

def box27702_13_gram19 : Tree 12 := .split 5 0x809186b963b998b391b3 1 11 (57386948462633) box27702_13_gram20 box27702_13_gram25
private theorem box27702_13_gram19_checked : box27702_13_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram19_run box27702_13_gram19_left_eq box27702_13_gram19_right_eq box27702_13_gram20_checked box27702_13_gram25_checked

def box27702_13_gram17 : Tree 12 := .split 0 0x0 3 11 (-148300785629297) box27702_13_gram18 box27702_13_gram19
private theorem box27702_13_gram17_checked : box27702_13_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram17_run box27702_13_gram17_left_eq box27702_13_gram17_right_eq box27702_13_gram18_checked box27702_13_gram19_checked

def box27702_13_gram5 : Tree 12 := .split 8 0xa3b8ba839863a95363b9a3b8a6b565b3 1 11 (47485396342531) box27702_13_gram6 box27702_13_gram17
private theorem box27702_13_gram5_checked : box27702_13_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram5_run box27702_13_gram5_left_eq box27702_13_gram5_right_eq box27702_13_gram6_checked box27702_13_gram17_checked

def box27702_13_gram3 : Tree 12 := .split 0 0x0 3 11 (-166813700258021) box27702_13_gram4 box27702_13_gram5
private theorem box27702_13_gram3_checked : box27702_13_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram3_run box27702_13_gram3_left_eq box27702_13_gram3_right_eq box27702_13_gram4_checked box27702_13_gram5_checked

private def box27702_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram2_right.bind (run row27702Orientation.signs 12 0xa6b5a3b865b3ba834031b310a3b843b150b1b341b041b031))).map Grid.toRows)
private def box27702_13_gram28_run0 : Option (Grid 12) := box27702_13_gram28_run0Rows.map Grid.ofRows
private theorem box27702_13_gram28_run0_eq : (box27702_13_gram2_right.bind (run row27702Orientation.signs 12 0xa6b5a3b865b3ba834031b310a3b843b150b1b341b041b031)) = box27702_13_gram28_run0 := by decide +kernel

private theorem box27702_13_gram28_run : box27702_13_gram2_right.bind (run row27702Orientation.signs 12 0xa6b5a3b865b3ba834031b310a3b843b150b1b341b041b031) = box27702_13_gram28_run0 :=
  box27702_13_gram28_run0_eq

private def box27702_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram28_run0 0 0 3 11 (-151397623298079) false).map Grid.toRows)
private def box27702_13_gram28_left : Option (Grid 12) := box27702_13_gram28_leftRows.map Grid.ofRows
private theorem box27702_13_gram28_left_eq : splitChild? row27702Orientation.signs box27702_13_gram28_run0 0 0 3 11 (-151397623298079) false = box27702_13_gram28_left := by decide +kernel

private def box27702_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram28_run0 0 0 3 11 (-151397623298079) true).map Grid.toRows)
private def box27702_13_gram28_right : Option (Grid 12) := box27702_13_gram28_rightRows.map Grid.ofRows
private theorem box27702_13_gram28_right_eq : splitChild? row27702Orientation.signs box27702_13_gram28_run0 0 0 3 11 (-151397623298079) true = box27702_13_gram28_right := by decide +kernel

private def box27702_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram28_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_13_gram29_run0 : Option (Grid 12) := box27702_13_gram29_run0Rows.map Grid.ofRows
private theorem box27702_13_gram29_run0_eq : (box27702_13_gram28_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_13_gram29_run0 := by decide +kernel

private theorem box27702_13_gram29_run : box27702_13_gram28_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_13_gram29_run0 :=
  box27702_13_gram29_run0_eq

def box27702_13_gram29 : Tree 12 := .close 1 0xb031
private theorem box27702_13_gram29_checked : box27702_13_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram29_run (by decide +kernel)

private def box27702_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram28_right.bind (run row27702Orientation.signs 17 0x908380915490914061b384938193908360839863809186b963b998b391b3b493ba83))).map Grid.toRows)
private def box27702_13_gram30_run0 : Option (Grid 12) := box27702_13_gram30_run0Rows.map Grid.ofRows
private theorem box27702_13_gram30_run0_eq : (box27702_13_gram28_right.bind (run row27702Orientation.signs 17 0x908380915490914061b384938193908360839863809186b963b998b391b3b493ba83)) = box27702_13_gram30_run0 := by decide +kernel

private theorem box27702_13_gram30_run : box27702_13_gram28_right.bind (run row27702Orientation.signs 17 0x908380915490914061b384938193908360839863809186b963b998b391b3b493ba83) = box27702_13_gram30_run0 :=
  box27702_13_gram30_run0_eq

private def box27702_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram30_run0 0 0 1 11 (87091604822939) false).map Grid.toRows)
private def box27702_13_gram30_left : Option (Grid 12) := box27702_13_gram30_leftRows.map Grid.ofRows
private theorem box27702_13_gram30_left_eq : splitChild? row27702Orientation.signs box27702_13_gram30_run0 0 0 1 11 (87091604822939) false = box27702_13_gram30_left := by decide +kernel

private def box27702_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram30_run0 0 0 1 11 (87091604822939) true).map Grid.toRows)
private def box27702_13_gram30_right : Option (Grid 12) := box27702_13_gram30_rightRows.map Grid.ofRows
private theorem box27702_13_gram30_right_eq : splitChild? row27702Orientation.signs box27702_13_gram30_run0 0 0 1 11 (87091604822939) true = box27702_13_gram30_right := by decide +kernel

private def box27702_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram30_left.bind (run row27702Orientation.signs 30 0xb062b04242b0b490b24042a79083b263a263a653534142b03250a4b852b680b465b3846365b154b16481534152b0b490b26061b960b254b150b1b031))).map Grid.toRows)
private def box27702_13_gram31_run0 : Option (Grid 12) := box27702_13_gram31_run0Rows.map Grid.ofRows
private theorem box27702_13_gram31_run0_eq : (box27702_13_gram30_left.bind (run row27702Orientation.signs 30 0xb062b04242b0b490b24042a79083b263a263a653534142b03250a4b852b680b465b3846365b154b16481534152b0b490b26061b960b254b150b1b031)) = box27702_13_gram31_run0 := by decide +kernel

private theorem box27702_13_gram31_run : box27702_13_gram30_left.bind (run row27702Orientation.signs 30 0xb062b04242b0b490b24042a79083b263a263a653534142b03250a4b852b680b465b3846365b154b16481534152b0b490b26061b960b254b150b1b031) = box27702_13_gram31_run0 :=
  box27702_13_gram31_run0_eq

def box27702_13_gram31 : Tree 12 := .close 30 0xb062b04242b0b490b24042a79083b263a263a653534142b03250a4b852b680b465b3846365b154b16481534152b0b490b26061b960b254b150b1b031
private theorem box27702_13_gram31_checked : box27702_13_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram31_run (by decide +kernel)

private def box27702_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram30_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_13_gram32_run0 : Option (Grid 12) := box27702_13_gram32_run0Rows.map Grid.ofRows
private theorem box27702_13_gram32_run0_eq : (box27702_13_gram30_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_13_gram32_run0 := by decide +kernel

private theorem box27702_13_gram32_run : box27702_13_gram30_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_13_gram32_run0 :=
  box27702_13_gram32_run0_eq

def box27702_13_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_13_gram32_checked : box27702_13_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram32_run (by decide +kernel)

def box27702_13_gram30 : Tree 12 := .split 17 0x908380915490914061b384938193908360839863809186b963b998b391b3b493ba83 1 11 (87091604822939) box27702_13_gram31 box27702_13_gram32
private theorem box27702_13_gram30_checked : box27702_13_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram30_run box27702_13_gram30_left_eq box27702_13_gram30_right_eq box27702_13_gram31_checked box27702_13_gram32_checked

def box27702_13_gram28 : Tree 12 := .split 12 0xa6b5a3b865b3ba834031b310a3b843b150b1b341b041b031 3 11 (-151397623298079) box27702_13_gram29 box27702_13_gram30
private theorem box27702_13_gram28_checked : box27702_13_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram28_run box27702_13_gram28_left_eq box27702_13_gram28_right_eq box27702_13_gram29_checked box27702_13_gram30_checked

def box27702_13_gram2 : Tree 12 := .split 1 0xba53 1 11 (67288500582735) box27702_13_gram3 box27702_13_gram28
theorem box27702_13_gram2_checked : box27702_13_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram2_run box27702_13_gram2_left_eq box27702_13_gram2_right_eq box27702_13_gram3_checked box27702_13_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
