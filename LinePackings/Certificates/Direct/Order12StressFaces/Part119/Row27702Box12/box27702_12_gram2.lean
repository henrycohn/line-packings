module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_12_gram2_run0 : Option (Grid 12) := box27702_12_gram2_run0Rows.map Grid.ofRows
private theorem box27702_12_gram2_run0_eq : (box27702_12_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_12_gram2_run0 := by decide +kernel

private theorem box27702_12_gram2_run : box27702_12_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_12_gram2_run0 :=
  box27702_12_gram2_run0_eq

private def box27702_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram2_run0 0 0 1 11 (66671194156144) false).map Grid.toRows)
private def box27702_12_gram2_left : Option (Grid 12) := box27702_12_gram2_leftRows.map Grid.ofRows
private theorem box27702_12_gram2_left_eq : splitChild? row27702Orientation.signs box27702_12_gram2_run0 0 0 1 11 (66671194156144) false = box27702_12_gram2_left := by decide +kernel

private def box27702_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram2_run0 0 0 1 11 (66671194156144) true).map Grid.toRows)
private def box27702_12_gram2_right : Option (Grid 12) := box27702_12_gram2_rightRows.map Grid.ofRows
private theorem box27702_12_gram2_right_eq : splitChild? row27702Orientation.signs box27702_12_gram2_run0 0 0 1 11 (66671194156144) true = box27702_12_gram2_right := by decide +kernel

private theorem box27702_12_gram3_run : box27702_12_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram2_left

private def box27702_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram2_left 0 0 3 11 (-167954483563818) false).map Grid.toRows)
private def box27702_12_gram3_left : Option (Grid 12) := box27702_12_gram3_leftRows.map Grid.ofRows
private theorem box27702_12_gram3_left_eq : splitChild? row27702Orientation.signs box27702_12_gram2_left 0 0 3 11 (-167954483563818) false = box27702_12_gram3_left := by decide +kernel

private def box27702_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram2_left 0 0 3 11 (-167954483563818) true).map Grid.toRows)
private def box27702_12_gram3_right : Option (Grid 12) := box27702_12_gram3_rightRows.map Grid.ofRows
private theorem box27702_12_gram3_right_eq : splitChild? row27702Orientation.signs box27702_12_gram2_left 0 0 3 11 (-167954483563818) true = box27702_12_gram3_right := by decide +kernel

private def box27702_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53))).map Grid.toRows)
private def box27702_12_gram4_run0 : Option (Grid 12) := box27702_12_gram4_run0Rows.map Grid.ofRows
private theorem box27702_12_gram4_run0_eq : (box27702_12_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53)) = box27702_12_gram4_run0 := by decide +kernel

private theorem box27702_12_gram4_run : box27702_12_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53) = box27702_12_gram4_run0 :=
  box27702_12_gram4_run0_eq

def box27702_12_gram4 : Tree 12 := .close 3 0xb3a8a3b5ba53
private theorem box27702_12_gram4_checked : box27702_12_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram4_run (by decide +kernel)

private def box27702_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram3_right.bind (run row27702Orientation.signs 8 0x82a3a3b8ba83a95363b9a3b8a6b565b3))).map Grid.toRows)
private def box27702_12_gram5_run0 : Option (Grid 12) := box27702_12_gram5_run0Rows.map Grid.ofRows
private theorem box27702_12_gram5_run0_eq : (box27702_12_gram3_right.bind (run row27702Orientation.signs 8 0x82a3a3b8ba83a95363b9a3b8a6b565b3)) = box27702_12_gram5_run0 := by decide +kernel

private theorem box27702_12_gram5_run : box27702_12_gram3_right.bind (run row27702Orientation.signs 8 0x82a3a3b8ba83a95363b9a3b8a6b565b3) = box27702_12_gram5_run0 :=
  box27702_12_gram5_run0_eq

private def box27702_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_run0 0 0 1 11 (46629677820301) false).map Grid.toRows)
private def box27702_12_gram5_left : Option (Grid 12) := box27702_12_gram5_leftRows.map Grid.ofRows
private theorem box27702_12_gram5_left_eq : splitChild? row27702Orientation.signs box27702_12_gram5_run0 0 0 1 11 (46629677820301) false = box27702_12_gram5_left := by decide +kernel

private def box27702_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_run0 0 0 1 11 (46629677820301) true).map Grid.toRows)
private def box27702_12_gram5_right : Option (Grid 12) := box27702_12_gram5_rightRows.map Grid.ofRows
private theorem box27702_12_gram5_right_eq : splitChild? row27702Orientation.signs box27702_12_gram5_run0 0 0 1 11 (46629677820301) true = box27702_12_gram5_right := by decide +kernel

private theorem box27702_12_gram6_run : box27702_12_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram5_left

private def box27702_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_left 0 0 3 11 (-148585433793866) false).map Grid.toRows)
private def box27702_12_gram6_left : Option (Grid 12) := box27702_12_gram6_leftRows.map Grid.ofRows
private theorem box27702_12_gram6_left_eq : splitChild? row27702Orientation.signs box27702_12_gram5_left 0 0 3 11 (-148585433793866) false = box27702_12_gram6_left := by decide +kernel

private def box27702_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_left 0 0 3 11 (-148585433793866) true).map Grid.toRows)
private def box27702_12_gram6_right : Option (Grid 12) := box27702_12_gram6_rightRows.map Grid.ofRows
private theorem box27702_12_gram6_right_eq : splitChild? row27702Orientation.signs box27702_12_gram5_left 0 0 3 11 (-148585433793866) true = box27702_12_gram6_right := by decide +kernel

private def box27702_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram6_left.bind (run row27702Orientation.signs 23 0xa193ba83a983a083a3b8a1b5a6b3ba83b08380b186b9a3b86183b0839863809163b998b391b361b3ba83ba53b031))).map Grid.toRows)
private def box27702_12_gram7_run0 : Option (Grid 12) := box27702_12_gram7_run0Rows.map Grid.ofRows
private theorem box27702_12_gram7_run0_eq : (box27702_12_gram6_left.bind (run row27702Orientation.signs 23 0xa193ba83a983a083a3b8a1b5a6b3ba83b08380b186b9a3b86183b0839863809163b998b391b361b3ba83ba53b031)) = box27702_12_gram7_run0 := by decide +kernel

private theorem box27702_12_gram7_run : box27702_12_gram6_left.bind (run row27702Orientation.signs 23 0xa193ba83a983a083a3b8a1b5a6b3ba83b08380b186b9a3b86183b0839863809163b998b391b361b3ba83ba53b031) = box27702_12_gram7_run0 :=
  box27702_12_gram7_run0_eq

private def box27702_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram7_run0 0 0 1 11 (36608919652379) false).map Grid.toRows)
private def box27702_12_gram7_left : Option (Grid 12) := box27702_12_gram7_leftRows.map Grid.ofRows
private theorem box27702_12_gram7_left_eq : splitChild? row27702Orientation.signs box27702_12_gram7_run0 0 0 1 11 (36608919652379) false = box27702_12_gram7_left := by decide +kernel

private def box27702_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram7_run0 0 0 1 11 (36608919652379) true).map Grid.toRows)
private def box27702_12_gram7_right : Option (Grid 12) := box27702_12_gram7_rightRows.map Grid.ofRows
private theorem box27702_12_gram7_right_eq : splitChild? row27702Orientation.signs box27702_12_gram7_run0 0 0 1 11 (36608919652379) true = box27702_12_gram7_right := by decide +kernel

private def box27702_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram7_left.bind (run row27702Orientation.signs 7 0xb0622160608360b243b180b1b031))).map Grid.toRows)
private def box27702_12_gram8_run0 : Option (Grid 12) := box27702_12_gram8_run0Rows.map Grid.ofRows
private theorem box27702_12_gram8_run0_eq : (box27702_12_gram7_left.bind (run row27702Orientation.signs 7 0xb0622160608360b243b180b1b031)) = box27702_12_gram8_run0 := by decide +kernel

private theorem box27702_12_gram8_run : box27702_12_gram7_left.bind (run row27702Orientation.signs 7 0xb0622160608360b243b180b1b031) = box27702_12_gram8_run0 :=
  box27702_12_gram8_run0_eq

private def box27702_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram8_run0 0 0 3 11 (-158269958678842) false).map Grid.toRows)
private def box27702_12_gram8_left : Option (Grid 12) := box27702_12_gram8_leftRows.map Grid.ofRows
private theorem box27702_12_gram8_left_eq : splitChild? row27702Orientation.signs box27702_12_gram8_run0 0 0 3 11 (-158269958678842) false = box27702_12_gram8_left := by decide +kernel

private def box27702_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram8_run0 0 0 3 11 (-158269958678842) true).map Grid.toRows)
private def box27702_12_gram8_right : Option (Grid 12) := box27702_12_gram8_rightRows.map Grid.ofRows
private theorem box27702_12_gram8_right_eq : splitChild? row27702Orientation.signs box27702_12_gram8_run0 0 0 3 11 (-158269958678842) true = box27702_12_gram8_right := by decide +kernel

private def box27702_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram8_left.bind (run row27702Orientation.signs 26 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a9b8a3b821b698b3a6b361b3ba839083ba5360b280b140b1b031))).map Grid.toRows)
private def box27702_12_gram9_run0 : Option (Grid 12) := box27702_12_gram9_run0Rows.map Grid.ofRows
private theorem box27702_12_gram9_run0_eq : (box27702_12_gram8_left.bind (run row27702Orientation.signs 26 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a9b8a3b821b698b3a6b361b3ba839083ba5360b280b140b1b031)) = box27702_12_gram9_run0 := by decide +kernel

private theorem box27702_12_gram9_run : box27702_12_gram8_left.bind (run row27702Orientation.signs 26 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a9b8a3b821b698b3a6b361b3ba839083ba5360b280b140b1b031) = box27702_12_gram9_run0 :=
  box27702_12_gram9_run0_eq

def box27702_12_gram9 : Tree 12 := .close 26 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a9b8a3b821b698b3a6b361b3ba839083ba5360b280b140b1b031
private theorem box27702_12_gram9_checked : box27702_12_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram9_run (by decide +kernel)

private def box27702_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram8_right.bind (run row27702Orientation.signs 21 0xb062b24042a76083a26340b1b490321080b3b0622160a6b386b361b3a49361839083608386b963b998b3))).map Grid.toRows)
private def box27702_12_gram10_run0 : Option (Grid 12) := box27702_12_gram10_run0Rows.map Grid.ofRows
private theorem box27702_12_gram10_run0_eq : (box27702_12_gram8_right.bind (run row27702Orientation.signs 21 0xb062b24042a76083a26340b1b490321080b3b0622160a6b386b361b3a49361839083608386b963b998b3)) = box27702_12_gram10_run0 := by decide +kernel

private theorem box27702_12_gram10_run : box27702_12_gram8_right.bind (run row27702Orientation.signs 21 0xb062b24042a76083a26340b1b490321080b3b0622160a6b386b361b3a49361839083608386b963b998b3) = box27702_12_gram10_run0 :=
  box27702_12_gram10_run0_eq

def box27702_12_gram10 : Tree 12 := .close 21 0xb062b24042a76083a26340b1b490321080b3b0622160a6b386b361b3a49361839083608386b963b998b3
private theorem box27702_12_gram10_checked : box27702_12_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram10_run (by decide +kernel)

def box27702_12_gram8 : Tree 12 := .split 7 0xb0622160608360b243b180b1b031 3 11 (-158269958678842) box27702_12_gram9 box27702_12_gram10
private theorem box27702_12_gram8_checked : box27702_12_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram8_run box27702_12_gram8_left_eq box27702_12_gram8_right_eq box27702_12_gram9_checked box27702_12_gram10_checked

private def box27702_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram7_right.bind (run row27702Orientation.signs 32 0xb074b7627062b7a176207194709476a397a073a0706291b0b49076a39083739480a3a05350b197a1b74191b071a4b062a6b5a1b565b391b3a49390836083a95353b143b1a0b180b1b031))).map Grid.toRows)
private def box27702_12_gram11_run0 : Option (Grid 12) := box27702_12_gram11_run0Rows.map Grid.ofRows
private theorem box27702_12_gram11_run0_eq : (box27702_12_gram7_right.bind (run row27702Orientation.signs 32 0xb074b7627062b7a176207194709476a397a073a0706291b0b49076a39083739480a3a05350b197a1b74191b071a4b062a6b5a1b565b391b3a49390836083a95353b143b1a0b180b1b031)) = box27702_12_gram11_run0 := by decide +kernel

private def box27702_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram11_run0.bind (run row27702Orientation.signs 5 0xb074b7627062b7a17620))).map Grid.toRows)
private def box27702_12_gram11_run32 : Option (Grid 12) := box27702_12_gram11_run32Rows.map Grid.ofRows
private theorem box27702_12_gram11_run32_eq : (box27702_12_gram11_run0.bind (run row27702Orientation.signs 5 0xb074b7627062b7a17620)) = box27702_12_gram11_run32 := by decide +kernel

private theorem box27702_12_gram11_run : box27702_12_gram7_right.bind (run row27702Orientation.signs 37 0xb074b7627062b7a176207194709476a397a073a0706291b0b49076a39083739480a3a05350b197a1b74191b071a4b062a6b5a1b565b391b3a49390836083a95353b143b1a0b180b1b031) = box27702_12_gram11_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb074b7627062b7a176207194709476a397a073a0706291b0b49076a39083739480a3a05350b197a1b74191b071a4b062a6b5a1b565b391b3a49390836083a95353b143b1a0b180b1b031 box27702_12_gram11_run0_eq (box27702_12_gram11_run32_eq)

def box27702_12_gram11 : Tree 12 := .close 37 0xb074b7627062b7a176207194709476a397a073a0706291b0b49076a39083739480a3a05350b197a1b74191b071a4b062a6b5a1b565b391b3a49390836083a95353b143b1a0b180b1b031
private theorem box27702_12_gram11_checked : box27702_12_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram11_run (by decide +kernel)

def box27702_12_gram7 : Tree 12 := .split 23 0xa193ba83a983a083a3b8a1b5a6b3ba83b08380b186b9a3b86183b0839863809163b998b391b361b3ba83ba53b031 1 11 (36608919652379) box27702_12_gram8 box27702_12_gram11
private theorem box27702_12_gram7_checked : box27702_12_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram7_run box27702_12_gram7_left_eq box27702_12_gram7_right_eq box27702_12_gram8_checked box27702_12_gram11_checked

private def box27702_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram6_right.bind (run row27702Orientation.signs 4 0x61b3a98363b998b3))).map Grid.toRows)
private def box27702_12_gram12_run0 : Option (Grid 12) := box27702_12_gram12_run0Rows.map Grid.ofRows
private theorem box27702_12_gram12_run0_eq : (box27702_12_gram6_right.bind (run row27702Orientation.signs 4 0x61b3a98363b998b3)) = box27702_12_gram12_run0 := by decide +kernel

private theorem box27702_12_gram12_run : box27702_12_gram6_right.bind (run row27702Orientation.signs 4 0x61b3a98363b998b3) = box27702_12_gram12_run0 :=
  box27702_12_gram12_run0_eq

private def box27702_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram12_run0 0 0 1 11 (36608919652379) false).map Grid.toRows)
private def box27702_12_gram12_left : Option (Grid 12) := box27702_12_gram12_leftRows.map Grid.ofRows
private theorem box27702_12_gram12_left_eq : splitChild? row27702Orientation.signs box27702_12_gram12_run0 0 0 1 11 (36608919652379) false = box27702_12_gram12_left := by decide +kernel

private def box27702_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram12_run0 0 0 1 11 (36608919652379) true).map Grid.toRows)
private def box27702_12_gram12_right : Option (Grid 12) := box27702_12_gram12_rightRows.map Grid.ofRows
private theorem box27702_12_gram12_right_eq : splitChild? row27702Orientation.signs box27702_12_gram12_run0 0 0 1 11 (36608919652379) true = box27702_12_gram12_right := by decide +kernel

private def box27702_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram12_left.bind (run row27702Orientation.signs 32 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a283974282b142b1b26121b0321042a7a28392838163613286b182b1b26121b0321032b992b6b26121b0b26121b061b381936193b26161b991b391b021b0a49343b1b031))).map Grid.toRows)
private def box27702_12_gram13_run0 : Option (Grid 12) := box27702_12_gram13_run0Rows.map Grid.ofRows
private theorem box27702_12_gram13_run0_eq : (box27702_12_gram12_left.bind (run row27702Orientation.signs 32 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a283974282b142b1b26121b0321042a7a28392838163613286b182b1b26121b0321032b992b6b26121b0b26121b061b381936193b26161b991b391b021b0a49343b1b031)) = box27702_12_gram13_run0 := by decide +kernel

private def box27702_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram13_run0.bind (run row27702Orientation.signs 21 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a2839742))).map Grid.toRows)
private def box27702_12_gram13_run32 : Option (Grid 12) := box27702_12_gram13_run32Rows.map Grid.ofRows
private theorem box27702_12_gram13_run32_eq : (box27702_12_gram13_run0.bind (run row27702Orientation.signs 21 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a2839742)) = box27702_12_gram13_run32 := by decide +kernel

private theorem box27702_12_gram13_run : box27702_12_gram12_left.bind (run row27702Orientation.signs 53 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a283974282b142b1b26121b0321042a7a28392838163613286b182b1b26121b0321032b992b6b26121b0b26121b061b381936193b26161b991b391b021b0a49343b1b031) = box27702_12_gram13_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a283974282b142b1b26121b0321042a7a28392838163613286b182b1b26121b0321032b992b6b26121b0b26121b061b381936193b26161b991b391b021b0a49343b1b031 box27702_12_gram13_run0_eq (box27702_12_gram13_run32_eq)

def box27702_12_gram13 : Tree 12 := .close 53 0xa274a493a283a943a972a472974282b142b1b2619241b421432121b032b942a7a29792b6a274a283974282b142b1b26121b0321042a7a28392838163613286b182b1b26121b0321032b992b6b26121b0b26121b061b381936193b26161b991b391b021b0a49343b1b031
private theorem box27702_12_gram13_checked : box27702_12_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram13_run (by decide +kernel)

private def box27702_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram12_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_12_gram14_run0 : Option (Grid 12) := box27702_12_gram14_run0Rows.map Grid.ofRows
private theorem box27702_12_gram14_run0_eq : (box27702_12_gram12_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_12_gram14_run0 := by decide +kernel

private theorem box27702_12_gram14_run : box27702_12_gram12_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_12_gram14_run0 :=
  box27702_12_gram14_run0_eq

private def box27702_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram14_run0 0 0 3 11 (-138900908908890) false).map Grid.toRows)
private def box27702_12_gram14_left : Option (Grid 12) := box27702_12_gram14_leftRows.map Grid.ofRows
private theorem box27702_12_gram14_left_eq : splitChild? row27702Orientation.signs box27702_12_gram14_run0 0 0 3 11 (-138900908908890) false = box27702_12_gram14_left := by decide +kernel

private def box27702_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram14_run0 0 0 3 11 (-138900908908890) true).map Grid.toRows)
private def box27702_12_gram14_right : Option (Grid 12) := box27702_12_gram14_rightRows.map Grid.ofRows
private theorem box27702_12_gram14_right_eq : splitChild? row27702Orientation.signs box27702_12_gram14_run0 0 0 3 11 (-138900908908890) true = box27702_12_gram14_right := by decide +kernel

private def box27702_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7a26340b1b26121b03210b26121b06193b062b26121b0b49061b991b36083b062b26191b0216080b361839083608380b1b031a6b386b361b3a493ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1))).map Grid.toRows)
private def box27702_12_gram15_run0 : Option (Grid 12) := box27702_12_gram15_run0Rows.map Grid.ofRows
private theorem box27702_12_gram15_run0_eq : (box27702_12_gram14_left.bind (run row27702Orientation.signs 32 0xb42042a7a26340b1b26121b03210b26121b06193b062b26121b0b49061b991b36083b062b26191b0216080b361839083608380b1b031a6b386b361b3a493ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1)) = box27702_12_gram15_run0 := by decide +kernel

private def box27702_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram15_run0.bind (run row27702Orientation.signs 11 0xb42042a7a26340b1b26121b03210b26121b06193b062))).map Grid.toRows)
private def box27702_12_gram15_run32 : Option (Grid 12) := box27702_12_gram15_run32Rows.map Grid.ofRows
private theorem box27702_12_gram15_run32_eq : (box27702_12_gram15_run0.bind (run row27702Orientation.signs 11 0xb42042a7a26340b1b26121b03210b26121b06193b062)) = box27702_12_gram15_run32 := by decide +kernel

private theorem box27702_12_gram15_run : box27702_12_gram14_left.bind (run row27702Orientation.signs 43 0xb42042a7a26340b1b26121b03210b26121b06193b062b26121b0b49061b991b36083b062b26191b0216080b361839083608380b1b031a6b386b361b3a493ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1) = box27702_12_gram15_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xb42042a7a26340b1b26121b03210b26121b06193b062b26121b0b49061b991b36083b062b26191b0216080b361839083608380b1b031a6b386b361b3a493ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1 box27702_12_gram15_run0_eq (box27702_12_gram15_run32_eq)

def box27702_12_gram15 : Tree 12 := .close 43 0xb42042a7a26340b1b26121b03210b26121b06193b062b26121b0b49061b991b36083b062b26191b0216080b361839083608380b1b031a6b386b361b3a493ba83a983b083809163b9a3b898b391b381b3ba83ba5343b1
private theorem box27702_12_gram15_checked : box27702_12_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram15_run (by decide +kernel)

private def box27702_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram14_right.bind (run row27702Orientation.signs 19 0xb42042a7a493a263a65365b143b140b1b2613210a6b361b3618321b086b963b998b381b3b031))).map Grid.toRows)
private def box27702_12_gram16_run0 : Option (Grid 12) := box27702_12_gram16_run0Rows.map Grid.ofRows
private theorem box27702_12_gram16_run0_eq : (box27702_12_gram14_right.bind (run row27702Orientation.signs 19 0xb42042a7a493a263a65365b143b140b1b2613210a6b361b3618321b086b963b998b381b3b031)) = box27702_12_gram16_run0 := by decide +kernel

private theorem box27702_12_gram16_run : box27702_12_gram14_right.bind (run row27702Orientation.signs 19 0xb42042a7a493a263a65365b143b140b1b2613210a6b361b3618321b086b963b998b381b3b031) = box27702_12_gram16_run0 :=
  box27702_12_gram16_run0_eq

def box27702_12_gram16 : Tree 12 := .close 19 0xb42042a7a493a263a65365b143b140b1b2613210a6b361b3618321b086b963b998b381b3b031
private theorem box27702_12_gram16_checked : box27702_12_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram16_run (by decide +kernel)

def box27702_12_gram14 : Tree 12 := .split 1 0xb041 3 11 (-138900908908890) box27702_12_gram15 box27702_12_gram16
private theorem box27702_12_gram14_checked : box27702_12_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram14_run box27702_12_gram14_left_eq box27702_12_gram14_right_eq box27702_12_gram15_checked box27702_12_gram16_checked

def box27702_12_gram12 : Tree 12 := .split 4 0x61b3a98363b998b3 1 11 (36608919652379) box27702_12_gram13 box27702_12_gram14
private theorem box27702_12_gram12_checked : box27702_12_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram12_run box27702_12_gram12_left_eq box27702_12_gram12_right_eq box27702_12_gram13_checked box27702_12_gram14_checked

def box27702_12_gram6 : Tree 12 := .split 0 0x0 3 11 (-148585433793866) box27702_12_gram7 box27702_12_gram12
private theorem box27702_12_gram6_checked : box27702_12_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram6_run box27702_12_gram6_left_eq box27702_12_gram6_right_eq box27702_12_gram7_checked box27702_12_gram12_checked

private theorem box27702_12_gram17_run : box27702_12_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram5_right

private def box27702_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_right 0 0 3 11 (-148585433793866) false).map Grid.toRows)
private def box27702_12_gram17_left : Option (Grid 12) := box27702_12_gram17_leftRows.map Grid.ofRows
private theorem box27702_12_gram17_left_eq : splitChild? row27702Orientation.signs box27702_12_gram5_right 0 0 3 11 (-148585433793866) false = box27702_12_gram17_left := by decide +kernel

private def box27702_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram5_right 0 0 3 11 (-148585433793866) true).map Grid.toRows)
private def box27702_12_gram17_right : Option (Grid 12) := box27702_12_gram17_rightRows.map Grid.ofRows
private theorem box27702_12_gram17_right_eq : splitChild? row27702Orientation.signs box27702_12_gram5_right 0 0 3 11 (-148585433793866) true = box27702_12_gram17_right := by decide +kernel

private def box27702_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram17_left.bind (run row27702Orientation.signs 31 0x6042648142606420649842a7a4938493a983608398638463a2638091321086b963b9a3b821b6a6b598b365b364b391b361b3ba83ba5360b243b140b1b031))).map Grid.toRows)
private def box27702_12_gram18_run0 : Option (Grid 12) := box27702_12_gram18_run0Rows.map Grid.ofRows
private theorem box27702_12_gram18_run0_eq : (box27702_12_gram17_left.bind (run row27702Orientation.signs 31 0x6042648142606420649842a7a4938493a983608398638463a2638091321086b963b9a3b821b6a6b598b365b364b391b361b3ba83ba5360b243b140b1b031)) = box27702_12_gram18_run0 := by decide +kernel

private theorem box27702_12_gram18_run : box27702_12_gram17_left.bind (run row27702Orientation.signs 31 0x6042648142606420649842a7a4938493a983608398638463a2638091321086b963b9a3b821b6a6b598b365b364b391b361b3ba83ba5360b243b140b1b031) = box27702_12_gram18_run0 :=
  box27702_12_gram18_run0_eq

def box27702_12_gram18 : Tree 12 := .close 31 0x6042648142606420649842a7a4938493a983608398638463a2638091321086b963b9a3b821b6a6b598b365b364b391b361b3ba83ba5360b243b140b1b031
private theorem box27702_12_gram18_checked : box27702_12_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram18_run (by decide +kernel)

private def box27702_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3))).map Grid.toRows)
private def box27702_12_gram19_run0 : Option (Grid 12) := box27702_12_gram19_run0Rows.map Grid.ofRows
private theorem box27702_12_gram19_run0_eq : (box27702_12_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3)) = box27702_12_gram19_run0 := by decide +kernel

private theorem box27702_12_gram19_run : box27702_12_gram17_right.bind (run row27702Orientation.signs 5 0x809186b963b998b391b3) = box27702_12_gram19_run0 :=
  box27702_12_gram19_run0_eq

private def box27702_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram19_run0 0 0 1 11 (56650435988222) false).map Grid.toRows)
private def box27702_12_gram19_left : Option (Grid 12) := box27702_12_gram19_leftRows.map Grid.ofRows
private theorem box27702_12_gram19_left_eq : splitChild? row27702Orientation.signs box27702_12_gram19_run0 0 0 1 11 (56650435988222) false = box27702_12_gram19_left := by decide +kernel

private def box27702_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram19_run0 0 0 1 11 (56650435988222) true).map Grid.toRows)
private def box27702_12_gram19_right : Option (Grid 12) := box27702_12_gram19_rightRows.map Grid.ofRows
private theorem box27702_12_gram19_right_eq : splitChild? row27702Orientation.signs box27702_12_gram19_run0 0 0 1 11 (56650435988222) true = box27702_12_gram19_right := by decide +kernel

private def box27702_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031))).map Grid.toRows)
private def box27702_12_gram20_run0 : Option (Grid 12) := box27702_12_gram20_run0Rows.map Grid.ofRows
private theorem box27702_12_gram20_run0_eq : (box27702_12_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031)) = box27702_12_gram20_run0 := by decide +kernel

private theorem box27702_12_gram20_run : box27702_12_gram19_left.bind (run row27702Orientation.signs 5 0xb062608380b1b083b031) = box27702_12_gram20_run0 :=
  box27702_12_gram20_run0_eq

private def box27702_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram20_run0 0 0 3 11 (-138900908908890) false).map Grid.toRows)
private def box27702_12_gram20_left : Option (Grid 12) := box27702_12_gram20_leftRows.map Grid.ofRows
private theorem box27702_12_gram20_left_eq : splitChild? row27702Orientation.signs box27702_12_gram20_run0 0 0 3 11 (-138900908908890) false = box27702_12_gram20_left := by decide +kernel

private def box27702_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram20_run0 0 0 3 11 (-138900908908890) true).map Grid.toRows)
private def box27702_12_gram20_right : Option (Grid 12) := box27702_12_gram20_rightRows.map Grid.ofRows
private theorem box27702_12_gram20_right_eq : splitChild? row27702Orientation.signs box27702_12_gram20_run0 0 0 3 11 (-138900908908890) true = box27702_12_gram20_right := by decide +kernel

private def box27702_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b261216052b6a6b361b3ba83a9836183608386b963b9a3b898b365b3b083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_12_gram21_run0 : Option (Grid 12) := box27702_12_gram21_run0Rows.map Grid.ofRows
private theorem box27702_12_gram21_run0_eq : (box27702_12_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b261216052b6a6b361b3ba83a9836183608386b963b9a3b898b365b3b083ba5360b243b180b1b031)) = box27702_12_gram21_run0 := by decide +kernel

private theorem box27702_12_gram21_run : box27702_12_gram20_left.bind (run row27702Orientation.signs 29 0xb42042a7a493b263a263b0623250521050b1b261216052b6a6b361b3ba83a9836183608386b963b9a3b898b365b3b083ba5360b243b180b1b031) = box27702_12_gram21_run0 :=
  box27702_12_gram21_run0_eq

def box27702_12_gram21 : Tree 12 := .close 29 0xb42042a7a493b263a263b0623250521050b1b261216052b6a6b361b3ba83a9836183608386b963b9a3b898b365b3b083ba5360b243b180b1b031
private theorem box27702_12_gram21_checked : box27702_12_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram21_run (by decide +kernel)

private def box27702_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram20_right.bind (run row27702Orientation.signs 32 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6908343b180b1b26192b052b021b0b49081936193b261403121b061b991b343b1b26191b0b49061b3a9836183908380b121b086b963b998b381b380b350b1b031))).map Grid.toRows)
private def box27702_12_gram22_run0 : Option (Grid 12) := box27702_12_gram22_run0Rows.map Grid.ofRows
private theorem box27702_12_gram22_run0_eq : (box27702_12_gram20_right.bind (run row27702Orientation.signs 32 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6908343b180b1b26192b052b021b0b49081936193b261403121b061b991b343b1b26191b0b49061b3a9836183908380b121b086b963b998b381b380b350b1b031)) = box27702_12_gram22_run0 := by decide +kernel

private def box27702_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram22_run0.bind (run row27702Orientation.signs 19 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6))).map Grid.toRows)
private def box27702_12_gram22_run32 : Option (Grid 12) := box27702_12_gram22_run32Rows.map Grid.ofRows
private theorem box27702_12_gram22_run32_eq : (box27702_12_gram22_run0.bind (run row27702Orientation.signs 19 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6)) = box27702_12_gram22_run32 := by decide +kernel

private theorem box27702_12_gram22_run : box27702_12_gram20_right.bind (run row27702Orientation.signs 51 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6908343b180b1b26192b052b021b0b49081936193b261403121b061b991b343b1b26191b0b49061b3a9836183908380b121b086b963b998b381b380b350b1b031) = box27702_12_gram22_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6908343b180b1b26192b052b021b0b49081936193b261403121b061b991b343b1b26191b0b49061b3a9836183908380b121b086b963b998b381b380b350b1b031 box27702_12_gram22_run0_eq (box27702_12_gram22_run32_eq)

def box27702_12_gram22 : Tree 12 := .close 51 0x42a7a493a25343b152b142b021b0b4905230321032b992b6b263403121b05290321032b992b6908343b180b1b26192b052b021b0b49081936193b261403121b061b991b343b1b26191b0b49061b3a9836183908380b121b086b963b998b381b380b350b1b031
private theorem box27702_12_gram22_checked : box27702_12_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram22_run (by decide +kernel)

def box27702_12_gram20 : Tree 12 := .split 5 0xb062608380b1b083b031 3 11 (-138900908908890) box27702_12_gram21 box27702_12_gram22
private theorem box27702_12_gram20_checked : box27702_12_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram20_run box27702_12_gram20_left_eq box27702_12_gram20_right_eq box27702_12_gram21_checked box27702_12_gram22_checked

private def box27702_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram19_right.bind (run row27702Orientation.signs 18 0x50b15341b06254b154909083608380b150b1b0625041608354b143b180b140b1b041b031))).map Grid.toRows)
private def box27702_12_gram23_run0 : Option (Grid 12) := box27702_12_gram23_run0Rows.map Grid.ofRows
private theorem box27702_12_gram23_run0_eq : (box27702_12_gram19_right.bind (run row27702Orientation.signs 18 0x50b15341b06254b154909083608380b150b1b0625041608354b143b180b140b1b041b031)) = box27702_12_gram23_run0 := by decide +kernel

private theorem box27702_12_gram23_run : box27702_12_gram19_right.bind (run row27702Orientation.signs 18 0x50b15341b06254b154909083608380b150b1b0625041608354b143b180b140b1b041b031) = box27702_12_gram23_run0 :=
  box27702_12_gram23_run0_eq

private def box27702_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram23_run0 0 0 3 11 (-138900908908890) false).map Grid.toRows)
private def box27702_12_gram23_left : Option (Grid 12) := box27702_12_gram23_leftRows.map Grid.ofRows
private theorem box27702_12_gram23_left_eq : splitChild? row27702Orientation.signs box27702_12_gram23_run0 0 0 3 11 (-138900908908890) false = box27702_12_gram23_left := by decide +kernel

private def box27702_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram23_run0 0 0 3 11 (-138900908908890) true).map Grid.toRows)
private def box27702_12_gram23_right : Option (Grid 12) := box27702_12_gram23_rightRows.map Grid.ofRows
private theorem box27702_12_gram23_right_eq : splitChild? row27702Orientation.signs box27702_12_gram23_run0 0 0 3 11 (-138900908908890) true = box27702_12_gram23_right := by decide +kernel

private def box27702_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3))).map Grid.toRows)
private def box27702_12_gram24_run0 : Option (Grid 12) := box27702_12_gram24_run0Rows.map Grid.ofRows
private theorem box27702_12_gram24_run0_eq : (box27702_12_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3)) = box27702_12_gram24_run0 := by decide +kernel

private theorem box27702_12_gram24_run : box27702_12_gram23_left.bind (run row27702Orientation.signs 7 0x312032b992b6b263321021b661b3) = box27702_12_gram24_run0 :=
  box27702_12_gram24_run0_eq

def box27702_12_gram24 : Tree 12 := .close 7 0x312032b992b6b263321021b661b3
private theorem box27702_12_gram24_checked : box27702_12_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram24_run (by decide +kernel)

private def box27702_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram23_right.bind (run row27702Orientation.signs 30 0xb062b24042a7a263a6535341b490325052103210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53))).map Grid.toRows)
private def box27702_12_gram25_run0 : Option (Grid 12) := box27702_12_gram25_run0Rows.map Grid.ofRows
private theorem box27702_12_gram25_run0_eq : (box27702_12_gram23_right.bind (run row27702Orientation.signs 30 0xb062b24042a7a263a6535341b490325052103210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53)) = box27702_12_gram25_run0 := by decide +kernel

private theorem box27702_12_gram25_run : box27702_12_gram23_right.bind (run row27702Orientation.signs 30 0xb062b24042a7a263a6535341b490325052103210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53) = box27702_12_gram25_run0 :=
  box27702_12_gram25_run0_eq

def box27702_12_gram25 : Tree 12 := .close 30 0xb062b24042a7a263a6535341b490325052103210a4b8b06284b154b1b490216052b665b361b38493819361839083608386b963b998b391b380b3ba53
private theorem box27702_12_gram25_checked : box27702_12_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram25_run (by decide +kernel)

def box27702_12_gram23 : Tree 12 := .split 18 0x50b15341b06254b154909083608380b150b1b0625041608354b143b180b140b1b041b031 3 11 (-138900908908890) box27702_12_gram24 box27702_12_gram25
private theorem box27702_12_gram23_checked : box27702_12_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram23_run box27702_12_gram23_left_eq box27702_12_gram23_right_eq box27702_12_gram24_checked box27702_12_gram25_checked

def box27702_12_gram19 : Tree 12 := .split 5 0x809186b963b998b391b3 1 11 (56650435988222) box27702_12_gram20 box27702_12_gram23
private theorem box27702_12_gram19_checked : box27702_12_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram19_run box27702_12_gram19_left_eq box27702_12_gram19_right_eq box27702_12_gram20_checked box27702_12_gram23_checked

def box27702_12_gram17 : Tree 12 := .split 0 0x0 3 11 (-148585433793866) box27702_12_gram18 box27702_12_gram19
private theorem box27702_12_gram17_checked : box27702_12_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram17_run box27702_12_gram17_left_eq box27702_12_gram17_right_eq box27702_12_gram18_checked box27702_12_gram19_checked

def box27702_12_gram5 : Tree 12 := .split 8 0x82a3a3b8ba83a95363b9a3b8a6b565b3 1 11 (46629677820301) box27702_12_gram6 box27702_12_gram17
private theorem box27702_12_gram5_checked : box27702_12_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram5_run box27702_12_gram5_left_eq box27702_12_gram5_right_eq box27702_12_gram6_checked box27702_12_gram17_checked

def box27702_12_gram3 : Tree 12 := .split 0 0x0 3 11 (-167954483563818) box27702_12_gram4 box27702_12_gram5
private theorem box27702_12_gram3_checked : box27702_12_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram3_run box27702_12_gram3_left_eq box27702_12_gram3_right_eq box27702_12_gram4_checked box27702_12_gram5_checked

private def box27702_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram2_right.bind (run row27702Orientation.signs 9 0xa3b8a6b565b34031b31043b150b1b041b031))).map Grid.toRows)
private def box27702_12_gram26_run0 : Option (Grid 12) := box27702_12_gram26_run0Rows.map Grid.ofRows
private theorem box27702_12_gram26_run0_eq : (box27702_12_gram2_right.bind (run row27702Orientation.signs 9 0xa3b8a6b565b34031b31043b150b1b041b031)) = box27702_12_gram26_run0 := by decide +kernel

private theorem box27702_12_gram26_run : box27702_12_gram2_right.bind (run row27702Orientation.signs 9 0xa3b8a6b565b34031b31043b150b1b041b031) = box27702_12_gram26_run0 :=
  box27702_12_gram26_run0_eq

private def box27702_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram26_run0 0 0 3 11 (-153574728986849) false).map Grid.toRows)
private def box27702_12_gram26_left : Option (Grid 12) := box27702_12_gram26_leftRows.map Grid.ofRows
private theorem box27702_12_gram26_left_eq : splitChild? row27702Orientation.signs box27702_12_gram26_run0 0 0 3 11 (-153574728986849) false = box27702_12_gram26_left := by decide +kernel

private def box27702_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram26_run0 0 0 3 11 (-153574728986849) true).map Grid.toRows)
private def box27702_12_gram26_right : Option (Grid 12) := box27702_12_gram26_rightRows.map Grid.ofRows
private theorem box27702_12_gram26_right_eq : splitChild? row27702Orientation.signs box27702_12_gram26_run0 0 0 3 11 (-153574728986849) true = box27702_12_gram26_right := by decide +kernel

private def box27702_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram26_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_12_gram27_run0 : Option (Grid 12) := box27702_12_gram27_run0Rows.map Grid.ofRows
private theorem box27702_12_gram27_run0_eq : (box27702_12_gram26_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_12_gram27_run0 := by decide +kernel

private theorem box27702_12_gram27_run : box27702_12_gram26_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_12_gram27_run0 :=
  box27702_12_gram27_run0_eq

def box27702_12_gram27 : Tree 12 := .close 1 0xb031
private theorem box27702_12_gram27_checked : box27702_12_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram27_run (by decide +kernel)

private def box27702_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram26_right.bind (run row27702Orientation.signs 9 0x80915490914090839863809163b998b391b3))).map Grid.toRows)
private def box27702_12_gram28_run0 : Option (Grid 12) := box27702_12_gram28_run0Rows.map Grid.ofRows
private theorem box27702_12_gram28_run0_eq : (box27702_12_gram26_right.bind (run row27702Orientation.signs 9 0x80915490914090839863809163b998b391b3)) = box27702_12_gram28_run0 := by decide +kernel

private theorem box27702_12_gram28_run : box27702_12_gram26_right.bind (run row27702Orientation.signs 9 0x80915490914090839863809163b998b391b3) = box27702_12_gram28_run0 :=
  box27702_12_gram28_run0_eq

private def box27702_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram28_run0 0 0 1 11 (86712710491987) false).map Grid.toRows)
private def box27702_12_gram28_left : Option (Grid 12) := box27702_12_gram28_leftRows.map Grid.ofRows
private theorem box27702_12_gram28_left_eq : splitChild? row27702Orientation.signs box27702_12_gram28_run0 0 0 1 11 (86712710491987) false = box27702_12_gram28_left := by decide +kernel

private def box27702_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram28_run0 0 0 1 11 (86712710491987) true).map Grid.toRows)
private def box27702_12_gram28_right : Option (Grid 12) := box27702_12_gram28_rightRows.map Grid.ofRows
private theorem box27702_12_gram28_right_eq : splitChild? row27702Orientation.signs box27702_12_gram28_run0 0 0 1 11 (86712710491987) true = box27702_12_gram28_right := by decide +kernel

private def box27702_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram28_left.bind (run row27702Orientation.signs 19 0x81933250521052b665b32130325052105341213054b1b490321052b665b3908321b050b1b031))).map Grid.toRows)
private def box27702_12_gram29_run0 : Option (Grid 12) := box27702_12_gram29_run0Rows.map Grid.ofRows
private theorem box27702_12_gram29_run0_eq : (box27702_12_gram28_left.bind (run row27702Orientation.signs 19 0x81933250521052b665b32130325052105341213054b1b490321052b665b3908321b050b1b031)) = box27702_12_gram29_run0 := by decide +kernel

private theorem box27702_12_gram29_run : box27702_12_gram28_left.bind (run row27702Orientation.signs 19 0x81933250521052b665b32130325052105341213054b1b490321052b665b3908321b050b1b031) = box27702_12_gram29_run0 :=
  box27702_12_gram29_run0_eq

private def box27702_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram29_run0 0 0 3 11 (-141395556505382) false).map Grid.toRows)
private def box27702_12_gram29_left : Option (Grid 12) := box27702_12_gram29_leftRows.map Grid.ofRows
private theorem box27702_12_gram29_left_eq : splitChild? row27702Orientation.signs box27702_12_gram29_run0 0 0 3 11 (-141395556505382) false = box27702_12_gram29_left := by decide +kernel

private def box27702_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram29_run0 0 0 3 11 (-141395556505382) true).map Grid.toRows)
private def box27702_12_gram29_right : Option (Grid 12) := box27702_12_gram29_rightRows.map Grid.ofRows
private theorem box27702_12_gram29_right_eq : splitChild? row27702Orientation.signs box27702_12_gram29_run0 0 0 3 11 (-141395556505382) true = box27702_12_gram29_right := by decide +kernel

private def box27702_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram29_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_12_gram30_run0 : Option (Grid 12) := box27702_12_gram30_run0Rows.map Grid.ofRows
private theorem box27702_12_gram30_run0_eq : (box27702_12_gram29_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_12_gram30_run0 := by decide +kernel

private theorem box27702_12_gram30_run : box27702_12_gram29_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_12_gram30_run0 :=
  box27702_12_gram30_run0_eq

def box27702_12_gram30 : Tree 12 := .close 1 0xb031
private theorem box27702_12_gram30_checked : box27702_12_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram30_run (by decide +kernel)

private def box27702_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram29_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653b06265b1b26153413250a4b852b665b361b384936183608354b1521086b963b998b3b493ba832130))).map Grid.toRows)
private def box27702_12_gram31_run0 : Option (Grid 12) := box27702_12_gram31_run0Rows.map Grid.ofRows
private theorem box27702_12_gram31_run0_eq : (box27702_12_gram29_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653b06265b1b26153413250a4b852b665b361b384936183608354b1521086b963b998b3b493ba832130)) = box27702_12_gram31_run0 := by decide +kernel

private theorem box27702_12_gram31_run : box27702_12_gram29_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653b06265b1b26153413250a4b852b665b361b384936183608354b1521086b963b998b3b493ba832130) = box27702_12_gram31_run0 :=
  box27702_12_gram31_run0_eq

def box27702_12_gram31 : Tree 12 := .close 25 0xb42042a7b263a263a653b06265b1b26153413250a4b852b665b361b384936183608354b1521086b963b998b3b493ba832130
private theorem box27702_12_gram31_checked : box27702_12_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram31_run (by decide +kernel)

def box27702_12_gram29 : Tree 12 := .split 19 0x81933250521052b665b32130325052105341213054b1b490321052b665b3908321b050b1b031 3 11 (-141395556505382) box27702_12_gram30 box27702_12_gram31
private theorem box27702_12_gram29_checked : box27702_12_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram29_run box27702_12_gram29_left_eq box27702_12_gram29_right_eq box27702_12_gram30_checked box27702_12_gram31_checked

private def box27702_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram28_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_12_gram32_run0 : Option (Grid 12) := box27702_12_gram32_run0Rows.map Grid.ofRows
private theorem box27702_12_gram32_run0_eq : (box27702_12_gram28_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_12_gram32_run0 := by decide +kernel

private theorem box27702_12_gram32_run : box27702_12_gram28_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_12_gram32_run0 :=
  box27702_12_gram32_run0_eq

def box27702_12_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_12_gram32_checked : box27702_12_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram32_run (by decide +kernel)

def box27702_12_gram28 : Tree 12 := .split 9 0x80915490914090839863809163b998b391b3 1 11 (86712710491987) box27702_12_gram29 box27702_12_gram32
private theorem box27702_12_gram28_checked : box27702_12_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram28_run box27702_12_gram28_left_eq box27702_12_gram28_right_eq box27702_12_gram29_checked box27702_12_gram32_checked

def box27702_12_gram26 : Tree 12 := .split 9 0xa3b8a6b565b34031b31043b150b1b041b031 3 11 (-153574728986849) box27702_12_gram27 box27702_12_gram28
private theorem box27702_12_gram26_checked : box27702_12_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram26_run box27702_12_gram26_left_eq box27702_12_gram26_right_eq box27702_12_gram27_checked box27702_12_gram28_checked

def box27702_12_gram2 : Tree 12 := .split 1 0xba53 1 11 (66671194156144) box27702_12_gram3 box27702_12_gram26
theorem box27702_12_gram2_checked : box27702_12_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram2_run box27702_12_gram2_left_eq box27702_12_gram2_right_eq box27702_12_gram3_checked box27702_12_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
