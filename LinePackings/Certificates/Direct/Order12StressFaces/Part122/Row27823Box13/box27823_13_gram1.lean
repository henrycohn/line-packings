module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

/-! # Gram checks for row 27823 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253))).map Grid.toRows)
private def box27823_13_gram1_run0 : Option (Grid 12) := box27823_13_gram1_run0Rows.map Grid.ofRows
private theorem box27823_13_gram1_run0_eq : (box27823_13_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253)) = box27823_13_gram1_run0 := by decide +kernel

private theorem box27823_13_gram1_run : box27823_13_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253) = box27823_13_gram1_run0 :=
  box27823_13_gram1_run0_eq

private def box27823_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram1_run0 0 0 1 11 (105265759585878) false).map Grid.toRows)
private def box27823_13_gram1_left : Option (Grid 12) := box27823_13_gram1_leftRows.map Grid.ofRows
private theorem box27823_13_gram1_left_eq : splitChild? row27823Orientation.signs box27823_13_gram1_run0 0 0 1 11 (105265759585878) false = box27823_13_gram1_left := by decide +kernel

private def box27823_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram1_run0 0 0 1 11 (105265759585878) true).map Grid.toRows)
private def box27823_13_gram1_right : Option (Grid 12) := box27823_13_gram1_rightRows.map Grid.ofRows
private theorem box27823_13_gram1_right_eq : splitChild? row27823Orientation.signs box27823_13_gram1_run0 0 0 1 11 (105265759585878) true = box27823_13_gram1_right := by decide +kernel

private def box27823_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5))).map Grid.toRows)
private def box27823_13_gram2_run0 : Option (Grid 12) := box27823_13_gram2_run0Rows.map Grid.ofRows
private theorem box27823_13_gram2_run0_eq : (box27823_13_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5)) = box27823_13_gram2_run0 := by decide +kernel

private theorem box27823_13_gram2_run : box27823_13_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5) = box27823_13_gram2_run0 :=
  box27823_13_gram2_run0_eq

private def box27823_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram2_run0 0 0 3 11 (-130842094342288) false).map Grid.toRows)
private def box27823_13_gram2_left : Option (Grid 12) := box27823_13_gram2_leftRows.map Grid.ofRows
private theorem box27823_13_gram2_left_eq : splitChild? row27823Orientation.signs box27823_13_gram2_run0 0 0 3 11 (-130842094342288) false = box27823_13_gram2_left := by decide +kernel

private def box27823_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram2_run0 0 0 3 11 (-130842094342288) true).map Grid.toRows)
private def box27823_13_gram2_right : Option (Grid 12) := box27823_13_gram2_rightRows.map Grid.ofRows
private theorem box27823_13_gram2_right_eq : splitChild? row27823Orientation.signs box27823_13_gram2_run0 0 0 3 11 (-130842094342288) true = box27823_13_gram2_right := by decide +kernel

private def box27823_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b073975353b2ba72b0414231403143b997b873b8a2b732b598b3b753b25343b1))).map Grid.toRows)
private def box27823_13_gram3_run0 : Option (Grid 12) := box27823_13_gram3_run0Rows.map Grid.ofRows
private theorem box27823_13_gram3_run0_eq : (box27823_13_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b073975353b2ba72b0414231403143b997b873b8a2b732b598b3b753b25343b1)) = box27823_13_gram3_run0 := by decide +kernel

private theorem box27823_13_gram3_run : box27823_13_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b073975353b2ba72b0414231403143b997b873b8a2b732b598b3b753b25343b1) = box27823_13_gram3_run0 :=
  box27823_13_gram3_run0_eq

def box27823_13_gram3 : Tree 12 := .close 21 0xb42042ba42a7b4937493b073975353b2ba72b0414231403143b997b873b8a2b732b598b3b753b25343b1
private theorem box27823_13_gram3_checked : box27823_13_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram3_run (by decide +kernel)

private theorem box27823_13_gram4_run : box27823_13_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_13_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_13_gram2_right

private def box27823_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram2_right 0 0 1 11 (74807268864808) false).map Grid.toRows)
private def box27823_13_gram4_left : Option (Grid 12) := box27823_13_gram4_leftRows.map Grid.ofRows
private theorem box27823_13_gram4_left_eq : splitChild? row27823Orientation.signs box27823_13_gram2_right 0 0 1 11 (74807268864808) false = box27823_13_gram4_left := by decide +kernel

private def box27823_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram2_right 0 0 1 11 (74807268864808) true).map Grid.toRows)
private def box27823_13_gram4_right : Option (Grid 12) := box27823_13_gram4_rightRows.map Grid.ofRows
private theorem box27823_13_gram4_right_eq : splitChild? row27823Orientation.signs box27823_13_gram2_right 0 0 1 11 (74807268864808) true = box27823_13_gram4_right := by decide +kernel

private def box27823_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5))).map Grid.toRows)
private def box27823_13_gram5_run0 : Option (Grid 12) := box27823_13_gram5_run0Rows.map Grid.ofRows
private theorem box27823_13_gram5_run0_eq : (box27823_13_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5)) = box27823_13_gram5_run0 := by decide +kernel

private theorem box27823_13_gram5_run : box27823_13_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5) = box27823_13_gram5_run0 :=
  box27823_13_gram5_run0_eq

private def box27823_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram5_run0 0 0 3 11 (-113648793968962) false).map Grid.toRows)
private def box27823_13_gram5_left : Option (Grid 12) := box27823_13_gram5_leftRows.map Grid.ofRows
private theorem box27823_13_gram5_left_eq : splitChild? row27823Orientation.signs box27823_13_gram5_run0 0 0 3 11 (-113648793968962) false = box27823_13_gram5_left := by decide +kernel

private def box27823_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram5_run0 0 0 3 11 (-113648793968962) true).map Grid.toRows)
private def box27823_13_gram5_right : Option (Grid 12) := box27823_13_gram5_rightRows.map Grid.ofRows
private theorem box27823_13_gram5_right_eq : splitChild? row27823Orientation.signs box27823_13_gram5_run0 0 0 3 11 (-113648793968962) true = box27823_13_gram5_right := by decide +kernel

private def box27823_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram5_left.bind (run row27823Orientation.signs 7 0x859363b943b973b898b391b3b753))).map Grid.toRows)
private def box27823_13_gram6_run0 : Option (Grid 12) := box27823_13_gram6_run0Rows.map Grid.ofRows
private theorem box27823_13_gram6_run0_eq : (box27823_13_gram5_left.bind (run row27823Orientation.signs 7 0x859363b943b973b898b391b3b753)) = box27823_13_gram6_run0 := by decide +kernel

private theorem box27823_13_gram6_run : box27823_13_gram5_left.bind (run row27823Orientation.signs 7 0x859363b943b973b898b391b3b753) = box27823_13_gram6_run0 :=
  box27823_13_gram6_run0_eq

private def box27823_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram6_run0 0 0 1 11 (59578023504273) false).map Grid.toRows)
private def box27823_13_gram6_left : Option (Grid 12) := box27823_13_gram6_leftRows.map Grid.ofRows
private theorem box27823_13_gram6_left_eq : splitChild? row27823Orientation.signs box27823_13_gram6_run0 0 0 1 11 (59578023504273) false = box27823_13_gram6_left := by decide +kernel

private def box27823_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram6_run0 0 0 1 11 (59578023504273) true).map Grid.toRows)
private def box27823_13_gram6_right : Option (Grid 12) := box27823_13_gram6_rightRows.map Grid.ofRows
private theorem box27823_13_gram6_right_eq : splitChild? row27823Orientation.signs box27823_13_gram6_run0 0 0 1 11 (59578023504273) true = box27823_13_gram6_right := by decide +kernel

private def box27823_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram6_left.bind (run row27823Orientation.signs 32 0xb2a1ba51a184a573a1b2a372a186a27661b37632ba8163b98193968132b992b661b592b391b361b3925365b291b29281b251321063b992b621b5968581b3849376b265b284b143b182b152b1b251))).map Grid.toRows)
private def box27823_13_gram7_run0 : Option (Grid 12) := box27823_13_gram7_run0Rows.map Grid.ofRows
private theorem box27823_13_gram7_run0_eq : (box27823_13_gram6_left.bind (run row27823Orientation.signs 32 0xb2a1ba51a184a573a1b2a372a186a27661b37632ba8163b98193968132b992b661b592b391b361b3925365b291b29281b251321063b992b621b5968581b3849376b265b284b143b182b152b1b251)) = box27823_13_gram7_run0 := by decide +kernel

private def box27823_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram7_run0.bind (run row27823Orientation.signs 7 0xb2a1ba51a184a573a1b2a372a186))).map Grid.toRows)
private def box27823_13_gram7_run32 : Option (Grid 12) := box27823_13_gram7_run32Rows.map Grid.ofRows
private theorem box27823_13_gram7_run32_eq : (box27823_13_gram7_run0.bind (run row27823Orientation.signs 7 0xb2a1ba51a184a573a1b2a372a186)) = box27823_13_gram7_run32 := by decide +kernel

private theorem box27823_13_gram7_run : box27823_13_gram6_left.bind (run row27823Orientation.signs 39 0xb2a1ba51a184a573a1b2a372a186a27661b37632ba8163b98193968132b992b661b592b391b361b3925365b291b29281b251321063b992b621b5968581b3849376b265b284b143b182b152b1b251) = box27823_13_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 7 0xb2a1ba51a184a573a1b2a372a186a27661b37632ba8163b98193968132b992b661b592b391b361b3925365b291b29281b251321063b992b621b5968581b3849376b265b284b143b182b152b1b251 box27823_13_gram7_run0_eq (box27823_13_gram7_run32_eq)

def box27823_13_gram7 : Tree 12 := .close 39 0xb2a1ba51a184a573a1b2a372a186a27661b37632ba8163b98193968132b992b661b592b391b361b3925365b291b29281b251321063b992b621b5968581b3849376b265b284b143b182b152b1b251
private theorem box27823_13_gram7_checked : box27823_13_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram7_run (by decide +kernel)

private def box27823_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram6_right.bind (run row27823Orientation.signs 28 0xb42042ba42a7b2a6b0a4a094a062a2b1b2a1a981a281ba21a18442b0a18660b46184b041403174b864a861b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_13_gram8_run0 : Option (Grid 12) := box27823_13_gram8_run0Rows.map Grid.ofRows
private theorem box27823_13_gram8_run0_eq : (box27823_13_gram6_right.bind (run row27823Orientation.signs 28 0xb42042ba42a7b2a6b0a4a094a062a2b1b2a1a981a281ba21a18442b0a18660b46184b041403174b864a861b3b493849384b143b1ba81b031)) = box27823_13_gram8_run0 := by decide +kernel

private theorem box27823_13_gram8_run : box27823_13_gram6_right.bind (run row27823Orientation.signs 28 0xb42042ba42a7b2a6b0a4a094a062a2b1b2a1a981a281ba21a18442b0a18660b46184b041403174b864a861b3b493849384b143b1ba81b031) = box27823_13_gram8_run0 :=
  box27823_13_gram8_run0_eq

def box27823_13_gram8 : Tree 12 := .close 28 0xb42042ba42a7b2a6b0a4a094a062a2b1b2a1a981a281ba21a18442b0a18660b46184b041403174b864a861b3b493849384b143b1ba81b031
private theorem box27823_13_gram8_checked : box27823_13_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram8_run (by decide +kernel)

def box27823_13_gram6 : Tree 12 := .split 7 0x859363b943b973b898b391b3b753 1 11 (59578023504273) box27823_13_gram7 box27823_13_gram8
private theorem box27823_13_gram6_checked : box27823_13_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram6_run box27823_13_gram6_left_eq box27823_13_gram6_right_eq box27823_13_gram7_checked box27823_13_gram8_checked

private def box27823_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram5_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_13_gram9_run0 : Option (Grid 12) := box27823_13_gram9_run0Rows.map Grid.ofRows
private theorem box27823_13_gram9_run0_eq : (box27823_13_gram5_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_13_gram9_run0 := by decide +kernel

private theorem box27823_13_gram9_run : box27823_13_gram5_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_13_gram9_run0 :=
  box27823_13_gram9_run0_eq

private def box27823_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram9_run0 0 0 1 11 (59578023504273) false).map Grid.toRows)
private def box27823_13_gram9_left : Option (Grid 12) := box27823_13_gram9_leftRows.map Grid.ofRows
private theorem box27823_13_gram9_left_eq : splitChild? row27823Orientation.signs box27823_13_gram9_run0 0 0 1 11 (59578023504273) false = box27823_13_gram9_left := by decide +kernel

private def box27823_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram9_run0 0 0 1 11 (59578023504273) true).map Grid.toRows)
private def box27823_13_gram9_right : Option (Grid 12) := box27823_13_gram9_rightRows.map Grid.ofRows
private theorem box27823_13_gram9_right_eq : splitChild? row27823Orientation.signs box27823_13_gram9_run0 0 0 1 11 (59578023504273) true = box27823_13_gram9_right := by decide +kernel

private def box27823_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram9_left.bind (run row27823Orientation.signs 32 0x9431432142ba42a7a2b443b142b1ba81a28121b0b4907490321097b870b591b39083b7539753a18282b180b1b2514251b051502121b0531091b881b3b49354b143b150b1b251b051b031))).map Grid.toRows)
private def box27823_13_gram10_run0 : Option (Grid 12) := box27823_13_gram10_run0Rows.map Grid.ofRows
private theorem box27823_13_gram10_run0_eq : (box27823_13_gram9_left.bind (run row27823Orientation.signs 32 0x9431432142ba42a7a2b443b142b1ba81a28121b0b4907490321097b870b591b39083b7539753a18282b180b1b2514251b051502121b0531091b881b3b49354b143b150b1b251b051b031)) = box27823_13_gram10_run0 := by decide +kernel

private def box27823_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram10_run0.bind (run row27823Orientation.signs 5 0x9431432142ba42a7a2b4))).map Grid.toRows)
private def box27823_13_gram10_run32 : Option (Grid 12) := box27823_13_gram10_run32Rows.map Grid.ofRows
private theorem box27823_13_gram10_run32_eq : (box27823_13_gram10_run0.bind (run row27823Orientation.signs 5 0x9431432142ba42a7a2b4)) = box27823_13_gram10_run32 := by decide +kernel

private theorem box27823_13_gram10_run : box27823_13_gram9_left.bind (run row27823Orientation.signs 37 0x9431432142ba42a7a2b443b142b1ba81a28121b0b4907490321097b870b591b39083b7539753a18282b180b1b2514251b051502121b0531091b881b3b49354b143b150b1b251b051b031) = box27823_13_gram10_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0x9431432142ba42a7a2b443b142b1ba81a28121b0b4907490321097b870b591b39083b7539753a18282b180b1b2514251b051502121b0531091b881b3b49354b143b150b1b251b051b031 box27823_13_gram10_run0_eq (box27823_13_gram10_run32_eq)

def box27823_13_gram10 : Tree 12 := .close 37 0x9431432142ba42a7a2b443b142b1ba81a28121b0b4907490321097b870b591b39083b7539753a18282b180b1b2514251b051502121b0531091b881b3b49354b143b150b1b251b051b031
private theorem box27823_13_gram10_checked : box27823_13_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram10_run (by decide +kernel)

private def box27823_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram9_right.bind (run row27823Orientation.signs 3 0x91b881b343b1))).map Grid.toRows)
private def box27823_13_gram11_run0 : Option (Grid 12) := box27823_13_gram11_run0Rows.map Grid.ofRows
private theorem box27823_13_gram11_run0_eq : (box27823_13_gram9_right.bind (run row27823Orientation.signs 3 0x91b881b343b1)) = box27823_13_gram11_run0 := by decide +kernel

private theorem box27823_13_gram11_run : box27823_13_gram9_right.bind (run row27823Orientation.signs 3 0x91b881b343b1) = box27823_13_gram11_run0 :=
  box27823_13_gram11_run0_eq

private def box27823_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram11_run0 0 0 3 11 (-105052143782299) false).map Grid.toRows)
private def box27823_13_gram11_left : Option (Grid 12) := box27823_13_gram11_leftRows.map Grid.ofRows
private theorem box27823_13_gram11_left_eq : splitChild? row27823Orientation.signs box27823_13_gram11_run0 0 0 3 11 (-105052143782299) false = box27823_13_gram11_left := by decide +kernel

private def box27823_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram11_run0 0 0 3 11 (-105052143782299) true).map Grid.toRows)
private def box27823_13_gram11_right : Option (Grid 12) := box27823_13_gram11_rightRows.map Grid.ofRows
private theorem box27823_13_gram11_right_eq : splitChild? row27823Orientation.signs box27823_13_gram11_run0 0 0 3 11 (-105052143782299) true = box27823_13_gram11_right := by decide +kernel

private def box27823_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram11_left.bind (run row27823Orientation.signs 23 0xa0949083a062a2b180b160b1b2a1ba81a981a2814031ba2121b061a861b5a18484938193439198b391b343b1b031))).map Grid.toRows)
private def box27823_13_gram12_run0 : Option (Grid 12) := box27823_13_gram12_run0Rows.map Grid.ofRows
private theorem box27823_13_gram12_run0_eq : (box27823_13_gram11_left.bind (run row27823Orientation.signs 23 0xa0949083a062a2b180b160b1b2a1ba81a981a2814031ba2121b061a861b5a18484938193439198b391b343b1b031)) = box27823_13_gram12_run0 := by decide +kernel

private theorem box27823_13_gram12_run : box27823_13_gram11_left.bind (run row27823Orientation.signs 23 0xa0949083a062a2b180b160b1b2a1ba81a981a2814031ba2121b061a861b5a18484938193439198b391b343b1b031) = box27823_13_gram12_run0 :=
  box27823_13_gram12_run0_eq

def box27823_13_gram12 : Tree 12 := .close 23 0xa0949083a062a2b180b160b1b2a1ba81a981a2814031ba2121b061a861b5a18484938193439198b391b343b1b031
private theorem box27823_13_gram12_checked : box27823_13_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram12_run (by decide +kernel)

private def box27823_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031))).map Grid.toRows)
private def box27823_13_gram13_run0 : Option (Grid 12) := box27823_13_gram13_run0Rows.map Grid.ofRows
private theorem box27823_13_gram13_run0_eq : (box27823_13_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031)) = box27823_13_gram13_run0 := by decide +kernel

private theorem box27823_13_gram13_run : box27823_13_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031) = box27823_13_gram13_run0 :=
  box27823_13_gram13_run0_eq

def box27823_13_gram13 : Tree 12 := .close 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031
private theorem box27823_13_gram13_checked : box27823_13_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram13_run (by decide +kernel)

def box27823_13_gram11 : Tree 12 := .split 3 0x91b881b343b1 3 11 (-105052143782299) box27823_13_gram12 box27823_13_gram13
private theorem box27823_13_gram11_checked : box27823_13_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram11_run box27823_13_gram11_left_eq box27823_13_gram11_right_eq box27823_13_gram12_checked box27823_13_gram13_checked

def box27823_13_gram9 : Tree 12 := .split 1 0x98b3 1 11 (59578023504273) box27823_13_gram10 box27823_13_gram11
private theorem box27823_13_gram9_checked : box27823_13_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram9_run box27823_13_gram9_left_eq box27823_13_gram9_right_eq box27823_13_gram10_checked box27823_13_gram11_checked

def box27823_13_gram5 : Tree 12 := .split 3 0x5021421021b5 3 11 (-113648793968962) box27823_13_gram6 box27823_13_gram9
private theorem box27823_13_gram5_checked : box27823_13_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram5_run box27823_13_gram5_left_eq box27823_13_gram5_right_eq box27823_13_gram6_checked box27823_13_gram9_checked

private def box27823_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041))).map Grid.toRows)
private def box27823_13_gram14_run0 : Option (Grid 12) := box27823_13_gram14_run0Rows.map Grid.ofRows
private theorem box27823_13_gram14_run0_eq : (box27823_13_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041)) = box27823_13_gram14_run0 := by decide +kernel

private theorem box27823_13_gram14_run : box27823_13_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041) = box27823_13_gram14_run0 :=
  box27823_13_gram14_run0_eq

private def box27823_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram14_run0 0 0 3 11 (-113648793968962) false).map Grid.toRows)
private def box27823_13_gram14_left : Option (Grid 12) := box27823_13_gram14_leftRows.map Grid.ofRows
private theorem box27823_13_gram14_left_eq : splitChild? row27823Orientation.signs box27823_13_gram14_run0 0 0 3 11 (-113648793968962) false = box27823_13_gram14_left := by decide +kernel

private def box27823_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram14_run0 0 0 3 11 (-113648793968962) true).map Grid.toRows)
private def box27823_13_gram14_right : Option (Grid 12) := box27823_13_gram14_rightRows.map Grid.ofRows
private theorem box27823_13_gram14_right_eq : splitChild? row27823Orientation.signs box27823_13_gram14_run0 0 0 3 11 (-113648793968962) true = box27823_13_gram14_right := by decide +kernel

private def box27823_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram14_left.bind (run row27823Orientation.signs 25 0xa0949083a062a2b18091a98121b0914060b9a18480b38493908380919681b041403143b9619898b391b3b25360b243b1b031))).map Grid.toRows)
private def box27823_13_gram15_run0 : Option (Grid 12) := box27823_13_gram15_run0Rows.map Grid.ofRows
private theorem box27823_13_gram15_run0_eq : (box27823_13_gram14_left.bind (run row27823Orientation.signs 25 0xa0949083a062a2b18091a98121b0914060b9a18480b38493908380919681b041403143b9619898b391b3b25360b243b1b031)) = box27823_13_gram15_run0 := by decide +kernel

private theorem box27823_13_gram15_run : box27823_13_gram14_left.bind (run row27823Orientation.signs 25 0xa0949083a062a2b18091a98121b0914060b9a18480b38493908380919681b041403143b9619898b391b3b25360b243b1b031) = box27823_13_gram15_run0 :=
  box27823_13_gram15_run0_eq

def box27823_13_gram15 : Tree 12 := .close 25 0xa0949083a062a2b18091a98121b0914060b9a18480b38493908380919681b041403143b9619898b391b3b25360b243b1b031
private theorem box27823_13_gram15_checked : box27823_13_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram15_run (by decide +kernel)

private def box27823_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3))).map Grid.toRows)
private def box27823_13_gram16_run0 : Option (Grid 12) := box27823_13_gram16_run0Rows.map Grid.ofRows
private theorem box27823_13_gram16_run0_eq : (box27823_13_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3)) = box27823_13_gram16_run0 := by decide +kernel

private theorem box27823_13_gram16_run : box27823_13_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3) = box27823_13_gram16_run0 :=
  box27823_13_gram16_run0_eq

private def box27823_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram16_run0 0 0 1 11 (90036514225343) false).map Grid.toRows)
private def box27823_13_gram16_left : Option (Grid 12) := box27823_13_gram16_leftRows.map Grid.ofRows
private theorem box27823_13_gram16_left_eq : splitChild? row27823Orientation.signs box27823_13_gram16_run0 0 0 1 11 (90036514225343) false = box27823_13_gram16_left := by decide +kernel

private def box27823_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram16_run0 0 0 1 11 (90036514225343) true).map Grid.toRows)
private def box27823_13_gram16_right : Option (Grid 12) := box27823_13_gram16_rightRows.map Grid.ofRows
private theorem box27823_13_gram16_right_eq : splitChild? row27823Orientation.signs box27823_13_gram16_run0 0 0 1 11 (90036514225343) true = box27823_13_gram16_right := by decide +kernel

private def box27823_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram16_left.bind (run row27823Orientation.signs 6 0x9140403121b5849384b143b1))).map Grid.toRows)
private def box27823_13_gram17_run0 : Option (Grid 12) := box27823_13_gram17_run0Rows.map Grid.ofRows
private theorem box27823_13_gram17_run0_eq : (box27823_13_gram16_left.bind (run row27823Orientation.signs 6 0x9140403121b5849384b143b1)) = box27823_13_gram17_run0 := by decide +kernel

private theorem box27823_13_gram17_run : box27823_13_gram16_left.bind (run row27823Orientation.signs 6 0x9140403121b5849384b143b1) = box27823_13_gram17_run0 :=
  box27823_13_gram17_run0_eq

private def box27823_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram17_run0 0 0 3 11 (-105052143782299) false).map Grid.toRows)
private def box27823_13_gram17_left : Option (Grid 12) := box27823_13_gram17_leftRows.map Grid.ofRows
private theorem box27823_13_gram17_left_eq : splitChild? row27823Orientation.signs box27823_13_gram17_run0 0 0 3 11 (-105052143782299) false = box27823_13_gram17_left := by decide +kernel

private def box27823_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram17_run0 0 0 3 11 (-105052143782299) true).map Grid.toRows)
private def box27823_13_gram17_right : Option (Grid 12) := box27823_13_gram17_rightRows.map Grid.ofRows
private theorem box27823_13_gram17_right_eq : splitChild? row27823Orientation.signs box27823_13_gram17_run0 0 0 3 11 (-105052143782299) true = box27823_13_gram17_right := by decide +kernel

private def box27823_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram17_left.bind (run row27823Orientation.signs 32 0xb2a0b240ba2042bab2a6a062ba21a2b02130321042a732a721a760b4a394a0949083b253a062a2b18091a98174b864a860b4a18480b3b4938493b041403143b973b871b598b391b3b75360b243b1b031))).map Grid.toRows)
private def box27823_13_gram18_run0 : Option (Grid 12) := box27823_13_gram18_run0Rows.map Grid.ofRows
private theorem box27823_13_gram18_run0_eq : (box27823_13_gram17_left.bind (run row27823Orientation.signs 32 0xb2a0b240ba2042bab2a6a062ba21a2b02130321042a732a721a760b4a394a0949083b253a062a2b18091a98174b864a860b4a18480b3b4938493b041403143b973b871b598b391b3b75360b243b1b031)) = box27823_13_gram18_run0 := by decide +kernel

private def box27823_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram18_run0.bind (run row27823Orientation.signs 8 0xb2a0b240ba2042bab2a6a062ba21a2b0))).map Grid.toRows)
private def box27823_13_gram18_run32 : Option (Grid 12) := box27823_13_gram18_run32Rows.map Grid.ofRows
private theorem box27823_13_gram18_run32_eq : (box27823_13_gram18_run0.bind (run row27823Orientation.signs 8 0xb2a0b240ba2042bab2a6a062ba21a2b0)) = box27823_13_gram18_run32 := by decide +kernel

private theorem box27823_13_gram18_run : box27823_13_gram17_left.bind (run row27823Orientation.signs 40 0xb2a0b240ba2042bab2a6a062ba21a2b02130321042a732a721a760b4a394a0949083b253a062a2b18091a98174b864a860b4a18480b3b4938493b041403143b973b871b598b391b3b75360b243b1b031) = box27823_13_gram18_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0xb2a0b240ba2042bab2a6a062ba21a2b02130321042a732a721a760b4a394a0949083b253a062a2b18091a98174b864a860b4a18480b3b4938493b041403143b973b871b598b391b3b75360b243b1b031 box27823_13_gram18_run0_eq (box27823_13_gram18_run32_eq)

def box27823_13_gram18 : Tree 12 := .close 40 0xb2a0b240ba2042bab2a6a062ba21a2b02130321042a732a721a760b4a394a0949083b253a062a2b18091a98174b864a860b4a18480b3b4938493b041403143b973b871b598b391b3b75360b243b1b031
private theorem box27823_13_gram18_checked : box27823_13_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram18_run (by decide +kernel)

private def box27823_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram17_right.bind (run row27823Orientation.signs 32 0xba20b210b2a6b0a4b0a2a062a2b0ba40ba2060b4a0949083a06260b18091a981a2b0914064a861a8a094a18484939083a062a2b160b18091ba81a98121b061a8a18498b391b381b380b3b493b031))).map Grid.toRows)
private def box27823_13_gram19_run0 : Option (Grid 12) := box27823_13_gram19_run0Rows.map Grid.ofRows
private theorem box27823_13_gram19_run0_eq : (box27823_13_gram17_right.bind (run row27823Orientation.signs 32 0xba20b210b2a6b0a4b0a2a062a2b0ba40ba2060b4a0949083a06260b18091a981a2b0914064a861a8a094a18484939083a062a2b160b18091ba81a98121b061a8a18498b391b381b380b3b493b031)) = box27823_13_gram19_run0 := by decide +kernel

private def box27823_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram19_run0.bind (run row27823Orientation.signs 7 0xba20b210b2a6b0a4b0a2a062a2b0))).map Grid.toRows)
private def box27823_13_gram19_run32 : Option (Grid 12) := box27823_13_gram19_run32Rows.map Grid.ofRows
private theorem box27823_13_gram19_run32_eq : (box27823_13_gram19_run0.bind (run row27823Orientation.signs 7 0xba20b210b2a6b0a4b0a2a062a2b0)) = box27823_13_gram19_run32 := by decide +kernel

private theorem box27823_13_gram19_run : box27823_13_gram17_right.bind (run row27823Orientation.signs 39 0xba20b210b2a6b0a4b0a2a062a2b0ba40ba2060b4a0949083a06260b18091a981a2b0914064a861a8a094a18484939083a062a2b160b18091ba81a98121b061a8a18498b391b381b380b3b493b031) = box27823_13_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 7 0xba20b210b2a6b0a4b0a2a062a2b0ba40ba2060b4a0949083a06260b18091a981a2b0914064a861a8a094a18484939083a062a2b160b18091ba81a98121b061a8a18498b391b381b380b3b493b031 box27823_13_gram19_run0_eq (box27823_13_gram19_run32_eq)

def box27823_13_gram19 : Tree 12 := .close 39 0xba20b210b2a6b0a4b0a2a062a2b0ba40ba2060b4a0949083a06260b18091a981a2b0914064a861a8a094a18484939083a062a2b160b18091ba81a98121b061a8a18498b391b381b380b3b493b031
private theorem box27823_13_gram19_checked : box27823_13_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram19_run (by decide +kernel)

def box27823_13_gram17 : Tree 12 := .split 6 0x9140403121b5849384b143b1 3 11 (-105052143782299) box27823_13_gram18 box27823_13_gram19
private theorem box27823_13_gram17_checked : box27823_13_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram17_run box27823_13_gram17_left_eq box27823_13_gram17_right_eq box27823_13_gram18_checked box27823_13_gram19_checked

private def box27823_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram16_right.bind (run row27823Orientation.signs 32 0xba40b42042bab253a0625341a2b042b0421042a660b4a0949083a06254b1a2b18091a98121b0541064a860b4a18491b3b493849360b243b150b140b1ba81b041b431b031))).map Grid.toRows)
private def box27823_13_gram20_run0 : Option (Grid 12) := box27823_13_gram20_run0Rows.map Grid.ofRows
private theorem box27823_13_gram20_run0_eq : (box27823_13_gram16_right.bind (run row27823Orientation.signs 32 0xba40b42042bab253a0625341a2b042b0421042a660b4a0949083a06254b1a2b18091a98121b0541064a860b4a18491b3b493849360b243b150b140b1ba81b041b431b031)) = box27823_13_gram20_run0 := by decide +kernel

private def box27823_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram20_run0.bind (run row27823Orientation.signs 2 0xba40b420))).map Grid.toRows)
private def box27823_13_gram20_run32 : Option (Grid 12) := box27823_13_gram20_run32Rows.map Grid.ofRows
private theorem box27823_13_gram20_run32_eq : (box27823_13_gram20_run0.bind (run row27823Orientation.signs 2 0xba40b420)) = box27823_13_gram20_run32 := by decide +kernel

private theorem box27823_13_gram20_run : box27823_13_gram16_right.bind (run row27823Orientation.signs 34 0xba40b42042bab253a0625341a2b042b0421042a660b4a0949083a06254b1a2b18091a98121b0541064a860b4a18491b3b493849360b243b150b140b1ba81b041b431b031) = box27823_13_gram20_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0xba40b42042bab253a0625341a2b042b0421042a660b4a0949083a06254b1a2b18091a98121b0541064a860b4a18491b3b493849360b243b150b140b1ba81b041b431b031 box27823_13_gram20_run0_eq (box27823_13_gram20_run32_eq)

def box27823_13_gram20 : Tree 12 := .close 34 0xba40b42042bab253a0625341a2b042b0421042a660b4a0949083a06254b1a2b18091a98121b0541064a860b4a18491b3b493849360b243b150b140b1ba81b041b431b031
private theorem box27823_13_gram20_checked : box27823_13_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram20_run (by decide +kernel)

def box27823_13_gram16 : Tree 12 := .split 3 0x64a8849398b3 1 11 (90036514225343) box27823_13_gram17 box27823_13_gram20
private theorem box27823_13_gram16_checked : box27823_13_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram16_run box27823_13_gram16_left_eq box27823_13_gram16_right_eq box27823_13_gram17_checked box27823_13_gram20_checked

def box27823_13_gram14 : Tree 12 := .split 6 0xa1b861b884b143b1ba81b041 3 11 (-113648793968962) box27823_13_gram15 box27823_13_gram16
private theorem box27823_13_gram14_checked : box27823_13_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram14_run box27823_13_gram14_left_eq box27823_13_gram14_right_eq box27823_13_gram15_checked box27823_13_gram16_checked

def box27823_13_gram4 : Tree 12 := .split 0 0x0 1 11 (74807268864808) box27823_13_gram5 box27823_13_gram14
private theorem box27823_13_gram4_checked : box27823_13_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram4_run box27823_13_gram4_left_eq box27823_13_gram4_right_eq box27823_13_gram5_checked box27823_13_gram14_checked

def box27823_13_gram2 : Tree 12 := .split 2 0x421021b5 3 11 (-130842094342288) box27823_13_gram3 box27823_13_gram4
private theorem box27823_13_gram2_checked : box27823_13_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram2_run box27823_13_gram2_left_eq box27823_13_gram2_right_eq box27823_13_gram3_checked box27823_13_gram4_checked

private def box27823_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram1_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_13_gram21_run0 : Option (Grid 12) := box27823_13_gram21_run0Rows.map Grid.ofRows
private theorem box27823_13_gram21_run0_eq : (box27823_13_gram1_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_13_gram21_run0 := by decide +kernel

private theorem box27823_13_gram21_run : box27823_13_gram1_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_13_gram21_run0 :=
  box27823_13_gram21_run0_eq

def box27823_13_gram21 : Tree 12 := .close 1 0x43b1
private theorem box27823_13_gram21_checked : box27823_13_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram21_run (by decide +kernel)

def box27823_13_gram1 : Tree 12 := .split 3 0x73b8b753b253 1 11 (105265759585878) box27823_13_gram2 box27823_13_gram21
theorem box27823_13_gram1_checked : box27823_13_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram1_run box27823_13_gram1_left_eq box27823_13_gram1_right_eq box27823_13_gram2_checked box27823_13_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
