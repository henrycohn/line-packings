module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

/-! # Gram checks for row 27823 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253))).map Grid.toRows)
private def box27823_14_gram1_run0 : Option (Grid 12) := box27823_14_gram1_run0Rows.map Grid.ofRows
private theorem box27823_14_gram1_run0_eq : (box27823_14_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253)) = box27823_14_gram1_run0 := by decide +kernel

private theorem box27823_14_gram1_run : box27823_14_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253) = box27823_14_gram1_run0 :=
  box27823_14_gram1_run0_eq

private def box27823_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram1_run0 0 0 1 11 (105463878393109) false).map Grid.toRows)
private def box27823_14_gram1_left : Option (Grid 12) := box27823_14_gram1_leftRows.map Grid.ofRows
private theorem box27823_14_gram1_left_eq : splitChild? row27823Orientation.signs box27823_14_gram1_run0 0 0 1 11 (105463878393109) false = box27823_14_gram1_left := by decide +kernel

private def box27823_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram1_run0 0 0 1 11 (105463878393109) true).map Grid.toRows)
private def box27823_14_gram1_right : Option (Grid 12) := box27823_14_gram1_rightRows.map Grid.ofRows
private theorem box27823_14_gram1_right_eq : splitChild? row27823Orientation.signs box27823_14_gram1_run0 0 0 1 11 (105463878393109) true = box27823_14_gram1_right := by decide +kernel

private def box27823_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5))).map Grid.toRows)
private def box27823_14_gram2_run0 : Option (Grid 12) := box27823_14_gram2_run0Rows.map Grid.ofRows
private theorem box27823_14_gram2_run0_eq : (box27823_14_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5)) = box27823_14_gram2_run0 := by decide +kernel

private theorem box27823_14_gram2_run : box27823_14_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5) = box27823_14_gram2_run0 :=
  box27823_14_gram2_run0_eq

private def box27823_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram2_run0 0 0 3 11 (-129346424472513) false).map Grid.toRows)
private def box27823_14_gram2_left : Option (Grid 12) := box27823_14_gram2_leftRows.map Grid.ofRows
private theorem box27823_14_gram2_left_eq : splitChild? row27823Orientation.signs box27823_14_gram2_run0 0 0 3 11 (-129346424472513) false = box27823_14_gram2_left := by decide +kernel

private def box27823_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram2_run0 0 0 3 11 (-129346424472513) true).map Grid.toRows)
private def box27823_14_gram2_right : Option (Grid 12) := box27823_14_gram2_rightRows.map Grid.ofRows
private theorem box27823_14_gram2_right_eq : splitChild? row27823Orientation.signs box27823_14_gram2_run0 0 0 3 11 (-129346424472513) true = box27823_14_gram2_right := by decide +kernel

private def box27823_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram2_left.bind (run row27823Orientation.signs 20 0xb42042ba42a7b4937493b073975353b2ba724231403143b997b873b8a2b732b598b3b753b25343b1))).map Grid.toRows)
private def box27823_14_gram3_run0 : Option (Grid 12) := box27823_14_gram3_run0Rows.map Grid.ofRows
private theorem box27823_14_gram3_run0_eq : (box27823_14_gram2_left.bind (run row27823Orientation.signs 20 0xb42042ba42a7b4937493b073975353b2ba724231403143b997b873b8a2b732b598b3b753b25343b1)) = box27823_14_gram3_run0 := by decide +kernel

private theorem box27823_14_gram3_run : box27823_14_gram2_left.bind (run row27823Orientation.signs 20 0xb42042ba42a7b4937493b073975353b2ba724231403143b997b873b8a2b732b598b3b753b25343b1) = box27823_14_gram3_run0 :=
  box27823_14_gram3_run0_eq

def box27823_14_gram3 : Tree 12 := .close 20 0xb42042ba42a7b4937493b073975353b2ba724231403143b997b873b8a2b732b598b3b753b25343b1
private theorem box27823_14_gram3_checked : box27823_14_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram3_run (by decide +kernel)

private theorem box27823_14_gram4_run : box27823_14_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_14_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_14_gram2_right

private def box27823_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram2_right 0 0 1 11 (76148034573042) false).map Grid.toRows)
private def box27823_14_gram4_left : Option (Grid 12) := box27823_14_gram4_leftRows.map Grid.ofRows
private theorem box27823_14_gram4_left_eq : splitChild? row27823Orientation.signs box27823_14_gram2_right 0 0 1 11 (76148034573042) false = box27823_14_gram4_left := by decide +kernel

private def box27823_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram2_right 0 0 1 11 (76148034573042) true).map Grid.toRows)
private def box27823_14_gram4_right : Option (Grid 12) := box27823_14_gram4_rightRows.map Grid.ofRows
private theorem box27823_14_gram4_right_eq : splitChild? row27823Orientation.signs box27823_14_gram2_right 0 0 1 11 (76148034573042) true = box27823_14_gram4_right := by decide +kernel

private def box27823_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5))).map Grid.toRows)
private def box27823_14_gram5_run0 : Option (Grid 12) := box27823_14_gram5_run0Rows.map Grid.ofRows
private theorem box27823_14_gram5_run0_eq : (box27823_14_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5)) = box27823_14_gram5_run0 := by decide +kernel

private theorem box27823_14_gram5_run : box27823_14_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5) = box27823_14_gram5_run0 :=
  box27823_14_gram5_run0_eq

private def box27823_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram5_run0 0 0 3 11 (-112585080770213) false).map Grid.toRows)
private def box27823_14_gram5_left : Option (Grid 12) := box27823_14_gram5_leftRows.map Grid.ofRows
private theorem box27823_14_gram5_left_eq : splitChild? row27823Orientation.signs box27823_14_gram5_run0 0 0 3 11 (-112585080770213) false = box27823_14_gram5_left := by decide +kernel

private def box27823_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram5_run0 0 0 3 11 (-112585080770213) true).map Grid.toRows)
private def box27823_14_gram5_right : Option (Grid 12) := box27823_14_gram5_rightRows.map Grid.ofRows
private theorem box27823_14_gram5_right_eq : splitChild? row27823Orientation.signs box27823_14_gram5_run0 0 0 3 11 (-112585080770213) true = box27823_14_gram5_right := by decide +kernel

private def box27823_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram5_left.bind (run row27823Orientation.signs 14 0x61b3914063b99685859365b2403143b973b898b391b3b753b25343b1))).map Grid.toRows)
private def box27823_14_gram6_run0 : Option (Grid 12) := box27823_14_gram6_run0Rows.map Grid.ofRows
private theorem box27823_14_gram6_run0_eq : (box27823_14_gram5_left.bind (run row27823Orientation.signs 14 0x61b3914063b99685859365b2403143b973b898b391b3b753b25343b1)) = box27823_14_gram6_run0 := by decide +kernel

private theorem box27823_14_gram6_run : box27823_14_gram5_left.bind (run row27823Orientation.signs 14 0x61b3914063b99685859365b2403143b973b898b391b3b753b25343b1) = box27823_14_gram6_run0 :=
  box27823_14_gram6_run0_eq

private def box27823_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram6_run0 0 0 1 11 (61490112663009) false).map Grid.toRows)
private def box27823_14_gram6_left : Option (Grid 12) := box27823_14_gram6_leftRows.map Grid.ofRows
private theorem box27823_14_gram6_left_eq : splitChild? row27823Orientation.signs box27823_14_gram6_run0 0 0 1 11 (61490112663009) false = box27823_14_gram6_left := by decide +kernel

private def box27823_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram6_run0 0 0 1 11 (61490112663009) true).map Grid.toRows)
private def box27823_14_gram6_right : Option (Grid 12) := box27823_14_gram6_rightRows.map Grid.ofRows
private theorem box27823_14_gram6_right_eq : splitChild? row27823Orientation.signs box27823_14_gram6_run0 0 0 1 11 (61490112663009) true = box27823_14_gram6_right := by decide +kernel

private def box27823_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram6_left.bind (run row27823Orientation.signs 32 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186a2b461b3819363b932b9a27692b391b391b27632ba8196819281b25142514231321063b992b682b561b521b5968581b3b493849376b265b284b154b152b1b251))).map Grid.toRows)
private def box27823_14_gram7_run0 : Option (Grid 12) := box27823_14_gram7_run0Rows.map Grid.ofRows
private theorem box27823_14_gram7_run0_eq : (box27823_14_gram6_left.bind (run row27823Orientation.signs 32 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186a2b461b3819363b932b9a27692b391b391b27632ba8196819281b25142514231321063b992b682b561b521b5968581b3b493849376b265b284b154b152b1b251)) = box27823_14_gram7_run0 := by decide +kernel

private def box27823_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram7_run0.bind (run row27823Orientation.signs 11 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186))).map Grid.toRows)
private def box27823_14_gram7_run32 : Option (Grid 12) := box27823_14_gram7_run32Rows.map Grid.ofRows
private theorem box27823_14_gram7_run32_eq : (box27823_14_gram7_run0.bind (run row27823Orientation.signs 11 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186)) = box27823_14_gram7_run32 := by decide +kernel

private theorem box27823_14_gram7_run : box27823_14_gram6_left.bind (run row27823Orientation.signs 43 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186a2b461b3819363b932b9a27692b391b391b27632ba8196819281b25142514231321063b992b682b561b521b5968581b3b493849376b265b284b154b152b1b251) = box27823_14_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186a2b461b3819363b932b9a27692b391b391b27632ba8196819281b25142514231321063b992b682b561b521b5968581b3b493849376b265b284b154b152b1b251 box27823_14_gram7_run0_eq (box27823_14_gram7_run32_eq)

def box27823_14_gram7 : Tree 12 := .close 43 0xba62a2b1b2a1ba51ba21a184a573a1b2a372ba81a186a2b461b3819363b932b9a27692b391b391b27632ba8196819281b25142514231321063b992b682b561b521b5968581b3b493849376b265b284b154b152b1b251
private theorem box27823_14_gram7_checked : box27823_14_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram7_run (by decide +kernel)

private def box27823_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram6_right.bind (run row27823Orientation.signs 24 0xb42042bab2a6b0a4a094a062a2b1b2a1a981ba21a18442b6a18660b4618464a8b493849360b284b143b1ba81b041b031))).map Grid.toRows)
private def box27823_14_gram8_run0 : Option (Grid 12) := box27823_14_gram8_run0Rows.map Grid.ofRows
private theorem box27823_14_gram8_run0_eq : (box27823_14_gram6_right.bind (run row27823Orientation.signs 24 0xb42042bab2a6b0a4a094a062a2b1b2a1a981ba21a18442b6a18660b4618464a8b493849360b284b143b1ba81b041b031)) = box27823_14_gram8_run0 := by decide +kernel

private theorem box27823_14_gram8_run : box27823_14_gram6_right.bind (run row27823Orientation.signs 24 0xb42042bab2a6b0a4a094a062a2b1b2a1a981ba21a18442b6a18660b4618464a8b493849360b284b143b1ba81b041b031) = box27823_14_gram8_run0 :=
  box27823_14_gram8_run0_eq

def box27823_14_gram8 : Tree 12 := .close 24 0xb42042bab2a6b0a4a094a062a2b1b2a1a981ba21a18442b6a18660b4618464a8b493849360b284b143b1ba81b041b031
private theorem box27823_14_gram8_checked : box27823_14_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram8_run (by decide +kernel)

def box27823_14_gram6 : Tree 12 := .split 14 0x61b3914063b99685859365b2403143b973b898b391b3b753b25343b1 1 11 (61490112663009) box27823_14_gram7 box27823_14_gram8
private theorem box27823_14_gram6_checked : box27823_14_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram6_run box27823_14_gram6_left_eq box27823_14_gram6_right_eq box27823_14_gram7_checked box27823_14_gram8_checked

private def box27823_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram5_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_14_gram9_run0 : Option (Grid 12) := box27823_14_gram9_run0Rows.map Grid.ofRows
private theorem box27823_14_gram9_run0_eq : (box27823_14_gram5_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_14_gram9_run0 := by decide +kernel

private theorem box27823_14_gram9_run : box27823_14_gram5_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_14_gram9_run0 :=
  box27823_14_gram9_run0_eq

private def box27823_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram9_run0 0 0 1 11 (61490112663009) false).map Grid.toRows)
private def box27823_14_gram9_left : Option (Grid 12) := box27823_14_gram9_leftRows.map Grid.ofRows
private theorem box27823_14_gram9_left_eq : splitChild? row27823Orientation.signs box27823_14_gram9_run0 0 0 1 11 (61490112663009) false = box27823_14_gram9_left := by decide +kernel

private def box27823_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram9_run0 0 0 1 11 (61490112663009) true).map Grid.toRows)
private def box27823_14_gram9_right : Option (Grid 12) := box27823_14_gram9_rightRows.map Grid.ofRows
private theorem box27823_14_gram9_right_eq : splitChild? row27823Orientation.signs box27823_14_gram9_run0 0 0 1 11 (61490112663009) true = box27823_14_gram9_right := by decide +kernel

private def box27823_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram9_left.bind (run row27823Orientation.signs 32 0x94314321321042ba42a7a2b442b14391ba81b25121b0b490749097b870b591b390839753a182b75282b152b180b1a281b2514251b051502121b091b881b3b49354b143b182b150b1b251b051b031))).map Grid.toRows)
private def box27823_14_gram10_run0 : Option (Grid 12) := box27823_14_gram10_run0Rows.map Grid.ofRows
private theorem box27823_14_gram10_run0_eq : (box27823_14_gram9_left.bind (run row27823Orientation.signs 32 0x94314321321042ba42a7a2b442b14391ba81b25121b0b490749097b870b591b390839753a182b75282b152b180b1a281b2514251b051502121b091b881b3b49354b143b182b150b1b251b051b031)) = box27823_14_gram10_run0 := by decide +kernel

private def box27823_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram10_run0.bind (run row27823Orientation.signs 7 0x94314321321042ba42a7a2b442b1))).map Grid.toRows)
private def box27823_14_gram10_run32 : Option (Grid 12) := box27823_14_gram10_run32Rows.map Grid.ofRows
private theorem box27823_14_gram10_run32_eq : (box27823_14_gram10_run0.bind (run row27823Orientation.signs 7 0x94314321321042ba42a7a2b442b1)) = box27823_14_gram10_run32 := by decide +kernel

private theorem box27823_14_gram10_run : box27823_14_gram9_left.bind (run row27823Orientation.signs 39 0x94314321321042ba42a7a2b442b14391ba81b25121b0b490749097b870b591b390839753a182b75282b152b180b1a281b2514251b051502121b091b881b3b49354b143b182b150b1b251b051b031) = box27823_14_gram10_run32 :=
  run_from_eq row27823Orientation.signs 32 7 0x94314321321042ba42a7a2b442b14391ba81b25121b0b490749097b870b591b390839753a182b75282b152b180b1a281b2514251b051502121b091b881b3b49354b143b182b150b1b251b051b031 box27823_14_gram10_run0_eq (box27823_14_gram10_run32_eq)

def box27823_14_gram10 : Tree 12 := .close 39 0x94314321321042ba42a7a2b442b14391ba81b25121b0b490749097b870b591b390839753a182b75282b152b180b1a281b2514251b051502121b091b881b3b49354b143b182b150b1b251b051b031
private theorem box27823_14_gram10_checked : box27823_14_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram10_run (by decide +kernel)

private def box27823_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram9_right.bind (run row27823Orientation.signs 4 0xa1b891b881b343b1))).map Grid.toRows)
private def box27823_14_gram11_run0 : Option (Grid 12) := box27823_14_gram11_run0Rows.map Grid.ofRows
private theorem box27823_14_gram11_run0_eq : (box27823_14_gram9_right.bind (run row27823Orientation.signs 4 0xa1b891b881b343b1)) = box27823_14_gram11_run0 := by decide +kernel

private theorem box27823_14_gram11_run : box27823_14_gram9_right.bind (run row27823Orientation.signs 4 0xa1b891b881b343b1) = box27823_14_gram11_run0 :=
  box27823_14_gram11_run0_eq

private def box27823_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram11_run0 0 0 3 11 (-104204408919063) false).map Grid.toRows)
private def box27823_14_gram11_left : Option (Grid 12) := box27823_14_gram11_leftRows.map Grid.ofRows
private theorem box27823_14_gram11_left_eq : splitChild? row27823Orientation.signs box27823_14_gram11_run0 0 0 3 11 (-104204408919063) false = box27823_14_gram11_left := by decide +kernel

private def box27823_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram11_run0 0 0 3 11 (-104204408919063) true).map Grid.toRows)
private def box27823_14_gram11_right : Option (Grid 12) := box27823_14_gram11_rightRows.map Grid.ofRows
private theorem box27823_14_gram11_right_eq : splitChild? row27823Orientation.signs box27823_14_gram11_run0 0 0 3 11 (-104204408919063) true = box27823_14_gram11_right := by decide +kernel

private def box27823_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram11_left.bind (run row27823Orientation.signs 21 0xb0a4a094a062a2b160b1b2a1ba81a981ba2121b061a861b5a184b49384938193b25198b391b343b1b031))).map Grid.toRows)
private def box27823_14_gram12_run0 : Option (Grid 12) := box27823_14_gram12_run0Rows.map Grid.ofRows
private theorem box27823_14_gram12_run0_eq : (box27823_14_gram11_left.bind (run row27823Orientation.signs 21 0xb0a4a094a062a2b160b1b2a1ba81a981ba2121b061a861b5a184b49384938193b25198b391b343b1b031)) = box27823_14_gram12_run0 := by decide +kernel

private theorem box27823_14_gram12_run : box27823_14_gram11_left.bind (run row27823Orientation.signs 21 0xb0a4a094a062a2b160b1b2a1ba81a981ba2121b061a861b5a184b49384938193b25198b391b343b1b031) = box27823_14_gram12_run0 :=
  box27823_14_gram12_run0_eq

def box27823_14_gram12 : Tree 12 := .close 21 0xb0a4a094a062a2b160b1b2a1ba81a981ba2121b061a861b5a184b49384938193b25198b391b343b1b031
private theorem box27823_14_gram12_checked : box27823_14_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram12_run (by decide +kernel)

private def box27823_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram11_right.bind (run row27823Orientation.signs 15 0x81a2a2b182b1b2a121b0a184849381934391ba81b25121b098b391b3b031))).map Grid.toRows)
private def box27823_14_gram13_run0 : Option (Grid 12) := box27823_14_gram13_run0Rows.map Grid.ofRows
private theorem box27823_14_gram13_run0_eq : (box27823_14_gram11_right.bind (run row27823Orientation.signs 15 0x81a2a2b182b1b2a121b0a184849381934391ba81b25121b098b391b3b031)) = box27823_14_gram13_run0 := by decide +kernel

private theorem box27823_14_gram13_run : box27823_14_gram11_right.bind (run row27823Orientation.signs 15 0x81a2a2b182b1b2a121b0a184849381934391ba81b25121b098b391b3b031) = box27823_14_gram13_run0 :=
  box27823_14_gram13_run0_eq

def box27823_14_gram13 : Tree 12 := .close 15 0x81a2a2b182b1b2a121b0a184849381934391ba81b25121b098b391b3b031
private theorem box27823_14_gram13_checked : box27823_14_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram13_run (by decide +kernel)

def box27823_14_gram11 : Tree 12 := .split 4 0xa1b891b881b343b1 3 11 (-104204408919063) box27823_14_gram12 box27823_14_gram13
private theorem box27823_14_gram11_checked : box27823_14_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram11_run box27823_14_gram11_left_eq box27823_14_gram11_right_eq box27823_14_gram12_checked box27823_14_gram13_checked

def box27823_14_gram9 : Tree 12 := .split 1 0x98b3 1 11 (61490112663009) box27823_14_gram10 box27823_14_gram11
private theorem box27823_14_gram9_checked : box27823_14_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram9_run box27823_14_gram9_left_eq box27823_14_gram9_right_eq box27823_14_gram10_checked box27823_14_gram11_checked

def box27823_14_gram5 : Tree 12 := .split 3 0x5021421021b5 3 11 (-112585080770213) box27823_14_gram6 box27823_14_gram9
private theorem box27823_14_gram5_checked : box27823_14_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram5_run box27823_14_gram5_left_eq box27823_14_gram5_right_eq box27823_14_gram6_checked box27823_14_gram9_checked

private def box27823_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041))).map Grid.toRows)
private def box27823_14_gram14_run0 : Option (Grid 12) := box27823_14_gram14_run0Rows.map Grid.ofRows
private theorem box27823_14_gram14_run0_eq : (box27823_14_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041)) = box27823_14_gram14_run0 := by decide +kernel

private theorem box27823_14_gram14_run : box27823_14_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041) = box27823_14_gram14_run0 :=
  box27823_14_gram14_run0_eq

private def box27823_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram14_run0 0 0 3 11 (-112585080770213) false).map Grid.toRows)
private def box27823_14_gram14_left : Option (Grid 12) := box27823_14_gram14_leftRows.map Grid.ofRows
private theorem box27823_14_gram14_left_eq : splitChild? row27823Orientation.signs box27823_14_gram14_run0 0 0 3 11 (-112585080770213) false = box27823_14_gram14_left := by decide +kernel

private def box27823_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram14_run0 0 0 3 11 (-112585080770213) true).map Grid.toRows)
private def box27823_14_gram14_right : Option (Grid 12) := box27823_14_gram14_rightRows.map Grid.ofRows
private theorem box27823_14_gram14_right_eq : splitChild? row27823Orientation.signs box27823_14_gram14_run0 0 0 3 11 (-112585080770213) true = box27823_14_gram14_right := by decide +kernel

private def box27823_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram14_left.bind (run row27823Orientation.signs 20 0xa094a062a2b1a98121b060b9a1848493908360b280919681b041403143b998b391b3b25343b1b031))).map Grid.toRows)
private def box27823_14_gram15_run0 : Option (Grid 12) := box27823_14_gram15_run0Rows.map Grid.ofRows
private theorem box27823_14_gram15_run0_eq : (box27823_14_gram14_left.bind (run row27823Orientation.signs 20 0xa094a062a2b1a98121b060b9a1848493908360b280919681b041403143b998b391b3b25343b1b031)) = box27823_14_gram15_run0 := by decide +kernel

private theorem box27823_14_gram15_run : box27823_14_gram14_left.bind (run row27823Orientation.signs 20 0xa094a062a2b1a98121b060b9a1848493908360b280919681b041403143b998b391b3b25343b1b031) = box27823_14_gram15_run0 :=
  box27823_14_gram15_run0_eq

def box27823_14_gram15 : Tree 12 := .close 20 0xa094a062a2b1a98121b060b9a1848493908360b280919681b041403143b998b391b3b25343b1b031
private theorem box27823_14_gram15_checked : box27823_14_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram15_run (by decide +kernel)

private def box27823_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram14_right.bind (run row27823Orientation.signs 4 0x42a664a8849398b3))).map Grid.toRows)
private def box27823_14_gram16_run0 : Option (Grid 12) := box27823_14_gram16_run0Rows.map Grid.ofRows
private theorem box27823_14_gram16_run0_eq : (box27823_14_gram14_right.bind (run row27823Orientation.signs 4 0x42a664a8849398b3)) = box27823_14_gram16_run0 := by decide +kernel

private theorem box27823_14_gram16_run : box27823_14_gram14_right.bind (run row27823Orientation.signs 4 0x42a664a8849398b3) = box27823_14_gram16_run0 :=
  box27823_14_gram16_run0_eq

private def box27823_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram16_run0 0 0 1 11 (90805956483075) false).map Grid.toRows)
private def box27823_14_gram16_left : Option (Grid 12) := box27823_14_gram16_leftRows.map Grid.ofRows
private theorem box27823_14_gram16_left_eq : splitChild? row27823Orientation.signs box27823_14_gram16_run0 0 0 1 11 (90805956483075) false = box27823_14_gram16_left := by decide +kernel

private def box27823_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram16_run0 0 0 1 11 (90805956483075) true).map Grid.toRows)
private def box27823_14_gram16_right : Option (Grid 12) := box27823_14_gram16_rightRows.map Grid.ofRows
private theorem box27823_14_gram16_right_eq : splitChild? row27823Orientation.signs box27823_14_gram16_run0 0 0 1 11 (90805956483075) true = box27823_14_gram16_right := by decide +kernel

private def box27823_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram16_left.bind (run row27823Orientation.signs 3 0x403184b154b1))).map Grid.toRows)
private def box27823_14_gram17_run0 : Option (Grid 12) := box27823_14_gram17_run0Rows.map Grid.ofRows
private theorem box27823_14_gram17_run0_eq : (box27823_14_gram16_left.bind (run row27823Orientation.signs 3 0x403184b154b1)) = box27823_14_gram17_run0 := by decide +kernel

private theorem box27823_14_gram17_run : box27823_14_gram16_left.bind (run row27823Orientation.signs 3 0x403184b154b1) = box27823_14_gram17_run0 :=
  box27823_14_gram17_run0_eq

private def box27823_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram17_run0 0 0 3 11 (-104204408919063) false).map Grid.toRows)
private def box27823_14_gram17_left : Option (Grid 12) := box27823_14_gram17_leftRows.map Grid.ofRows
private theorem box27823_14_gram17_left_eq : splitChild? row27823Orientation.signs box27823_14_gram17_run0 0 0 3 11 (-104204408919063) false = box27823_14_gram17_left := by decide +kernel

private def box27823_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram17_run0 0 0 3 11 (-104204408919063) true).map Grid.toRows)
private def box27823_14_gram17_right : Option (Grid 12) := box27823_14_gram17_rightRows.map Grid.ofRows
private theorem box27823_14_gram17_right_eq : splitChild? row27823Orientation.signs box27823_14_gram17_run0 0 0 3 11 (-104204408919063) true = box27823_14_gram17_right := by decide +kernel

private def box27823_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram17_left.bind (run row27823Orientation.signs 32 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b05490914063b964a8a094a18480b3b49384939083a062a2b18091a9819681b0415041403143b973b861a860b4a18498b391b3b4938493b753b25360b263b143b150b1b031))).map Grid.toRows)
private def box27823_14_gram18_run0 : Option (Grid 12) := box27823_14_gram18_run0Rows.map Grid.ofRows
private theorem box27823_14_gram18_run0_eq : (box27823_14_gram17_left.bind (run row27823Orientation.signs 32 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b05490914063b964a8a094a18480b3b49384939083a062a2b18091a9819681b0415041403143b973b861a860b4a18498b391b3b4938493b753b25360b263b143b150b1b031)) = box27823_14_gram18_run0 := by decide +kernel

private def box27823_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram18_run0.bind (run row27823Orientation.signs 32 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b054909140))).map Grid.toRows)
private def box27823_14_gram18_run32 : Option (Grid 12) := box27823_14_gram18_run32Rows.map Grid.ofRows
private theorem box27823_14_gram18_run32_eq : (box27823_14_gram18_run0.bind (run row27823Orientation.signs 32 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b054909140)) = box27823_14_gram18_run32 := by decide +kernel

private def box27823_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram18_run32.bind (run row27823Orientation.signs 13 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a310))).map Grid.toRows)
private def box27823_14_gram18_run64 : Option (Grid 12) := box27823_14_gram18_run64Rows.map Grid.ofRows
private theorem box27823_14_gram18_run64_eq : (box27823_14_gram18_run32.bind (run row27823Orientation.signs 13 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a310)) = box27823_14_gram18_run64 := by decide +kernel

private theorem box27823_14_gram18_run : box27823_14_gram17_left.bind (run row27823Orientation.signs 77 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b05490914063b964a8a094a18480b3b49384939083a062a2b18091a9819681b0415041403143b973b861a860b4a18498b391b3b4938493b753b25360b263b143b150b1b031) = box27823_14_gram18_run64 :=
  run_from_eq row27823Orientation.signs 32 45 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b05490914063b964a8a094a18480b3b49384939083a062a2b18091a9819681b0415041403143b973b861a860b4a18498b391b3b4938493b753b25360b263b143b150b1b031 box27823_14_gram18_run0_eq (run_from_eq row27823Orientation.signs 32 13 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b054909140 box27823_14_gram18_run32_eq (box27823_14_gram18_run64_eq))

def box27823_14_gram18 : Tree 12 := .close 77 0x312032baa3b821a7b2a671b5b7a0ba20a094a9b3a062a2b0a3107095a094a9b39083a062a2b0a31080a4605365b260b2a062a2b063b997b8b25360b2a0629681534132a760b4a394a09461b3908354b18091a981a2b05490914063b964a8a094a18480b3b49384939083a062a2b18091a9819681b0415041403143b973b861a860b4a18498b391b3b4938493b753b25360b263b143b150b1b031
private theorem box27823_14_gram18_checked : box27823_14_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram18_run (by decide +kernel)

private def box27823_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram17_right.bind (run row27823Orientation.signs 31 0xba40ba20b42042ba40baa0b2b0a2a2b0ba2042a6a0949083a0b28091a9819140a1848493a062a2b160b1ba8121b061a8a18498b391b381b380b3b493b031))).map Grid.toRows)
private def box27823_14_gram19_run0 : Option (Grid 12) := box27823_14_gram19_run0Rows.map Grid.ofRows
private theorem box27823_14_gram19_run0_eq : (box27823_14_gram17_right.bind (run row27823Orientation.signs 31 0xba40ba20b42042ba40baa0b2b0a2a2b0ba2042a6a0949083a0b28091a9819140a1848493a062a2b160b1ba8121b061a8a18498b391b381b380b3b493b031)) = box27823_14_gram19_run0 := by decide +kernel

private theorem box27823_14_gram19_run : box27823_14_gram17_right.bind (run row27823Orientation.signs 31 0xba40ba20b42042ba40baa0b2b0a2a2b0ba2042a6a0949083a0b28091a9819140a1848493a062a2b160b1ba8121b061a8a18498b391b381b380b3b493b031) = box27823_14_gram19_run0 :=
  box27823_14_gram19_run0_eq

def box27823_14_gram19 : Tree 12 := .close 31 0xba40ba20b42042ba40baa0b2b0a2a2b0ba2042a6a0949083a0b28091a9819140a1848493a062a2b160b1ba8121b061a8a18498b391b381b380b3b493b031
private theorem box27823_14_gram19_checked : box27823_14_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram19_run (by decide +kernel)

def box27823_14_gram17 : Tree 12 := .split 3 0x403184b154b1 3 11 (-104204408919063) box27823_14_gram18 box27823_14_gram19
private theorem box27823_14_gram17_checked : box27823_14_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram17_run box27823_14_gram17_left_eq box27823_14_gram17_right_eq box27823_14_gram18_checked box27823_14_gram19_checked

private def box27823_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram16_right.bind (run row27823Orientation.signs 24 0xb042b240b42042ba42a6a2b4b253a2b1534142b0541064a8a184b493849384b154b143b150b140b1ba81b041b431b031))).map Grid.toRows)
private def box27823_14_gram20_run0 : Option (Grid 12) := box27823_14_gram20_run0Rows.map Grid.ofRows
private theorem box27823_14_gram20_run0_eq : (box27823_14_gram16_right.bind (run row27823Orientation.signs 24 0xb042b240b42042ba42a6a2b4b253a2b1534142b0541064a8a184b493849384b154b143b150b140b1ba81b041b431b031)) = box27823_14_gram20_run0 := by decide +kernel

private theorem box27823_14_gram20_run : box27823_14_gram16_right.bind (run row27823Orientation.signs 24 0xb042b240b42042ba42a6a2b4b253a2b1534142b0541064a8a184b493849384b154b143b150b140b1ba81b041b431b031) = box27823_14_gram20_run0 :=
  box27823_14_gram20_run0_eq

def box27823_14_gram20 : Tree 12 := .close 24 0xb042b240b42042ba42a6a2b4b253a2b1534142b0541064a8a184b493849384b154b143b150b140b1ba81b041b431b031
private theorem box27823_14_gram20_checked : box27823_14_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram20_run (by decide +kernel)

def box27823_14_gram16 : Tree 12 := .split 4 0x42a664a8849398b3 1 11 (90805956483075) box27823_14_gram17 box27823_14_gram20
private theorem box27823_14_gram16_checked : box27823_14_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram16_run box27823_14_gram16_left_eq box27823_14_gram16_right_eq box27823_14_gram17_checked box27823_14_gram20_checked

def box27823_14_gram14 : Tree 12 := .split 6 0xa1b861b884b143b1ba81b041 3 11 (-112585080770213) box27823_14_gram15 box27823_14_gram16
private theorem box27823_14_gram14_checked : box27823_14_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram14_run box27823_14_gram14_left_eq box27823_14_gram14_right_eq box27823_14_gram15_checked box27823_14_gram16_checked

def box27823_14_gram4 : Tree 12 := .split 0 0x0 1 11 (76148034573042) box27823_14_gram5 box27823_14_gram14
private theorem box27823_14_gram4_checked : box27823_14_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram4_run box27823_14_gram4_left_eq box27823_14_gram4_right_eq box27823_14_gram5_checked box27823_14_gram14_checked

def box27823_14_gram2 : Tree 12 := .split 2 0x421021b5 3 11 (-129346424472513) box27823_14_gram3 box27823_14_gram4
private theorem box27823_14_gram2_checked : box27823_14_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram2_run box27823_14_gram2_left_eq box27823_14_gram2_right_eq box27823_14_gram3_checked box27823_14_gram4_checked

private def box27823_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram1_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_14_gram21_run0 : Option (Grid 12) := box27823_14_gram21_run0Rows.map Grid.ofRows
private theorem box27823_14_gram21_run0_eq : (box27823_14_gram1_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_14_gram21_run0 := by decide +kernel

private theorem box27823_14_gram21_run : box27823_14_gram1_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_14_gram21_run0 :=
  box27823_14_gram21_run0_eq

def box27823_14_gram21 : Tree 12 := .close 1 0x43b1
private theorem box27823_14_gram21_checked : box27823_14_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram21_run (by decide +kernel)

def box27823_14_gram1 : Tree 12 := .split 2 0xb753b253 1 11 (105463878393109) box27823_14_gram2 box27823_14_gram21
theorem box27823_14_gram1_checked : box27823_14_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram1_run box27823_14_gram1_left_eq box27823_14_gram1_right_eq box27823_14_gram2_checked box27823_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
