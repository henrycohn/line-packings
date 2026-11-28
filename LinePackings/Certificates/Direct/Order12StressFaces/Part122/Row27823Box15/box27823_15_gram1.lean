module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

/-! # Gram checks for row 27823 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253))).map Grid.toRows)
private def box27823_15_gram1_run0 : Option (Grid 12) := box27823_15_gram1_run0Rows.map Grid.ofRows
private theorem box27823_15_gram1_run0_eq : (box27823_15_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253)) = box27823_15_gram1_run0 := by decide +kernel

private theorem box27823_15_gram1_run : box27823_15_gram0_left.bind (run row27823Orientation.signs 2 0xb753b253) = box27823_15_gram1_run0 :=
  box27823_15_gram1_run0_eq

private def box27823_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram1_run0 0 0 1 11 (105555312960074) false).map Grid.toRows)
private def box27823_15_gram1_left : Option (Grid 12) := box27823_15_gram1_leftRows.map Grid.ofRows
private theorem box27823_15_gram1_left_eq : splitChild? row27823Orientation.signs box27823_15_gram1_run0 0 0 1 11 (105555312960074) false = box27823_15_gram1_left := by decide +kernel

private def box27823_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram1_run0 0 0 1 11 (105555312960074) true).map Grid.toRows)
private def box27823_15_gram1_right : Option (Grid 12) := box27823_15_gram1_rightRows.map Grid.ofRows
private theorem box27823_15_gram1_right_eq : splitChild? row27823Orientation.signs box27823_15_gram1_run0 0 0 1 11 (105555312960074) true = box27823_15_gram1_right := by decide +kernel

private def box27823_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5))).map Grid.toRows)
private def box27823_15_gram2_run0 : Option (Grid 12) := box27823_15_gram2_run0Rows.map Grid.ofRows
private theorem box27823_15_gram2_run0_eq : (box27823_15_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5)) = box27823_15_gram2_run0 := by decide +kernel

private theorem box27823_15_gram2_run : box27823_15_gram1_left.bind (run row27823Orientation.signs 2 0x421021b5) = box27823_15_gram2_run0 :=
  box27823_15_gram2_run0_eq

private def box27823_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram2_run0 0 0 3 11 (-127797540139662) false).map Grid.toRows)
private def box27823_15_gram2_left : Option (Grid 12) := box27823_15_gram2_leftRows.map Grid.ofRows
private theorem box27823_15_gram2_left_eq : splitChild? row27823Orientation.signs box27823_15_gram2_run0 0 0 3 11 (-127797540139662) false = box27823_15_gram2_left := by decide +kernel

private def box27823_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram2_run0 0 0 3 11 (-127797540139662) true).map Grid.toRows)
private def box27823_15_gram2_right : Option (Grid 12) := box27823_15_gram2_rightRows.map Grid.ofRows
private theorem box27823_15_gram2_right_eq : splitChild? row27823Orientation.signs box27823_15_gram2_run0 0 0 3 11 (-127797540139662) true = box27823_15_gram2_right := by decide +kernel

private def box27823_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b0739753b253b0414231403143b997b873b8a2b7ba8732b598b3b75353b243b1))).map Grid.toRows)
private def box27823_15_gram3_run0 : Option (Grid 12) := box27823_15_gram3_run0Rows.map Grid.ofRows
private theorem box27823_15_gram3_run0_eq : (box27823_15_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b0739753b253b0414231403143b997b873b8a2b7ba8732b598b3b75353b243b1)) = box27823_15_gram3_run0 := by decide +kernel

private theorem box27823_15_gram3_run : box27823_15_gram2_left.bind (run row27823Orientation.signs 21 0xb42042ba42a7b4937493b0739753b253b0414231403143b997b873b8a2b7ba8732b598b3b75353b243b1) = box27823_15_gram3_run0 :=
  box27823_15_gram3_run0_eq

def box27823_15_gram3 : Tree 12 := .close 21 0xb42042ba42a7b4937493b0739753b253b0414231403143b997b873b8a2b7ba8732b598b3b75353b243b1
private theorem box27823_15_gram3_checked : box27823_15_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram3_run (by decide +kernel)

private def box27823_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram2_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram4_run0 : Option (Grid 12) := box27823_15_gram4_run0Rows.map Grid.ofRows
private theorem box27823_15_gram4_run0_eq : (box27823_15_gram2_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram4_run0 := by decide +kernel

private theorem box27823_15_gram4_run : box27823_15_gram2_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram4_run0 :=
  box27823_15_gram4_run0_eq

private def box27823_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram4_run0 0 0 1 11 (77467396590255) false).map Grid.toRows)
private def box27823_15_gram4_left : Option (Grid 12) := box27823_15_gram4_leftRows.map Grid.ofRows
private theorem box27823_15_gram4_left_eq : splitChild? row27823Orientation.signs box27823_15_gram4_run0 0 0 1 11 (77467396590255) false = box27823_15_gram4_left := by decide +kernel

private def box27823_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram4_run0 0 0 1 11 (77467396590255) true).map Grid.toRows)
private def box27823_15_gram4_right : Option (Grid 12) := box27823_15_gram4_rightRows.map Grid.ofRows
private theorem box27823_15_gram4_right_eq : splitChild? row27823Orientation.signs box27823_15_gram4_run0 0 0 1 11 (77467396590255) true = box27823_15_gram4_right := by decide +kernel

private def box27823_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5))).map Grid.toRows)
private def box27823_15_gram5_run0 : Option (Grid 12) := box27823_15_gram5_run0Rows.map Grid.ofRows
private theorem box27823_15_gram5_run0_eq : (box27823_15_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5)) = box27823_15_gram5_run0 := by decide +kernel

private theorem box27823_15_gram5_run : box27823_15_gram4_left.bind (run row27823Orientation.signs 3 0x5021421021b5) = box27823_15_gram5_run0 :=
  box27823_15_gram5_run0_eq

private def box27823_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram5_run0 0 0 3 11 (-111477345441986) false).map Grid.toRows)
private def box27823_15_gram5_left : Option (Grid 12) := box27823_15_gram5_leftRows.map Grid.ofRows
private theorem box27823_15_gram5_left_eq : splitChild? row27823Orientation.signs box27823_15_gram5_run0 0 0 3 11 (-111477345441986) false = box27823_15_gram5_left := by decide +kernel

private def box27823_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram5_run0 0 0 3 11 (-111477345441986) true).map Grid.toRows)
private def box27823_15_gram5_right : Option (Grid 12) := box27823_15_gram5_rightRows.map Grid.ofRows
private theorem box27823_15_gram5_right_eq : splitChild? row27823Orientation.signs box27823_15_gram5_run0 0 0 3 11 (-111477345441986) true = box27823_15_gram5_right := by decide +kernel

private def box27823_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram5_left.bind (run row27823Orientation.signs 6 0x43b973b898b391b3b753b253))).map Grid.toRows)
private def box27823_15_gram6_run0 : Option (Grid 12) := box27823_15_gram6_run0Rows.map Grid.ofRows
private theorem box27823_15_gram6_run0_eq : (box27823_15_gram5_left.bind (run row27823Orientation.signs 6 0x43b973b898b391b3b753b253)) = box27823_15_gram6_run0 := by decide +kernel

private theorem box27823_15_gram6_run : box27823_15_gram5_left.bind (run row27823Orientation.signs 6 0x43b973b898b391b3b753b253) = box27823_15_gram6_run0 :=
  box27823_15_gram6_run0_eq

private def box27823_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram6_run0 0 0 1 11 (63423438405346) false).map Grid.toRows)
private def box27823_15_gram6_left : Option (Grid 12) := box27823_15_gram6_leftRows.map Grid.ofRows
private theorem box27823_15_gram6_left_eq : splitChild? row27823Orientation.signs box27823_15_gram6_run0 0 0 1 11 (63423438405346) false = box27823_15_gram6_left := by decide +kernel

private def box27823_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram6_run0 0 0 1 11 (63423438405346) true).map Grid.toRows)
private def box27823_15_gram6_right : Option (Grid 12) := box27823_15_gram6_rightRows.map Grid.ofRows
private theorem box27823_15_gram6_right_eq : splitChild? row27823Orientation.signs box27823_15_gram6_run0 0 0 1 11 (63423438405346) true = box27823_15_gram6_right := by decide +kernel

private def box27823_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram6_left.bind (run row27823Orientation.signs 32 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372ba81a18691b361b3a1b291b263b932b992b6a2b492b39283ba819681b251425142313210a27661b521b5b493849376b265b2615284b154b143b182b152b1b251))).map Grid.toRows)
private def box27823_15_gram7_run0 : Option (Grid 12) := box27823_15_gram7_run0Rows.map Grid.ofRows
private theorem box27823_15_gram7_run0_eq : (box27823_15_gram6_left.bind (run row27823Orientation.signs 32 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372ba81a18691b361b3a1b291b263b932b992b6a2b492b39283ba819681b251425142313210a27661b521b5b493849376b265b2615284b154b143b182b152b1b251)) = box27823_15_gram7_run0 := by decide +kernel

private def box27823_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram7_run0.bind (run row27823Orientation.signs 11 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372))).map Grid.toRows)
private def box27823_15_gram7_run32 : Option (Grid 12) := box27823_15_gram7_run32Rows.map Grid.ofRows
private theorem box27823_15_gram7_run32_eq : (box27823_15_gram7_run0.bind (run row27823Orientation.signs 11 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372)) = box27823_15_gram7_run32 := by decide +kernel

private theorem box27823_15_gram7_run : box27823_15_gram6_left.bind (run row27823Orientation.signs 43 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372ba81a18691b361b3a1b291b263b932b992b6a2b492b39283ba819681b251425142313210a27661b521b5b493849376b265b2615284b154b143b182b152b1b251) = box27823_15_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372ba81a18691b361b3a1b291b263b932b992b6a2b492b39283ba819681b251425142313210a27661b521b5b493849376b265b2615284b154b143b182b152b1b251 box27823_15_gram7_run0_eq (box27823_15_gram7_run32_eq)

def box27823_15_gram7 : Tree 12 := .close 43 0xb1a2ba72a2b1b2a1ba51ba21a1848193a573a1b2a372ba81a18691b361b3a1b291b263b932b992b6a2b492b39283ba819681b251425142313210a27661b521b5b493849376b265b2615284b154b143b182b152b1b251
private theorem box27823_15_gram7_checked : box27823_15_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram7_run (by decide +kernel)

private def box27823_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram6_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6b0a4a094a0b2a062a2b1b2a1a981a281ba2160b4a1844231403142b0a1b864a8b493849384b143b1ba81b041b031))).map Grid.toRows)
private def box27823_15_gram8_run0 : Option (Grid 12) := box27823_15_gram8_run0Rows.map Grid.ofRows
private theorem box27823_15_gram8_run0_eq : (box27823_15_gram6_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6b0a4a094a0b2a062a2b1b2a1a981a281ba2160b4a1844231403142b0a1b864a8b493849384b143b1ba81b041b031)) = box27823_15_gram8_run0 := by decide +kernel

private theorem box27823_15_gram8_run : box27823_15_gram6_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6b0a4a094a0b2a062a2b1b2a1a981a281ba2160b4a1844231403142b0a1b864a8b493849384b143b1ba81b041b031) = box27823_15_gram8_run0 :=
  box27823_15_gram8_run0_eq

def box27823_15_gram8 : Tree 12 := .close 26 0xb42042bab2a6b0a4a094a0b2a062a2b1b2a1a981a281ba2160b4a1844231403142b0a1b864a8b493849384b143b1ba81b041b031
private theorem box27823_15_gram8_checked : box27823_15_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram8_run (by decide +kernel)

def box27823_15_gram6 : Tree 12 := .split 6 0x43b973b898b391b3b753b253 1 11 (63423438405346) box27823_15_gram7 box27823_15_gram8
private theorem box27823_15_gram6_checked : box27823_15_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram6_run box27823_15_gram6_left_eq box27823_15_gram6_right_eq box27823_15_gram7_checked box27823_15_gram8_checked

private def box27823_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram5_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram9_run0 : Option (Grid 12) := box27823_15_gram9_run0Rows.map Grid.ofRows
private theorem box27823_15_gram9_run0_eq : (box27823_15_gram5_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram9_run0 := by decide +kernel

private theorem box27823_15_gram9_run : box27823_15_gram5_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram9_run0 :=
  box27823_15_gram9_run0_eq

private def box27823_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram9_run0 0 0 1 11 (63423438405346) false).map Grid.toRows)
private def box27823_15_gram9_left : Option (Grid 12) := box27823_15_gram9_leftRows.map Grid.ofRows
private theorem box27823_15_gram9_left_eq : splitChild? row27823Orientation.signs box27823_15_gram9_run0 0 0 1 11 (63423438405346) false = box27823_15_gram9_left := by decide +kernel

private def box27823_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram9_run0 0 0 1 11 (63423438405346) true).map Grid.toRows)
private def box27823_15_gram9_right : Option (Grid 12) := box27823_15_gram9_rightRows.map Grid.ofRows
private theorem box27823_15_gram9_right_eq : splitChild? row27823Orientation.signs box27823_15_gram9_run0 0 0 1 11 (63423438405346) true = box27823_15_gram9_right := by decide +kernel

private def box27823_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram9_left.bind (run row27823Orientation.signs 32 0x94314321321042ba42a7a2b443b142b1ba8121b0b490749097b870b591b39083a182b75282b152b180b1a281b2514251b051502121b091b881b380b3b49354b143b182b150b1b251b051b031))).map Grid.toRows)
private def box27823_15_gram10_run0 : Option (Grid 12) := box27823_15_gram10_run0Rows.map Grid.ofRows
private theorem box27823_15_gram10_run0_eq : (box27823_15_gram9_left.bind (run row27823Orientation.signs 32 0x94314321321042ba42a7a2b443b142b1ba8121b0b490749097b870b591b39083a182b75282b152b180b1a281b2514251b051502121b091b881b380b3b49354b143b182b150b1b251b051b031)) = box27823_15_gram10_run0 := by decide +kernel

private def box27823_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram10_run0.bind (run row27823Orientation.signs 6 0x94314321321042ba42a7a2b4))).map Grid.toRows)
private def box27823_15_gram10_run32 : Option (Grid 12) := box27823_15_gram10_run32Rows.map Grid.ofRows
private theorem box27823_15_gram10_run32_eq : (box27823_15_gram10_run0.bind (run row27823Orientation.signs 6 0x94314321321042ba42a7a2b4)) = box27823_15_gram10_run32 := by decide +kernel

private theorem box27823_15_gram10_run : box27823_15_gram9_left.bind (run row27823Orientation.signs 38 0x94314321321042ba42a7a2b443b142b1ba8121b0b490749097b870b591b39083a182b75282b152b180b1a281b2514251b051502121b091b881b380b3b49354b143b182b150b1b251b051b031) = box27823_15_gram10_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0x94314321321042ba42a7a2b443b142b1ba8121b0b490749097b870b591b39083a182b75282b152b180b1a281b2514251b051502121b091b881b380b3b49354b143b182b150b1b251b051b031 box27823_15_gram10_run0_eq (box27823_15_gram10_run32_eq)

def box27823_15_gram10 : Tree 12 := .close 38 0x94314321321042ba42a7a2b443b142b1ba8121b0b490749097b870b591b39083a182b75282b152b180b1a281b2514251b051502121b091b881b380b3b49354b143b182b150b1b251b051b031
private theorem box27823_15_gram10_checked : box27823_15_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram10_run (by decide +kernel)

private def box27823_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram9_right.bind (run row27823Orientation.signs 7 0xb251a1b891b881b384b154b143b1))).map Grid.toRows)
private def box27823_15_gram11_run0 : Option (Grid 12) := box27823_15_gram11_run0Rows.map Grid.ofRows
private theorem box27823_15_gram11_run0_eq : (box27823_15_gram9_right.bind (run row27823Orientation.signs 7 0xb251a1b891b881b384b154b143b1)) = box27823_15_gram11_run0 := by decide +kernel

private theorem box27823_15_gram11_run : box27823_15_gram9_right.bind (run row27823Orientation.signs 7 0xb251a1b891b881b384b154b143b1) = box27823_15_gram11_run0 :=
  box27823_15_gram11_run0_eq

private def box27823_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram11_run0 0 0 3 11 (-103317248093148) false).map Grid.toRows)
private def box27823_15_gram11_left : Option (Grid 12) := box27823_15_gram11_leftRows.map Grid.ofRows
private theorem box27823_15_gram11_left_eq : splitChild? row27823Orientation.signs box27823_15_gram11_run0 0 0 3 11 (-103317248093148) false = box27823_15_gram11_left := by decide +kernel

private def box27823_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram11_run0 0 0 3 11 (-103317248093148) true).map Grid.toRows)
private def box27823_15_gram11_right : Option (Grid 12) := box27823_15_gram11_rightRows.map Grid.ofRows
private theorem box27823_15_gram11_right_eq : splitChild? row27823Orientation.signs box27823_15_gram11_run0 0 0 3 11 (-103317248093148) true = box27823_15_gram11_right := by decide +kernel

private def box27823_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram11_left.bind (run row27823Orientation.signs 30 0xba40b42042ba40bab2a6a0949083a062a2b160b1b2a1a981ba2121b061a861b5a18491b3b4938493ba81b251425121b098b381b360b243b180b1b031))).map Grid.toRows)
private def box27823_15_gram12_run0 : Option (Grid 12) := box27823_15_gram12_run0Rows.map Grid.ofRows
private theorem box27823_15_gram12_run0_eq : (box27823_15_gram11_left.bind (run row27823Orientation.signs 30 0xba40b42042ba40bab2a6a0949083a062a2b160b1b2a1a981ba2121b061a861b5a18491b3b4938493ba81b251425121b098b381b360b243b180b1b031)) = box27823_15_gram12_run0 := by decide +kernel

private theorem box27823_15_gram12_run : box27823_15_gram11_left.bind (run row27823Orientation.signs 30 0xba40b42042ba40bab2a6a0949083a062a2b160b1b2a1a981ba2121b061a861b5a18491b3b4938493ba81b251425121b098b381b360b243b180b1b031) = box27823_15_gram12_run0 :=
  box27823_15_gram12_run0_eq

def box27823_15_gram12 : Tree 12 := .close 30 0xba40b42042ba40bab2a6a0949083a062a2b160b1b2a1a981ba2121b061a861b5a18491b3b4938493ba81b251425121b098b381b360b243b180b1b031
private theorem box27823_15_gram12_checked : box27823_15_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram12_run (by decide +kernel)

private def box27823_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031))).map Grid.toRows)
private def box27823_15_gram13_run0 : Option (Grid 12) := box27823_15_gram13_run0Rows.map Grid.ofRows
private theorem box27823_15_gram13_run0_eq : (box27823_15_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031)) = box27823_15_gram13_run0 := by decide +kernel

private theorem box27823_15_gram13_run : box27823_15_gram11_right.bind (run row27823Orientation.signs 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031) = box27823_15_gram13_run0 :=
  box27823_15_gram13_run0_eq

def box27823_15_gram13 : Tree 12 := .close 14 0x81a2a2b182b1ba8121b0a184849381934391b25121b098b391b3b031
private theorem box27823_15_gram13_checked : box27823_15_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram13_run (by decide +kernel)

def box27823_15_gram11 : Tree 12 := .split 7 0xb251a1b891b881b384b154b143b1 3 11 (-103317248093148) box27823_15_gram12 box27823_15_gram13
private theorem box27823_15_gram11_checked : box27823_15_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram11_run box27823_15_gram11_left_eq box27823_15_gram11_right_eq box27823_15_gram12_checked box27823_15_gram13_checked

def box27823_15_gram9 : Tree 12 := .split 1 0x98b3 1 11 (63423438405346) box27823_15_gram10 box27823_15_gram11
private theorem box27823_15_gram9_checked : box27823_15_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram9_run box27823_15_gram9_left_eq box27823_15_gram9_right_eq box27823_15_gram10_checked box27823_15_gram11_checked

def box27823_15_gram5 : Tree 12 := .split 3 0x5021421021b5 3 11 (-111477345441986) box27823_15_gram6 box27823_15_gram9
private theorem box27823_15_gram5_checked : box27823_15_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram5_run box27823_15_gram5_left_eq box27823_15_gram5_right_eq box27823_15_gram6_checked box27823_15_gram9_checked

private def box27823_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041))).map Grid.toRows)
private def box27823_15_gram14_run0 : Option (Grid 12) := box27823_15_gram14_run0Rows.map Grid.ofRows
private theorem box27823_15_gram14_run0_eq : (box27823_15_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041)) = box27823_15_gram14_run0 := by decide +kernel

private theorem box27823_15_gram14_run : box27823_15_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041) = box27823_15_gram14_run0 :=
  box27823_15_gram14_run0_eq

private def box27823_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram14_run0 0 0 3 11 (-111477345441986) false).map Grid.toRows)
private def box27823_15_gram14_left : Option (Grid 12) := box27823_15_gram14_leftRows.map Grid.ofRows
private theorem box27823_15_gram14_left_eq : splitChild? row27823Orientation.signs box27823_15_gram14_run0 0 0 3 11 (-111477345441986) false = box27823_15_gram14_left := by decide +kernel

private def box27823_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram14_run0 0 0 3 11 (-111477345441986) true).map Grid.toRows)
private def box27823_15_gram14_right : Option (Grid 12) := box27823_15_gram14_rightRows.map Grid.ofRows
private theorem box27823_15_gram14_right_eq : splitChild? row27823Orientation.signs box27823_15_gram14_run0 0 0 3 11 (-111477345441986) true = box27823_15_gram14_right := by decide +kernel

private def box27823_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram14_left.bind (run row27823Orientation.signs 27 0xa094a062a981a2b060b9a094a1848493908360b280919681b041403143b9a2b7a086a9b480b498b391b3b4938493b753b25343b1b031))).map Grid.toRows)
private def box27823_15_gram15_run0 : Option (Grid 12) := box27823_15_gram15_run0Rows.map Grid.ofRows
private theorem box27823_15_gram15_run0_eq : (box27823_15_gram14_left.bind (run row27823Orientation.signs 27 0xa094a062a981a2b060b9a094a1848493908360b280919681b041403143b9a2b7a086a9b480b498b391b3b4938493b753b25343b1b031)) = box27823_15_gram15_run0 := by decide +kernel

private theorem box27823_15_gram15_run : box27823_15_gram14_left.bind (run row27823Orientation.signs 27 0xa094a062a981a2b060b9a094a1848493908360b280919681b041403143b9a2b7a086a9b480b498b391b3b4938493b753b25343b1b031) = box27823_15_gram15_run0 :=
  box27823_15_gram15_run0_eq

def box27823_15_gram15 : Tree 12 := .close 27 0xa094a062a981a2b060b9a094a1848493908360b280919681b041403143b9a2b7a086a9b480b498b391b3b4938493b753b25343b1b031
private theorem box27823_15_gram15_checked : box27823_15_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram15_run (by decide +kernel)

private def box27823_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram14_right.bind (run row27823Orientation.signs 7 0xa981a04164a8a184849398b391b3))).map Grid.toRows)
private def box27823_15_gram16_run0 : Option (Grid 12) := box27823_15_gram16_run0Rows.map Grid.ofRows
private theorem box27823_15_gram16_run0_eq : (box27823_15_gram14_right.bind (run row27823Orientation.signs 7 0xa981a04164a8a184849398b391b3)) = box27823_15_gram16_run0 := by decide +kernel

private theorem box27823_15_gram16_run : box27823_15_gram14_right.bind (run row27823Orientation.signs 7 0xa981a04164a8a184849398b391b3) = box27823_15_gram16_run0 :=
  box27823_15_gram16_run0_eq

private def box27823_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram16_run0 0 0 1 11 (91511354775164) false).map Grid.toRows)
private def box27823_15_gram16_left : Option (Grid 12) := box27823_15_gram16_leftRows.map Grid.ofRows
private theorem box27823_15_gram16_left_eq : splitChild? row27823Orientation.signs box27823_15_gram16_run0 0 0 1 11 (91511354775164) false = box27823_15_gram16_left := by decide +kernel

private def box27823_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram16_run0 0 0 1 11 (91511354775164) true).map Grid.toRows)
private def box27823_15_gram16_right : Option (Grid 12) := box27823_15_gram16_rightRows.map Grid.ofRows
private theorem box27823_15_gram16_right_eq : splitChild? row27823Orientation.signs box27823_15_gram16_run0 0 0 1 11 (91511354775164) true = box27823_15_gram16_right := by decide +kernel

private def box27823_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram16_left.bind (run row27823Orientation.signs 4 0x91404031421021b5))).map Grid.toRows)
private def box27823_15_gram17_run0 : Option (Grid 12) := box27823_15_gram17_run0Rows.map Grid.ofRows
private theorem box27823_15_gram17_run0_eq : (box27823_15_gram16_left.bind (run row27823Orientation.signs 4 0x91404031421021b5)) = box27823_15_gram17_run0 := by decide +kernel

private theorem box27823_15_gram17_run : box27823_15_gram16_left.bind (run row27823Orientation.signs 4 0x91404031421021b5) = box27823_15_gram17_run0 :=
  box27823_15_gram17_run0_eq

private def box27823_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram17_run0 0 0 3 11 (-103317248093148) false).map Grid.toRows)
private def box27823_15_gram17_left : Option (Grid 12) := box27823_15_gram17_leftRows.map Grid.ofRows
private theorem box27823_15_gram17_left_eq : splitChild? row27823Orientation.signs box27823_15_gram17_run0 0 0 3 11 (-103317248093148) false = box27823_15_gram17_left := by decide +kernel

private def box27823_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram17_run0 0 0 3 11 (-103317248093148) true).map Grid.toRows)
private def box27823_15_gram17_right : Option (Grid 12) := box27823_15_gram17_rightRows.map Grid.ofRows
private theorem box27823_15_gram17_right_eq : splitChild? row27823Orientation.signs box27823_15_gram17_run0 0 0 3 11 (-103317248093148) true = box27823_15_gram17_right := by decide +kernel

private def box27823_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram17_left.bind (run row27823Orientation.signs 32 0xb052b042504252b1b24042bab2535341a2b042a6a094a06254b1a98142b0549060b9a184b4938493908360b26052a2b18091968198b391b380b3b25343b150b1b031))).map Grid.toRows)
private def box27823_15_gram18_run0 : Option (Grid 12) := box27823_15_gram18_run0Rows.map Grid.ofRows
private theorem box27823_15_gram18_run0_eq : (box27823_15_gram17_left.bind (run row27823Orientation.signs 32 0xb052b042504252b1b24042bab2535341a2b042a6a094a06254b1a98142b0549060b9a184b4938493908360b26052a2b18091968198b391b380b3b25343b150b1b031)) = box27823_15_gram18_run0 := by decide +kernel

private def box27823_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram18_run0.bind (run row27823Orientation.signs 1 0xb052))).map Grid.toRows)
private def box27823_15_gram18_run32 : Option (Grid 12) := box27823_15_gram18_run32Rows.map Grid.ofRows
private theorem box27823_15_gram18_run32_eq : (box27823_15_gram18_run0.bind (run row27823Orientation.signs 1 0xb052)) = box27823_15_gram18_run32 := by decide +kernel

private theorem box27823_15_gram18_run : box27823_15_gram17_left.bind (run row27823Orientation.signs 33 0xb052b042504252b1b24042bab2535341a2b042a6a094a06254b1a98142b0549060b9a184b4938493908360b26052a2b18091968198b391b380b3b25343b150b1b031) = box27823_15_gram18_run32 :=
  run_from_eq row27823Orientation.signs 32 1 0xb052b042504252b1b24042bab2535341a2b042a6a094a06254b1a98142b0549060b9a184b4938493908360b26052a2b18091968198b391b380b3b25343b150b1b031 box27823_15_gram18_run0_eq (box27823_15_gram18_run32_eq)

def box27823_15_gram18 : Tree 12 := .close 33 0xb052b042504252b1b24042bab2535341a2b042a6a094a06254b1a98142b0549060b9a184b4938493908360b26052a2b18091968198b391b380b3b25343b150b1b031
private theorem box27823_15_gram18_checked : box27823_15_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram18_run (by decide +kernel)

private def box27823_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram17_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6ba2042a6a0949083a0b2a981a2b0a094a1848493a062a2b18091ba81a98198b391b381b380b3b493605250b1b031))).map Grid.toRows)
private def box27823_15_gram19_run0 : Option (Grid 12) := box27823_15_gram19_run0Rows.map Grid.ofRows
private theorem box27823_15_gram19_run0_eq : (box27823_15_gram17_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6ba2042a6a0949083a0b2a981a2b0a094a1848493a062a2b18091ba81a98198b391b381b380b3b493605250b1b031)) = box27823_15_gram19_run0 := by decide +kernel

private theorem box27823_15_gram19_run : box27823_15_gram17_right.bind (run row27823Orientation.signs 26 0xb42042bab2a6ba2042a6a0949083a0b2a981a2b0a094a1848493a062a2b18091ba81a98198b391b381b380b3b493605250b1b031) = box27823_15_gram19_run0 :=
  box27823_15_gram19_run0_eq

def box27823_15_gram19 : Tree 12 := .close 26 0xb42042bab2a6ba2042a6a0949083a0b2a981a2b0a094a1848493a062a2b18091ba81a98198b391b381b380b3b493605250b1b031
private theorem box27823_15_gram19_checked : box27823_15_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram19_run (by decide +kernel)

def box27823_15_gram17 : Tree 12 := .split 4 0x91404031421021b5 3 11 (-103317248093148) box27823_15_gram18 box27823_15_gram19
private theorem box27823_15_gram17_checked : box27823_15_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram17_run box27823_15_gram17_left_eq box27823_15_gram17_right_eq box27823_15_gram18_checked box27823_15_gram19_checked

private def box27823_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram16_right.bind (run row27823Orientation.signs 23 0xb42042ba42a6a2b4b0a4a0b2a062a2b042b064a842a6a0b460b4a094b493849343b1a2b140b1ba81b041b431b031))).map Grid.toRows)
private def box27823_15_gram20_run0 : Option (Grid 12) := box27823_15_gram20_run0Rows.map Grid.ofRows
private theorem box27823_15_gram20_run0_eq : (box27823_15_gram16_right.bind (run row27823Orientation.signs 23 0xb42042ba42a6a2b4b0a4a0b2a062a2b042b064a842a6a0b460b4a094b493849343b1a2b140b1ba81b041b431b031)) = box27823_15_gram20_run0 := by decide +kernel

private theorem box27823_15_gram20_run : box27823_15_gram16_right.bind (run row27823Orientation.signs 23 0xb42042ba42a6a2b4b0a4a0b2a062a2b042b064a842a6a0b460b4a094b493849343b1a2b140b1ba81b041b431b031) = box27823_15_gram20_run0 :=
  box27823_15_gram20_run0_eq

def box27823_15_gram20 : Tree 12 := .close 23 0xb42042ba42a6a2b4b0a4a0b2a062a2b042b064a842a6a0b460b4a094b493849343b1a2b140b1ba81b041b431b031
private theorem box27823_15_gram20_checked : box27823_15_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram20_run (by decide +kernel)

def box27823_15_gram16 : Tree 12 := .split 7 0xa981a04164a8a184849398b391b3 1 11 (91511354775164) box27823_15_gram17 box27823_15_gram20
private theorem box27823_15_gram16_checked : box27823_15_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram16_run box27823_15_gram16_left_eq box27823_15_gram16_right_eq box27823_15_gram17_checked box27823_15_gram20_checked

def box27823_15_gram14 : Tree 12 := .split 6 0xa1b861b884b143b1ba81b041 3 11 (-111477345441986) box27823_15_gram15 box27823_15_gram16
private theorem box27823_15_gram14_checked : box27823_15_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram14_run box27823_15_gram14_left_eq box27823_15_gram14_right_eq box27823_15_gram15_checked box27823_15_gram16_checked

def box27823_15_gram4 : Tree 12 := .split 1 0x98b3 1 11 (77467396590255) box27823_15_gram5 box27823_15_gram14
private theorem box27823_15_gram4_checked : box27823_15_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram4_run box27823_15_gram4_left_eq box27823_15_gram4_right_eq box27823_15_gram5_checked box27823_15_gram14_checked

def box27823_15_gram2 : Tree 12 := .split 2 0x421021b5 3 11 (-127797540139662) box27823_15_gram3 box27823_15_gram4
private theorem box27823_15_gram2_checked : box27823_15_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram2_run box27823_15_gram2_left_eq box27823_15_gram2_right_eq box27823_15_gram3_checked box27823_15_gram4_checked

private def box27823_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram1_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_15_gram21_run0 : Option (Grid 12) := box27823_15_gram21_run0Rows.map Grid.ofRows
private theorem box27823_15_gram21_run0_eq : (box27823_15_gram1_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_15_gram21_run0 := by decide +kernel

private theorem box27823_15_gram21_run : box27823_15_gram1_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_15_gram21_run0 :=
  box27823_15_gram21_run0_eq

def box27823_15_gram21 : Tree 12 := .close 1 0x43b1
private theorem box27823_15_gram21_checked : box27823_15_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram21_run (by decide +kernel)

def box27823_15_gram1 : Tree 12 := .split 2 0xb753b253 1 11 (105555312960074) box27823_15_gram2 box27823_15_gram21
theorem box27823_15_gram1_checked : box27823_15_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram1_run box27823_15_gram1_left_eq box27823_15_gram1_right_eq box27823_15_gram2_checked box27823_15_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
