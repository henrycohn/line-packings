module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.Bounds

/-! # Gram checks for row 27823 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram0_left.bind (run row27823Orientation.signs 2 0x43b9b253))).map Grid.toRows)
private def box27823_6_gram1_run0 : Option (Grid 12) := box27823_6_gram1_run0Rows.map Grid.ofRows
private theorem box27823_6_gram1_run0_eq : (box27823_6_gram0_left.bind (run row27823Orientation.signs 2 0x43b9b253)) = box27823_6_gram1_run0 := by decide +kernel

private theorem box27823_6_gram1_run : box27823_6_gram0_left.bind (run row27823Orientation.signs 2 0x43b9b253) = box27823_6_gram1_run0 :=
  box27823_6_gram1_run0_eq

private def box27823_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram1_run0 0 0 1 11 (95605848221676) false).map Grid.toRows)
private def box27823_6_gram1_left : Option (Grid 12) := box27823_6_gram1_leftRows.map Grid.ofRows
private theorem box27823_6_gram1_left_eq : splitChild? row27823Orientation.signs box27823_6_gram1_run0 0 0 1 11 (95605848221676) false = box27823_6_gram1_left := by decide +kernel

private def box27823_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram1_run0 0 0 1 11 (95605848221676) true).map Grid.toRows)
private def box27823_6_gram1_right : Option (Grid 12) := box27823_6_gram1_rightRows.map Grid.ofRows
private theorem box27823_6_gram1_right_eq : splitChild? row27823Orientation.signs box27823_6_gram1_run0 0 0 1 11 (95605848221676) true = box27823_6_gram1_right := by decide +kernel

private theorem box27823_6_gram2_run : box27823_6_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_6_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_6_gram1_left

private def box27823_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram1_left 0 0 3 11 (-139908713319175) false).map Grid.toRows)
private def box27823_6_gram2_left : Option (Grid 12) := box27823_6_gram2_leftRows.map Grid.ofRows
private theorem box27823_6_gram2_left_eq : splitChild? row27823Orientation.signs box27823_6_gram1_left 0 0 3 11 (-139908713319175) false = box27823_6_gram2_left := by decide +kernel

private def box27823_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram1_left 0 0 3 11 (-139908713319175) true).map Grid.toRows)
private def box27823_6_gram2_right : Option (Grid 12) := box27823_6_gram2_rightRows.map Grid.ofRows
private theorem box27823_6_gram2_right_eq : splitChild? row27823Orientation.signs box27823_6_gram1_left 0 0 3 11 (-139908713319175) true = box27823_6_gram2_right := by decide +kernel

private def box27823_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b973b892b663b565b3b7839653b253925365b253b2b352421063b932b973b892b663b596858593b253925365b253b2403143b997b832b598b3b493b753b25343b1))).map Grid.toRows)
private def box27823_6_gram3_run0 : Option (Grid 12) := box27823_6_gram3_run0Rows.map Grid.ofRows
private theorem box27823_6_gram3_run0_eq : (box27823_6_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b973b892b663b565b3b7839653b253925365b253b2b352421063b932b973b892b663b596858593b253925365b253b2403143b997b832b598b3b493b753b25343b1)) = box27823_6_gram3_run0 := by decide +kernel

private def box27823_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram3_run0.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b9))).map Grid.toRows)
private def box27823_6_gram3_run32 : Option (Grid 12) := box27823_6_gram3_run32Rows.map Grid.ofRows
private theorem box27823_6_gram3_run32_eq : (box27823_6_gram3_run0.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b9)) = box27823_6_gram3_run32 := by decide +kernel

private def box27823_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram3_run32.bind (run row27823Orientation.signs 6 0xb42042a7a2b4b25353b2ba72))).map Grid.toRows)
private def box27823_6_gram3_run64 : Option (Grid 12) := box27823_6_gram3_run64Rows.map Grid.ofRows
private theorem box27823_6_gram3_run64_eq : (box27823_6_gram3_run32.bind (run row27823Orientation.signs 6 0xb42042a7a2b4b25353b2ba72)) = box27823_6_gram3_run64 := by decide +kernel

private theorem box27823_6_gram3_run : box27823_6_gram2_left.bind (run row27823Orientation.signs 70 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b973b892b663b565b3b7839653b253925365b253b2b352421063b932b973b892b663b596858593b253925365b253b2403143b997b832b598b3b493b753b25343b1) = box27823_6_gram3_run64 :=
  run_from_eq row27823Orientation.signs 32 38 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b973b892b663b565b3b7839653b253925365b253b2b352421063b932b973b892b663b596858593b253925365b253b2403143b997b832b598b3b493b753b25343b1 box27823_6_gram3_run0_eq (run_from_eq row27823Orientation.signs 32 6 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b9 box27823_6_gram3_run32_eq (box27823_6_gram3_run64_eq))

def box27823_6_gram3 : Tree 12 := .close 70 0xb42042a7a2b4b25353b2ba724231b490213032b942a792b6a26565b37493b083a573b07380739753b253925353b2b35263b932b973b8a38792b6b7839653b253925365b253b2b35263b932b973b892b663b565b3b7839653b253925365b253b2b352421063b932b973b892b663b596858593b253925365b253b2403143b997b832b598b3b493b753b25343b1
private theorem box27823_6_gram3_checked : box27823_6_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram3_run (by decide +kernel)

private theorem box27823_6_gram4_run : box27823_6_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_6_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_6_gram2_right

private def box27823_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram2_right 0 0 1 11 (62146646455257) false).map Grid.toRows)
private def box27823_6_gram4_left : Option (Grid 12) := box27823_6_gram4_leftRows.map Grid.ofRows
private theorem box27823_6_gram4_left_eq : splitChild? row27823Orientation.signs box27823_6_gram2_right 0 0 1 11 (62146646455257) false = box27823_6_gram4_left := by decide +kernel

private def box27823_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram2_right 0 0 1 11 (62146646455257) true).map Grid.toRows)
private def box27823_6_gram4_right : Option (Grid 12) := box27823_6_gram4_rightRows.map Grid.ofRows
private theorem box27823_6_gram4_right_eq : splitChild? row27823Orientation.signs box27823_6_gram2_right 0 0 1 11 (62146646455257) true = box27823_6_gram4_right := by decide +kernel

private def box27823_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5))).map Grid.toRows)
private def box27823_6_gram5_run0 : Option (Grid 12) := box27823_6_gram5_run0Rows.map Grid.ofRows
private theorem box27823_6_gram5_run0_eq : (box27823_6_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5)) = box27823_6_gram5_run0 := by decide +kernel

private theorem box27823_6_gram5_run : box27823_6_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5) = box27823_6_gram5_run0 :=
  box27823_6_gram5_run0_eq

private def box27823_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram5_run0 0 0 3 11 (-119934612446976) false).map Grid.toRows)
private def box27823_6_gram5_left : Option (Grid 12) := box27823_6_gram5_leftRows.map Grid.ofRows
private theorem box27823_6_gram5_left_eq : splitChild? row27823Orientation.signs box27823_6_gram5_run0 0 0 3 11 (-119934612446976) false = box27823_6_gram5_left := by decide +kernel

private def box27823_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram5_run0 0 0 3 11 (-119934612446976) true).map Grid.toRows)
private def box27823_6_gram5_right : Option (Grid 12) := box27823_6_gram5_rightRows.map Grid.ofRows
private theorem box27823_6_gram5_right_eq : splitChild? row27823Orientation.signs box27823_6_gram5_run0 0 0 3 11 (-119934612446976) true = box27823_6_gram5_right := by decide +kernel

private def box27823_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram5_left.bind (run row27823Orientation.signs 11 0x85939783b0838073403163b943b973b898b3b75343b1))).map Grid.toRows)
private def box27823_6_gram6_run0 : Option (Grid 12) := box27823_6_gram6_run0Rows.map Grid.ofRows
private theorem box27823_6_gram6_run0_eq : (box27823_6_gram5_left.bind (run row27823Orientation.signs 11 0x85939783b0838073403163b943b973b898b3b75343b1)) = box27823_6_gram6_run0 := by decide +kernel

private theorem box27823_6_gram6_run : box27823_6_gram5_left.bind (run row27823Orientation.signs 11 0x85939783b0838073403163b943b973b898b3b75343b1) = box27823_6_gram6_run0 :=
  box27823_6_gram6_run0_eq

private def box27823_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram6_run0 0 0 1 11 (45417045572047) false).map Grid.toRows)
private def box27823_6_gram6_left : Option (Grid 12) := box27823_6_gram6_leftRows.map Grid.ofRows
private theorem box27823_6_gram6_left_eq : splitChild? row27823Orientation.signs box27823_6_gram6_run0 0 0 1 11 (45417045572047) false = box27823_6_gram6_left := by decide +kernel

private def box27823_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram6_run0 0 0 1 11 (45417045572047) true).map Grid.toRows)
private def box27823_6_gram6_right : Option (Grid 12) := box27823_6_gram6_rightRows.map Grid.ofRows
private theorem box27823_6_gram6_right_eq : splitChild? row27823Orientation.signs box27823_6_gram6_run0 0 0 1 11 (45417045572047) true = box27823_6_gram6_right := by decide +kernel

private def box27823_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram6_left.bind (run row27823Orientation.signs 32 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276a19491b361b3763282b132b1ba81b2514251b0514031502121b07490321063b991b821b57095968581b3b493849376b265b284b143b152b150b1b251b051b031))).map Grid.toRows)
private def box27823_6_gram7_run0 : Option (Grid 12) := box27823_6_gram7_run0Rows.map Grid.ofRows
private theorem box27823_6_gram7_run0_eq : (box27823_6_gram6_left.bind (run row27823Orientation.signs 32 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276a19491b361b3763282b132b1ba81b2514251b0514031502121b07490321063b991b821b57095968581b3b493849376b265b284b143b152b150b1b251b051b031)) = box27823_6_gram7_run0 := by decide +kernel

private def box27823_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram7_run0.bind (run row27823Orientation.signs 29 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276))).map Grid.toRows)
private def box27823_6_gram7_run32 : Option (Grid 12) := box27823_6_gram7_run32Rows.map Grid.ofRows
private theorem box27823_6_gram7_run32_eq : (box27823_6_gram7_run0.bind (run row27823Orientation.signs 29 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276)) = box27823_6_gram7_run32 := by decide +kernel

private theorem box27823_6_gram7_run : box27823_6_gram6_left.bind (run row27823Orientation.signs 61 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276a19491b361b3763282b132b1ba81b2514251b0514031502121b07490321063b991b821b57095968581b3b493849376b265b284b143b152b150b1b251b051b031) = box27823_6_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 29 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276a19491b361b3763282b132b1ba81b2514251b0514031502121b07490321063b991b821b57095968581b3b493849376b265b284b143b152b150b1b251b051b031 box27823_6_gram7_run0_eq (box27823_6_gram7_run32_eq)

def box27823_6_gram7 : Tree 12 := .close 61 0x92a1a281a941a9319231a821a32121b03210a3b992b6a1b6b2a661b5a2b4a184819365b2a3729152ba4252b142b1b251923121b0b49042a7a276a19491b361b3763282b132b1ba81b2514251b0514031502121b07490321063b991b821b57095968581b3b493849376b265b284b143b152b150b1b251b051b031
private theorem box27823_6_gram7_checked : box27823_6_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram7_run (by decide +kernel)

private def box27823_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a98160b4a184a1866184b041403164a891b361b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_6_gram8_run0 : Option (Grid 12) := box27823_6_gram8_run0Rows.map Grid.ofRows
private theorem box27823_6_gram8_run0_eq : (box27823_6_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a98160b4a184a1866184b041403164a891b361b3b493849384b143b1ba81b031)) = box27823_6_gram8_run0 := by decide +kernel

private theorem box27823_6_gram8_run : box27823_6_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a98160b4a184a1866184b041403164a891b361b3b493849384b143b1ba81b031) = box27823_6_gram8_run0 :=
  box27823_6_gram8_run0_eq

def box27823_6_gram8 : Tree 12 := .close 19 0xa094a062a2b1a98160b4a184a1866184b041403164a891b361b3b493849384b143b1ba81b031
private theorem box27823_6_gram8_checked : box27823_6_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram8_run (by decide +kernel)

def box27823_6_gram6 : Tree 12 := .split 11 0x85939783b0838073403163b943b973b898b3b75343b1 1 11 (45417045572047) box27823_6_gram7 box27823_6_gram8
private theorem box27823_6_gram6_checked : box27823_6_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram6_run box27823_6_gram6_left_eq box27823_6_gram6_right_eq box27823_6_gram7_checked box27823_6_gram8_checked

private def box27823_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b391b898b381b3))).map Grid.toRows)
private def box27823_6_gram9_run0 : Option (Grid 12) := box27823_6_gram9_run0Rows.map Grid.ofRows
private theorem box27823_6_gram9_run0_eq : (box27823_6_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b391b898b381b3)) = box27823_6_gram9_run0 := by decide +kernel

private theorem box27823_6_gram9_run : box27823_6_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b391b898b381b3) = box27823_6_gram9_run0 :=
  box27823_6_gram9_run0_eq

private def box27823_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram9_run0 0 0 1 11 (45417045572047) false).map Grid.toRows)
private def box27823_6_gram9_left : Option (Grid 12) := box27823_6_gram9_leftRows.map Grid.ofRows
private theorem box27823_6_gram9_left_eq : splitChild? row27823Orientation.signs box27823_6_gram9_run0 0 0 1 11 (45417045572047) false = box27823_6_gram9_left := by decide +kernel

private def box27823_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram9_run0 0 0 1 11 (45417045572047) true).map Grid.toRows)
private def box27823_6_gram9_right : Option (Grid 12) := box27823_6_gram9_rightRows.map Grid.ofRows
private theorem box27823_6_gram9_right_eq : splitChild? row27823Orientation.signs box27823_6_gram9_run0 0 0 1 11 (45417045572047) true = box27823_6_gram9_right := by decide +kernel

private def box27823_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram9_left.bind (run row27823Orientation.signs 29 0xa1848193a182915284b182b1a281b251923121b0b4908490b21052103210a19491b321b38493908382b180b150b1b251b051b031502121b03210))).map Grid.toRows)
private def box27823_6_gram10_run0 : Option (Grid 12) := box27823_6_gram10_run0Rows.map Grid.ofRows
private theorem box27823_6_gram10_run0_eq : (box27823_6_gram9_left.bind (run row27823Orientation.signs 29 0xa1848193a182915284b182b1a281b251923121b0b4908490b21052103210a19491b321b38493908382b180b150b1b251b051b031502121b03210)) = box27823_6_gram10_run0 := by decide +kernel

private theorem box27823_6_gram10_run : box27823_6_gram9_left.bind (run row27823Orientation.signs 29 0xa1848193a182915284b182b1a281b251923121b0b4908490b21052103210a19491b321b38493908382b180b150b1b251b051b031502121b03210) = box27823_6_gram10_run0 :=
  box27823_6_gram10_run0_eq

def box27823_6_gram10 : Tree 12 := .close 29 0xa1848193a182915284b182b1a281b251923121b0b4908490b21052103210a19491b321b38493908382b180b150b1b251b051b031502121b03210
private theorem box27823_6_gram10_checked : box27823_6_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram10_run (by decide +kernel)

private def box27823_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram9_right.bind (run row27823Orientation.signs 20 0xa0949053a06253b1a2b160b1a981531061a861b5a18491b3849384b143b150b1ba81b031502121b0))).map Grid.toRows)
private def box27823_6_gram11_run0 : Option (Grid 12) := box27823_6_gram11_run0Rows.map Grid.ofRows
private theorem box27823_6_gram11_run0_eq : (box27823_6_gram9_right.bind (run row27823Orientation.signs 20 0xa0949053a06253b1a2b160b1a981531061a861b5a18491b3849384b143b150b1ba81b031502121b0)) = box27823_6_gram11_run0 := by decide +kernel

private theorem box27823_6_gram11_run : box27823_6_gram9_right.bind (run row27823Orientation.signs 20 0xa0949053a06253b1a2b160b1a981531061a861b5a18491b3849384b143b150b1ba81b031502121b0) = box27823_6_gram11_run0 :=
  box27823_6_gram11_run0_eq

def box27823_6_gram11 : Tree 12 := .close 20 0xa0949053a06253b1a2b160b1a981531061a861b5a18491b3849384b143b150b1ba81b031502121b0
private theorem box27823_6_gram11_checked : box27823_6_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram11_run (by decide +kernel)

def box27823_6_gram9 : Tree 12 := .split 10 0xb251b031b08380318193a19491b391b898b381b3 1 11 (45417045572047) box27823_6_gram10 box27823_6_gram11
private theorem box27823_6_gram9_checked : box27823_6_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram9_run box27823_6_gram9_left_eq box27823_6_gram9_right_eq box27823_6_gram10_checked box27823_6_gram11_checked

def box27823_6_gram5 : Tree 12 := .split 2 0x502121b5 3 11 (-119934612446976) box27823_6_gram6 box27823_6_gram9
private theorem box27823_6_gram5_checked : box27823_6_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram5_run box27823_6_gram5_left_eq box27823_6_gram5_right_eq box27823_6_gram6_checked box27823_6_gram9_checked

private def box27823_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram4_right.bind (run row27823Orientation.signs 6 0x9140b041403161b884b143b1))).map Grid.toRows)
private def box27823_6_gram12_run0 : Option (Grid 12) := box27823_6_gram12_run0Rows.map Grid.ofRows
private theorem box27823_6_gram12_run0_eq : (box27823_6_gram4_right.bind (run row27823Orientation.signs 6 0x9140b041403161b884b143b1)) = box27823_6_gram12_run0 := by decide +kernel

private theorem box27823_6_gram12_run : box27823_6_gram4_right.bind (run row27823Orientation.signs 6 0x9140b041403161b884b143b1) = box27823_6_gram12_run0 :=
  box27823_6_gram12_run0_eq

private def box27823_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram12_run0 0 0 3 11 (-119934612446976) false).map Grid.toRows)
private def box27823_6_gram12_left : Option (Grid 12) := box27823_6_gram12_leftRows.map Grid.ofRows
private theorem box27823_6_gram12_left_eq : splitChild? row27823Orientation.signs box27823_6_gram12_run0 0 0 3 11 (-119934612446976) false = box27823_6_gram12_left := by decide +kernel

private def box27823_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram12_run0 0 0 3 11 (-119934612446976) true).map Grid.toRows)
private def box27823_6_gram12_right : Option (Grid 12) := box27823_6_gram12_rightRows.map Grid.ofRows
private theorem box27823_6_gram12_right_eq : splitChild? row27823Orientation.signs box27823_6_gram12_run0 0 0 3 11 (-119934612446976) true = box27823_6_gram12_right := by decide +kernel

private def box27823_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram12_left.bind (run row27823Orientation.signs 22 0x312032a721a7a394a253a5b1a981a3413210a387ba84a184b4938493215043b973b871b598b391b3b75343b1))).map Grid.toRows)
private def box27823_6_gram13_run0 : Option (Grid 12) := box27823_6_gram13_run0Rows.map Grid.ofRows
private theorem box27823_6_gram13_run0_eq : (box27823_6_gram12_left.bind (run row27823Orientation.signs 22 0x312032a721a7a394a253a5b1a981a3413210a387ba84a184b4938493215043b973b871b598b391b3b75343b1)) = box27823_6_gram13_run0 := by decide +kernel

private theorem box27823_6_gram13_run : box27823_6_gram12_left.bind (run row27823Orientation.signs 22 0x312032a721a7a394a253a5b1a981a3413210a387ba84a184b4938493215043b973b871b598b391b3b75343b1) = box27823_6_gram13_run0 :=
  box27823_6_gram13_run0_eq

def box27823_6_gram13 : Tree 12 := .close 22 0x312032a721a7a394a253a5b1a981a3413210a387ba84a184b4938493215043b973b871b598b391b3b75343b1
private theorem box27823_6_gram13_checked : box27823_6_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram13_run (by decide +kernel)

private def box27823_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3))).map Grid.toRows)
private def box27823_6_gram14_run0 : Option (Grid 12) := box27823_6_gram14_run0Rows.map Grid.ofRows
private theorem box27823_6_gram14_run0_eq : (box27823_6_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3)) = box27823_6_gram14_run0 := by decide +kernel

private theorem box27823_6_gram14_run : box27823_6_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3) = box27823_6_gram14_run0 :=
  box27823_6_gram14_run0_eq

private def box27823_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram14_run0 0 0 1 11 (78876247338466) false).map Grid.toRows)
private def box27823_6_gram14_left : Option (Grid 12) := box27823_6_gram14_leftRows.map Grid.ofRows
private theorem box27823_6_gram14_left_eq : splitChild? row27823Orientation.signs box27823_6_gram14_run0 0 0 1 11 (78876247338466) false = box27823_6_gram14_left := by decide +kernel

private def box27823_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram14_run0 0 0 1 11 (78876247338466) true).map Grid.toRows)
private def box27823_6_gram14_right : Option (Grid 12) := box27823_6_gram14_rightRows.map Grid.ofRows
private theorem box27823_6_gram14_right_eq : splitChild? row27823Orientation.signs box27823_6_gram14_run0 0 0 1 11 (78876247338466) true = box27823_6_gram14_right := by decide +kernel

private def box27823_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram14_left.bind (run row27823Orientation.signs 7 0xa2b1ba81a98161a821b5a18481b3))).map Grid.toRows)
private def box27823_6_gram15_run0 : Option (Grid 12) := box27823_6_gram15_run0Rows.map Grid.ofRows
private theorem box27823_6_gram15_run0_eq : (box27823_6_gram14_left.bind (run row27823Orientation.signs 7 0xa2b1ba81a98161a821b5a18481b3)) = box27823_6_gram15_run0 := by decide +kernel

private theorem box27823_6_gram15_run : box27823_6_gram14_left.bind (run row27823Orientation.signs 7 0xa2b1ba81a98161a821b5a18481b3) = box27823_6_gram15_run0 :=
  box27823_6_gram15_run0_eq

private def box27823_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram15_run0 0 0 3 11 (-109947562010876) false).map Grid.toRows)
private def box27823_6_gram15_left : Option (Grid 12) := box27823_6_gram15_leftRows.map Grid.ofRows
private theorem box27823_6_gram15_left_eq : splitChild? row27823Orientation.signs box27823_6_gram15_run0 0 0 3 11 (-109947562010876) false = box27823_6_gram15_left := by decide +kernel

private def box27823_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram15_run0 0 0 3 11 (-109947562010876) true).map Grid.toRows)
private def box27823_6_gram15_right : Option (Grid 12) := box27823_6_gram15_rightRows.map Grid.ofRows
private theorem box27823_6_gram15_right_eq : splitChild? row27823Orientation.signs box27823_6_gram15_run0 0 0 3 11 (-109947562010876) true = box27823_6_gram15_right := by decide +kernel

private def box27823_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram15_left.bind (run row27823Orientation.signs 16 0xa062a2b0ba1060b4a094a18481b3b49384939083b253a06243b180b160b1b031))).map Grid.toRows)
private def box27823_6_gram16_run0 : Option (Grid 12) := box27823_6_gram16_run0Rows.map Grid.ofRows
private theorem box27823_6_gram16_run0_eq : (box27823_6_gram15_left.bind (run row27823Orientation.signs 16 0xa062a2b0ba1060b4a094a18481b3b49384939083b253a06243b180b160b1b031)) = box27823_6_gram16_run0 := by decide +kernel

private theorem box27823_6_gram16_run : box27823_6_gram15_left.bind (run row27823Orientation.signs 16 0xa062a2b0ba1060b4a094a18481b3b49384939083b253a06243b180b160b1b031) = box27823_6_gram16_run0 :=
  box27823_6_gram16_run0_eq

def box27823_6_gram16 : Tree 12 := .close 16 0xa062a2b0ba1060b4a094a18481b3b49384939083b253a06243b180b160b1b031
private theorem box27823_6_gram16_checked : box27823_6_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram16_run (by decide +kernel)

private def box27823_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram15_right.bind (run row27823Orientation.signs 6 0x913090a491b3a06260b1b031))).map Grid.toRows)
private def box27823_6_gram17_run0 : Option (Grid 12) := box27823_6_gram17_run0Rows.map Grid.ofRows
private theorem box27823_6_gram17_run0_eq : (box27823_6_gram15_right.bind (run row27823Orientation.signs 6 0x913090a491b3a06260b1b031)) = box27823_6_gram17_run0 := by decide +kernel

private theorem box27823_6_gram17_run : box27823_6_gram15_right.bind (run row27823Orientation.signs 6 0x913090a491b3a06260b1b031) = box27823_6_gram17_run0 :=
  box27823_6_gram17_run0_eq

def box27823_6_gram17 : Tree 12 := .close 6 0x913090a491b3a06260b1b031
private theorem box27823_6_gram17_checked : box27823_6_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram17_run (by decide +kernel)

def box27823_6_gram15 : Tree 12 := .split 7 0xa2b1ba81a98161a821b5a18481b3 3 11 (-109947562010876) box27823_6_gram16 box27823_6_gram17
private theorem box27823_6_gram15_checked : box27823_6_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram15_run box27823_6_gram15_left_eq box27823_6_gram15_right_eq box27823_6_gram16_checked box27823_6_gram17_checked

private def box27823_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram14_right.bind (run row27823Orientation.signs 22 0x94a0a94090a4a0949083a062a2b18091a9814031215060b4a18491b3b493849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_6_gram18_run0 : Option (Grid 12) := box27823_6_gram18_run0Rows.map Grid.ofRows
private theorem box27823_6_gram18_run0_eq : (box27823_6_gram14_right.bind (run row27823Orientation.signs 22 0x94a0a94090a4a0949083a062a2b18091a9814031215060b4a18491b3b493849384b143b150b1ba81b041b031)) = box27823_6_gram18_run0 := by decide +kernel

private theorem box27823_6_gram18_run : box27823_6_gram14_right.bind (run row27823Orientation.signs 22 0x94a0a94090a4a0949083a062a2b18091a9814031215060b4a18491b3b493849384b143b150b1ba81b041b031) = box27823_6_gram18_run0 :=
  box27823_6_gram18_run0_eq

def box27823_6_gram18 : Tree 12 := .close 22 0x94a0a94090a4a0949083a062a2b18091a9814031215060b4a18491b3b493849384b143b150b1ba81b041b031
private theorem box27823_6_gram18_checked : box27823_6_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram18_run (by decide +kernel)

def box27823_6_gram14 : Tree 12 := .split 6 0xa186618464a8849398b391b3 1 11 (78876247338466) box27823_6_gram15 box27823_6_gram18
private theorem box27823_6_gram14_checked : box27823_6_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram14_run box27823_6_gram14_left_eq box27823_6_gram14_right_eq box27823_6_gram15_checked box27823_6_gram18_checked

def box27823_6_gram12 : Tree 12 := .split 6 0x9140b041403161b884b143b1 3 11 (-119934612446976) box27823_6_gram13 box27823_6_gram14
private theorem box27823_6_gram12_checked : box27823_6_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram12_run box27823_6_gram12_left_eq box27823_6_gram12_right_eq box27823_6_gram13_checked box27823_6_gram14_checked

def box27823_6_gram4 : Tree 12 := .split 0 0x0 1 11 (62146646455257) box27823_6_gram5 box27823_6_gram12
private theorem box27823_6_gram4_checked : box27823_6_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram4_run box27823_6_gram4_left_eq box27823_6_gram4_right_eq box27823_6_gram5_checked box27823_6_gram12_checked

def box27823_6_gram2 : Tree 12 := .split 0 0x0 3 11 (-139908713319175) box27823_6_gram3 box27823_6_gram4
private theorem box27823_6_gram2_checked : box27823_6_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram2_run box27823_6_gram2_left_eq box27823_6_gram2_right_eq box27823_6_gram3_checked box27823_6_gram4_checked

private def box27823_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2b060b4a094a062a981a281b031215060b4b184a18498b391b3b493849398b19140b31098b384b150b1b041b0314031b310a1b864a8b184b493849398b184b143b1ba81b041b031))).map Grid.toRows)
private def box27823_6_gram19_run0 : Option (Grid 12) := box27823_6_gram19_run0Rows.map Grid.ofRows
private theorem box27823_6_gram19_run0_eq : (box27823_6_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2b060b4a094a062a981a281b031215060b4b184a18498b391b3b493849398b19140b31098b384b150b1b041b0314031b310a1b864a8b184b493849398b184b143b1ba81b041b031)) = box27823_6_gram19_run0 := by decide +kernel

private def box27823_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram19_run0.bind (run row27823Orientation.signs 5 0xa062a2b060b4a094a062))).map Grid.toRows)
private def box27823_6_gram19_run32 : Option (Grid 12) := box27823_6_gram19_run32Rows.map Grid.ofRows
private theorem box27823_6_gram19_run32_eq : (box27823_6_gram19_run0.bind (run row27823Orientation.signs 5 0xa062a2b060b4a094a062)) = box27823_6_gram19_run32 := by decide +kernel

private theorem box27823_6_gram19_run : box27823_6_gram1_right.bind (run row27823Orientation.signs 37 0xa062a2b060b4a094a062a981a281b031215060b4b184a18498b391b3b493849398b19140b31098b384b150b1b041b0314031b310a1b864a8b184b493849398b184b143b1ba81b041b031) = box27823_6_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0xa062a2b060b4a094a062a981a281b031215060b4b184a18498b391b3b493849398b19140b31098b384b150b1b041b0314031b310a1b864a8b184b493849398b184b143b1ba81b041b031 box27823_6_gram19_run0_eq (box27823_6_gram19_run32_eq)

def box27823_6_gram19 : Tree 12 := .close 37 0xa062a2b060b4a094a062a981a281b031215060b4b184a18498b391b3b493849398b19140b31098b384b150b1b041b0314031b310a1b864a8b184b493849398b184b143b1ba81b041b031
private theorem box27823_6_gram19_checked : box27823_6_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram19_run (by decide +kernel)

def box27823_6_gram1 : Tree 12 := .split 2 0x43b9b253 1 11 (95605848221676) box27823_6_gram2 box27823_6_gram19
theorem box27823_6_gram1_checked : box27823_6_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram1_run box27823_6_gram1_left_eq box27823_6_gram1_right_eq box27823_6_gram2_checked box27823_6_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
