module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.Bounds

/-! # Gram checks for row 27823 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram0_left.bind (run row27823Orientation.signs 3 0x43b9b183b253))).map Grid.toRows)
private def box27823_5_gram1_run0 : Option (Grid 12) := box27823_5_gram1_run0Rows.map Grid.ofRows
private theorem box27823_5_gram1_run0_eq : (box27823_5_gram0_left.bind (run row27823Orientation.signs 3 0x43b9b183b253)) = box27823_5_gram1_run0 := by decide +kernel

private theorem box27823_5_gram1_run : box27823_5_gram0_left.bind (run row27823Orientation.signs 3 0x43b9b183b253) = box27823_5_gram1_run0 :=
  box27823_5_gram1_run0_eq

private def box27823_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram1_run0 0 0 1 11 (94437239081259) false).map Grid.toRows)
private def box27823_5_gram1_left : Option (Grid 12) := box27823_5_gram1_leftRows.map Grid.ofRows
private theorem box27823_5_gram1_left_eq : splitChild? row27823Orientation.signs box27823_5_gram1_run0 0 0 1 11 (94437239081259) false = box27823_5_gram1_left := by decide +kernel

private def box27823_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram1_run0 0 0 1 11 (94437239081259) true).map Grid.toRows)
private def box27823_5_gram1_right : Option (Grid 12) := box27823_5_gram1_rightRows.map Grid.ofRows
private theorem box27823_5_gram1_right_eq : splitChild? row27823Orientation.signs box27823_5_gram1_run0 0 0 1 11 (94437239081259) true = box27823_5_gram1_right := by decide +kernel

private theorem box27823_5_gram2_run : box27823_5_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram1_left

private def box27823_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram1_left 0 0 3 11 (-141015041452780) false).map Grid.toRows)
private def box27823_5_gram2_left : Option (Grid 12) := box27823_5_gram2_leftRows.map Grid.ofRows
private theorem box27823_5_gram2_left_eq : splitChild? row27823Orientation.signs box27823_5_gram1_left 0 0 3 11 (-141015041452780) false = box27823_5_gram2_left := by decide +kernel

private def box27823_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram1_left 0 0 3 11 (-141015041452780) true).map Grid.toRows)
private def box27823_5_gram2_right : Option (Grid 12) := box27823_5_gram2_rightRows.map Grid.ofRows
private theorem box27823_5_gram2_right_eq : splitChild? row27823Orientation.signs box27823_5_gram1_left 0 0 3 11 (-141015041452780) true = box27823_5_gram2_right := by decide +kernel

private def box27823_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram2_left.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253925385b265b253b2b341b4909140213063b932b973b8659892b663b596858593b783b073b253925365b253b2b041403143b973b832b598b3b493b753b25343b1))).map Grid.toRows)
private def box27823_5_gram3_run0 : Option (Grid 12) := box27823_5_gram3_run0Rows.map Grid.ofRows
private theorem box27823_5_gram3_run0_eq : (box27823_5_gram2_left.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253925385b265b253b2b341b4909140213063b932b973b8659892b663b596858593b783b073b253925365b253b2b041403143b973b832b598b3b493b753b25343b1)) = box27823_5_gram3_run0 := by decide +kernel

private def box27823_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram3_run0.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253))).map Grid.toRows)
private def box27823_5_gram3_run32 : Option (Grid 12) := box27823_5_gram3_run32Rows.map Grid.ofRows
private theorem box27823_5_gram3_run32_eq : (box27823_5_gram3_run0.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253)) = box27823_5_gram3_run32 := by decide +kernel

private def box27823_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram3_run32.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253))).map Grid.toRows)
private def box27823_5_gram3_run64 : Option (Grid 12) := box27823_5_gram3_run64Rows.map Grid.ofRows
private theorem box27823_5_gram3_run64_eq : (box27823_5_gram3_run32.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253)) = box27823_5_gram3_run64 := by decide +kernel

private def box27823_5_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram3_run64.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b6))).map Grid.toRows)
private def box27823_5_gram3_run96 : Option (Grid 12) := box27823_5_gram3_run96Rows.map Grid.ofRows
private theorem box27823_5_gram3_run96_eq : (box27823_5_gram3_run64.bind (run row27823Orientation.signs 32 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b6)) = box27823_5_gram3_run96 := by decide +kernel

private def box27823_5_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram3_run96.bind (run row27823Orientation.signs 6 0x403232414231403143212130))).map Grid.toRows)
private def box27823_5_gram3_run128 : Option (Grid 12) := box27823_5_gram3_run128Rows.map Grid.ofRows
private theorem box27823_5_gram3_run128_eq : (box27823_5_gram3_run96.bind (run row27823Orientation.signs 6 0x403232414231403143212130)) = box27823_5_gram3_run128 := by decide +kernel

private theorem box27823_5_gram3_run : box27823_5_gram2_left.bind (run row27823Orientation.signs 134 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253925385b265b253b2b341b4909140213063b932b973b8659892b663b596858593b783b073b253925365b253b2b041403143b973b832b598b3b493b753b25343b1) = box27823_5_gram3_run128 :=
  run_from_eq row27823Orientation.signs 32 102 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253925385b265b253b2b341b4909140213063b932b973b8659892b663b596858593b783b073b253925365b253b2b041403143b973b832b598b3b493b753b25343b1 box27823_5_gram3_run0_eq (run_from_eq row27823Orientation.signs 32 70 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253 box27823_5_gram3_run32_eq (run_from_eq row27823Orientation.signs 32 38 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253 box27823_5_gram3_run64_eq (run_from_eq row27823Orientation.signs 32 6 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b6 box27823_5_gram3_run96_eq (box27823_5_gram3_run128_eq))))

def box27823_5_gram3 : Tree 12 := .close 134 0x403232414231403143212130321032b942a792b6a27674939753b253925353b2b35276322130321063b932b973b892b676b5b78352739653b253925365b253b2b352213063b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b552739653b253925365b253b2b35263b932b973b892b663b565b3b78352739653b253925365b253b2b35263b932b973b892b663b59653b2539253425365b253b243b1b3414231b490421063b932b9659892b663b598b3b193b7839783b0739653b253925385b265b253b2b341b4909140213063b932b973b8659892b663b596858593b783b073b253925365b253b2b041403143b973b832b598b3b493b753b25343b1
private theorem box27823_5_gram3_checked : box27823_5_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram3_run (by decide +kernel)

private theorem box27823_5_gram4_run : box27823_5_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram2_right

private def box27823_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram2_right 0 0 1 11 (60562250223423) false).map Grid.toRows)
private def box27823_5_gram4_left : Option (Grid 12) := box27823_5_gram4_leftRows.map Grid.ofRows
private theorem box27823_5_gram4_left_eq : splitChild? row27823Orientation.signs box27823_5_gram2_right 0 0 1 11 (60562250223423) false = box27823_5_gram4_left := by decide +kernel

private def box27823_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram2_right 0 0 1 11 (60562250223423) true).map Grid.toRows)
private def box27823_5_gram4_right : Option (Grid 12) := box27823_5_gram4_rightRows.map Grid.ofRows
private theorem box27823_5_gram4_right_eq : splitChild? row27823Orientation.signs box27823_5_gram2_right 0 0 1 11 (60562250223423) true = box27823_5_gram4_right := by decide +kernel

private def box27823_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5))).map Grid.toRows)
private def box27823_5_gram5_run0 : Option (Grid 12) := box27823_5_gram5_run0Rows.map Grid.ofRows
private theorem box27823_5_gram5_run0_eq : (box27823_5_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5)) = box27823_5_gram5_run0 := by decide +kernel

private theorem box27823_5_gram5_run : box27823_5_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5) = box27823_5_gram5_run0 :=
  box27823_5_gram5_run0_eq

private def box27823_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram5_run0 0 0 3 11 (-120676460250265) false).map Grid.toRows)
private def box27823_5_gram5_left : Option (Grid 12) := box27823_5_gram5_leftRows.map Grid.ofRows
private theorem box27823_5_gram5_left_eq : splitChild? row27823Orientation.signs box27823_5_gram5_run0 0 0 3 11 (-120676460250265) false = box27823_5_gram5_left := by decide +kernel

private def box27823_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram5_run0 0 0 3 11 (-120676460250265) true).map Grid.toRows)
private def box27823_5_gram5_right : Option (Grid 12) := box27823_5_gram5_rightRows.map Grid.ofRows
private theorem box27823_5_gram5_right_eq : splitChild? row27823Orientation.signs box27823_5_gram5_run0 0 0 3 11 (-120676460250265) true = box27823_5_gram5_right := by decide +kernel

private def box27823_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram5_left.bind (run row27823Orientation.signs 13 0x4251549085939783b08380739753403143b973b898b3b75343b1))).map Grid.toRows)
private def box27823_5_gram6_run0 : Option (Grid 12) := box27823_5_gram6_run0Rows.map Grid.ofRows
private theorem box27823_5_gram6_run0_eq : (box27823_5_gram5_left.bind (run row27823Orientation.signs 13 0x4251549085939783b08380739753403143b973b898b3b75343b1)) = box27823_5_gram6_run0 := by decide +kernel

private theorem box27823_5_gram6_run : box27823_5_gram5_left.bind (run row27823Orientation.signs 13 0x4251549085939783b08380739753403143b973b898b3b75343b1) = box27823_5_gram6_run0 :=
  box27823_5_gram6_run0_eq

private def box27823_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram6_run0 0 0 1 11 (43624755794505) false).map Grid.toRows)
private def box27823_5_gram6_left : Option (Grid 12) := box27823_5_gram6_leftRows.map Grid.ofRows
private theorem box27823_5_gram6_left_eq : splitChild? row27823Orientation.signs box27823_5_gram6_run0 0 0 1 11 (43624755794505) false = box27823_5_gram6_left := by decide +kernel

private def box27823_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram6_run0 0 0 1 11 (43624755794505) true).map Grid.toRows)
private def box27823_5_gram6_right : Option (Grid 12) := box27823_5_gram6_rightRows.map Grid.ofRows
private theorem box27823_5_gram6_right_eq : splitChild? row27823Orientation.signs box27823_5_gram6_run0 0 0 1 11 (43624755794505) true = box27823_5_gram6_right := by decide +kernel

private def box27823_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram6_left.bind (run row27823Orientation.signs 32 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1b2519231b42121b0b49042a7a27691b3763242b132b1ba81b251b051502121b0b4907490321063b991b821b57095968581b3b49376b265b250b1b251b051b031))).map Grid.toRows)
private def box27823_5_gram7_run0 : Option (Grid 12) := box27823_5_gram7_run0Rows.map Grid.ofRows
private theorem box27823_5_gram7_run0_eq : (box27823_5_gram6_left.bind (run row27823Orientation.signs 32 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1b2519231b42121b0b49042a7a27691b3763242b132b1ba81b251b051502121b0b4907490321063b991b821b57095968581b3b49376b265b250b1b251b051b031)) = box27823_5_gram7_run0 := by decide +kernel

private def box27823_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram7_run0.bind (run row27823Orientation.signs 16 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1))).map Grid.toRows)
private def box27823_5_gram7_run32 : Option (Grid 12) := box27823_5_gram7_run32Rows.map Grid.ofRows
private theorem box27823_5_gram7_run32_eq : (box27823_5_gram7_run0.bind (run row27823Orientation.signs 16 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1)) = box27823_5_gram7_run32 := by decide +kernel

private theorem box27823_5_gram7_run : box27823_5_gram6_left.bind (run row27823Orientation.signs 48 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1b2519231b42121b0b49042a7a27691b3763242b132b1ba81b251b051502121b0b4907490321063b991b821b57095968581b3b49376b265b250b1b251b051b031) = box27823_5_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 16 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1b2519231b42121b0b49042a7a27691b3763242b132b1ba81b251b051502121b0b4907490321063b991b821b57095968581b3b49376b265b250b1b251b051b031 box27823_5_gram7_run0_eq (box27823_5_gram7_run32_eq)

def box27823_5_gram7 : Tree 12 := .close 48 0x321032b921a8a2b692b6b2a6a2b482a4a18484938193ba4284b143b182b142b1b2519231b42121b0b49042a7a27691b3763242b132b1ba81b251b051502121b0b4907490321063b991b821b57095968581b3b49376b265b250b1b251b051b031
private theorem box27823_5_gram7_checked : box27823_5_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram7_run (by decide +kernel)

private def box27823_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram6_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031))).map Grid.toRows)
private def box27823_5_gram8_run0 : Option (Grid 12) := box27823_5_gram8_run0Rows.map Grid.ofRows
private theorem box27823_5_gram8_run0_eq : (box27823_5_gram6_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031)) = box27823_5_gram8_run0 := by decide +kernel

private theorem box27823_5_gram8_run : box27823_5_gram6_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031) = box27823_5_gram8_run0 :=
  box27823_5_gram8_run0_eq

def box27823_5_gram8 : Tree 12 := .close 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031
private theorem box27823_5_gram8_checked : box27823_5_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram8_run (by decide +kernel)

def box27823_5_gram6 : Tree 12 := .split 13 0x4251549085939783b08380739753403143b973b898b3b75343b1 1 11 (43624755794505) box27823_5_gram7 box27823_5_gram8
private theorem box27823_5_gram6_checked : box27823_5_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram6_run box27823_5_gram6_left_eq box27823_5_gram6_right_eq box27823_5_gram7_checked box27823_5_gram8_checked

private def box27823_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram5_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3))).map Grid.toRows)
private def box27823_5_gram9_run0 : Option (Grid 12) := box27823_5_gram9_run0Rows.map Grid.ofRows
private theorem box27823_5_gram9_run0_eq : (box27823_5_gram5_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3)) = box27823_5_gram9_run0 := by decide +kernel

private theorem box27823_5_gram9_run : box27823_5_gram5_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3) = box27823_5_gram9_run0 :=
  box27823_5_gram9_run0_eq

private def box27823_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram9_run0 0 0 1 11 (43624755794505) false).map Grid.toRows)
private def box27823_5_gram9_left : Option (Grid 12) := box27823_5_gram9_leftRows.map Grid.ofRows
private theorem box27823_5_gram9_left_eq : splitChild? row27823Orientation.signs box27823_5_gram9_run0 0 0 1 11 (43624755794505) false = box27823_5_gram9_left := by decide +kernel

private def box27823_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram9_run0 0 0 1 11 (43624755794505) true).map Grid.toRows)
private def box27823_5_gram9_right : Option (Grid 12) := box27823_5_gram9_rightRows.map Grid.ofRows
private theorem box27823_5_gram9_right_eq : splitChild? row27823Orientation.signs box27823_5_gram9_run0 0 0 1 11 (43624755794505) true = box27823_5_gram9_right := by decide +kernel

private def box27823_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram9_left.bind (run row27823Orientation.signs 22 0xa1848193a182915284b182b1a281b251923121b0b4908490b210321091b321b38493908380b1b251b051b031))).map Grid.toRows)
private def box27823_5_gram10_run0 : Option (Grid 12) := box27823_5_gram10_run0Rows.map Grid.ofRows
private theorem box27823_5_gram10_run0_eq : (box27823_5_gram9_left.bind (run row27823Orientation.signs 22 0xa1848193a182915284b182b1a281b251923121b0b4908490b210321091b321b38493908380b1b251b051b031)) = box27823_5_gram10_run0 := by decide +kernel

private theorem box27823_5_gram10_run : box27823_5_gram9_left.bind (run row27823Orientation.signs 22 0xa1848193a182915284b182b1a281b251923121b0b4908490b210321091b321b38493908380b1b251b051b031) = box27823_5_gram10_run0 :=
  box27823_5_gram10_run0_eq

def box27823_5_gram10 : Tree 12 := .close 22 0xa1848193a182915284b182b1a281b251923121b0b4908490b210321091b321b38493908380b1b251b051b031
private theorem box27823_5_gram10_checked : box27823_5_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram10_run (by decide +kernel)

private def box27823_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram9_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031))).map Grid.toRows)
private def box27823_5_gram11_run0 : Option (Grid 12) := box27823_5_gram11_run0Rows.map Grid.ofRows
private theorem box27823_5_gram11_run0_eq : (box27823_5_gram9_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031)) = box27823_5_gram11_run0 := by decide +kernel

private theorem box27823_5_gram11_run : box27823_5_gram9_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031) = box27823_5_gram11_run0 :=
  box27823_5_gram11_run0_eq

def box27823_5_gram11 : Tree 12 := .close 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031
private theorem box27823_5_gram11_checked : box27823_5_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram11_run (by decide +kernel)

def box27823_5_gram9 : Tree 12 := .split 7 0xb08380318193a19491b391b898b3 1 11 (43624755794505) box27823_5_gram10 box27823_5_gram11
private theorem box27823_5_gram9_checked : box27823_5_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram9_run box27823_5_gram9_left_eq box27823_5_gram9_right_eq box27823_5_gram10_checked box27823_5_gram11_checked

def box27823_5_gram5 : Tree 12 := .split 3 0x5021321021b5 3 11 (-120676460250265) box27823_5_gram6 box27823_5_gram9
private theorem box27823_5_gram5_checked : box27823_5_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram5_run box27823_5_gram5_left_eq box27823_5_gram5_right_eq box27823_5_gram6_checked box27823_5_gram9_checked

private def box27823_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1))).map Grid.toRows)
private def box27823_5_gram12_run0 : Option (Grid 12) := box27823_5_gram12_run0Rows.map Grid.ofRows
private theorem box27823_5_gram12_run0_eq : (box27823_5_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1)) = box27823_5_gram12_run0 := by decide +kernel

private theorem box27823_5_gram12_run : box27823_5_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1) = box27823_5_gram12_run0 :=
  box27823_5_gram12_run0_eq

private def box27823_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram12_run0 0 0 3 11 (-120676460250265) false).map Grid.toRows)
private def box27823_5_gram12_left : Option (Grid 12) := box27823_5_gram12_leftRows.map Grid.ofRows
private theorem box27823_5_gram12_left_eq : splitChild? row27823Orientation.signs box27823_5_gram12_run0 0 0 3 11 (-120676460250265) false = box27823_5_gram12_left := by decide +kernel

private def box27823_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram12_run0 0 0 3 11 (-120676460250265) true).map Grid.toRows)
private def box27823_5_gram12_right : Option (Grid 12) := box27823_5_gram12_rightRows.map Grid.ofRows
private theorem box27823_5_gram12_right_eq : splitChild? row27823Orientation.signs box27823_5_gram12_run0 0 0 3 11 (-120676460250265) true = box27823_5_gram12_right := by decide +kernel

private def box27823_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a3413210a387a184849343b973b898b391b3b75343b1))).map Grid.toRows)
private def box27823_5_gram13_run0 : Option (Grid 12) := box27823_5_gram13_run0Rows.map Grid.ofRows
private theorem box27823_5_gram13_run0_eq : (box27823_5_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a3413210a387a184849343b973b898b391b3b75343b1)) = box27823_5_gram13_run0 := by decide +kernel

private theorem box27823_5_gram13_run : box27823_5_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a3413210a387a184849343b973b898b391b3b75343b1) = box27823_5_gram13_run0 :=
  box27823_5_gram13_run0_eq

def box27823_5_gram13 : Tree 12 := .close 17 0x312032a7a394a253a5b1a981a3413210a387a184849343b973b898b391b3b75343b1
private theorem box27823_5_gram13_checked : box27823_5_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram13_run (by decide +kernel)

private def box27823_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram12_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3))).map Grid.toRows)
private def box27823_5_gram14_run0 : Option (Grid 12) := box27823_5_gram14_run0Rows.map Grid.ofRows
private theorem box27823_5_gram14_run0_eq : (box27823_5_gram12_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3)) = box27823_5_gram14_run0 := by decide +kernel

private theorem box27823_5_gram14_run : box27823_5_gram12_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3) = box27823_5_gram14_run0 :=
  box27823_5_gram14_run0_eq

private def box27823_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram14_run0 0 0 1 11 (77499744652341) false).map Grid.toRows)
private def box27823_5_gram14_left : Option (Grid 12) := box27823_5_gram14_leftRows.map Grid.ofRows
private theorem box27823_5_gram14_left_eq : splitChild? row27823Orientation.signs box27823_5_gram14_run0 0 0 1 11 (77499744652341) false = box27823_5_gram14_left := by decide +kernel

private def box27823_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram14_run0 0 0 1 11 (77499744652341) true).map Grid.toRows)
private def box27823_5_gram14_right : Option (Grid 12) := box27823_5_gram14_rightRows.map Grid.ofRows
private theorem box27823_5_gram14_right_eq : splitChild? row27823Orientation.signs box27823_5_gram14_run0 0 0 1 11 (77499744652341) true = box27823_5_gram14_right := by decide +kernel

private def box27823_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram14_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031))).map Grid.toRows)
private def box27823_5_gram15_run0 : Option (Grid 12) := box27823_5_gram15_run0Rows.map Grid.ofRows
private theorem box27823_5_gram15_run0_eq : (box27823_5_gram14_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031)) = box27823_5_gram15_run0 := by decide +kernel

private theorem box27823_5_gram15_run : box27823_5_gram14_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031) = box27823_5_gram15_run0 :=
  box27823_5_gram15_run0_eq

def box27823_5_gram15 : Tree 12 := .close 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031
private theorem box27823_5_gram15_checked : box27823_5_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram15_run (by decide +kernel)

private def box27823_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram14_right.bind (run row27823Orientation.signs 17 0x9140913090a4a062a2b1a981215060b4a184b493849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_5_gram16_run0 : Option (Grid 12) := box27823_5_gram16_run0Rows.map Grid.ofRows
private theorem box27823_5_gram16_run0_eq : (box27823_5_gram14_right.bind (run row27823Orientation.signs 17 0x9140913090a4a062a2b1a981215060b4a184b493849384b143b150b1ba81b041b031)) = box27823_5_gram16_run0 := by decide +kernel

private theorem box27823_5_gram16_run : box27823_5_gram14_right.bind (run row27823Orientation.signs 17 0x9140913090a4a062a2b1a981215060b4a184b493849384b143b150b1ba81b041b031) = box27823_5_gram16_run0 :=
  box27823_5_gram16_run0_eq

def box27823_5_gram16 : Tree 12 := .close 17 0x9140913090a4a062a2b1a981215060b4a184b493849384b143b150b1ba81b041b031
private theorem box27823_5_gram16_checked : box27823_5_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram16_run (by decide +kernel)

def box27823_5_gram14 : Tree 12 := .split 11 0xa094a981a04161a8a184a186618464a8849398b391b3 1 11 (77499744652341) box27823_5_gram15 box27823_5_gram16
private theorem box27823_5_gram14_checked : box27823_5_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram14_run box27823_5_gram14_left_eq box27823_5_gram14_right_eq box27823_5_gram15_checked box27823_5_gram16_checked

def box27823_5_gram12 : Tree 12 := .split 5 0xb041403161b884b143b1 3 11 (-120676460250265) box27823_5_gram13 box27823_5_gram14
private theorem box27823_5_gram12_checked : box27823_5_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram12_run box27823_5_gram12_left_eq box27823_5_gram12_right_eq box27823_5_gram13_checked box27823_5_gram14_checked

def box27823_5_gram4 : Tree 12 := .split 0 0x0 1 11 (60562250223423) box27823_5_gram5 box27823_5_gram12
private theorem box27823_5_gram4_checked : box27823_5_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram4_run box27823_5_gram4_left_eq box27823_5_gram4_right_eq box27823_5_gram5_checked box27823_5_gram12_checked

def box27823_5_gram2 : Tree 12 := .split 0 0x0 3 11 (-141015041452780) box27823_5_gram3 box27823_5_gram4
private theorem box27823_5_gram2_checked : box27823_5_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram2_run box27823_5_gram2_left_eq box27823_5_gram2_right_eq box27823_5_gram3_checked box27823_5_gram4_checked

private def box27823_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2b0a31060b4a394a094a1848493a062a981a281b0312150b184a18498b3849398b184b150b19140b31060b498b3b493b041b0314031b310a1b864a8b184b4938493914398b184b143b1ba81b041b031))).map Grid.toRows)
private def box27823_5_gram17_run0 : Option (Grid 12) := box27823_5_gram17_run0Rows.map Grid.ofRows
private theorem box27823_5_gram17_run0_eq : (box27823_5_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2b0a31060b4a394a094a1848493a062a981a281b0312150b184a18498b3849398b184b150b19140b31060b498b3b493b041b0314031b310a1b864a8b184b4938493914398b184b143b1ba81b041b031)) = box27823_5_gram17_run0 := by decide +kernel

private def box27823_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram17_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2b0a31060b4a394a094a1848493a062))).map Grid.toRows)
private def box27823_5_gram17_run32 : Option (Grid 12) := box27823_5_gram17_run32Rows.map Grid.ofRows
private theorem box27823_5_gram17_run32_eq : (box27823_5_gram17_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2b0a31060b4a394a094a1848493a062)) = box27823_5_gram17_run32 := by decide +kernel

private theorem box27823_5_gram17_run : box27823_5_gram1_right.bind (run row27823Orientation.signs 43 0xa094a983a062a2b0a31060b4a394a094a1848493a062a981a281b0312150b184a18498b3849398b184b150b19140b31060b498b3b493b041b0314031b310a1b864a8b184b4938493914398b184b143b1ba81b041b031) = box27823_5_gram17_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0xa094a983a062a2b0a31060b4a394a094a1848493a062a981a281b0312150b184a18498b3849398b184b150b19140b31060b498b3b493b041b0314031b310a1b864a8b184b4938493914398b184b143b1ba81b041b031 box27823_5_gram17_run0_eq (box27823_5_gram17_run32_eq)

def box27823_5_gram17 : Tree 12 := .close 43 0xa094a983a062a2b0a31060b4a394a094a1848493a062a981a281b0312150b184a18498b3849398b184b150b19140b31060b498b3b493b041b0314031b310a1b864a8b184b4938493914398b184b143b1ba81b041b031
private theorem box27823_5_gram17_checked : box27823_5_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram17_run (by decide +kernel)

def box27823_5_gram1 : Tree 12 := .split 3 0x43b9b183b253 1 11 (94437239081259) box27823_5_gram2 box27823_5_gram17
theorem box27823_5_gram1_checked : box27823_5_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram1_run box27823_5_gram1_left_eq box27823_5_gram1_right_eq box27823_5_gram2_checked box27823_5_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
