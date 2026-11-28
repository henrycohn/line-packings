module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box04.Bounds

/-! # Gram checks for row 27823 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram0_left.bind (run row27823Orientation.signs 4 0x43b9b183b753b253))).map Grid.toRows)
private def box27823_4_gram1_run0 : Option (Grid 12) := box27823_4_gram1_run0Rows.map Grid.ofRows
private theorem box27823_4_gram1_run0_eq : (box27823_4_gram0_left.bind (run row27823Orientation.signs 4 0x43b9b183b753b253)) = box27823_4_gram1_run0 := by decide +kernel

private theorem box27823_4_gram1_run : box27823_4_gram0_left.bind (run row27823Orientation.signs 4 0x43b9b183b753b253) = box27823_4_gram1_run0 :=
  box27823_4_gram1_run0_eq

private def box27823_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram1_run0 0 0 1 11 (93318731783346) false).map Grid.toRows)
private def box27823_4_gram1_left : Option (Grid 12) := box27823_4_gram1_leftRows.map Grid.ofRows
private theorem box27823_4_gram1_left_eq : splitChild? row27823Orientation.signs box27823_4_gram1_run0 0 0 1 11 (93318731783346) false = box27823_4_gram1_left := by decide +kernel

private def box27823_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram1_run0 0 0 1 11 (93318731783346) true).map Grid.toRows)
private def box27823_4_gram1_right : Option (Grid 12) := box27823_4_gram1_rightRows.map Grid.ofRows
private theorem box27823_4_gram1_right_eq : splitChild? row27823Orientation.signs box27823_4_gram1_run0 0 0 1 11 (93318731783346) true = box27823_4_gram1_right := by decide +kernel

private theorem box27823_4_gram2_run : box27823_4_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_4_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_4_gram1_left

private def box27823_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram1_left 0 0 3 11 (-142076827746756) false).map Grid.toRows)
private def box27823_4_gram2_left : Option (Grid 12) := box27823_4_gram2_leftRows.map Grid.ofRows
private theorem box27823_4_gram2_left_eq : splitChild? row27823Orientation.signs box27823_4_gram1_left 0 0 3 11 (-142076827746756) false = box27823_4_gram2_left := by decide +kernel

private def box27823_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram1_left 0 0 3 11 (-142076827746756) true).map Grid.toRows)
private def box27823_4_gram2_right : Option (Grid 12) := box27823_4_gram2_rightRows.map Grid.ofRows
private theorem box27823_4_gram2_right_eq : splitChild? row27823Orientation.signs box27823_4_gram1_left 0 0 3 11 (-142076827746756) true = box27823_4_gram2_right := by decide +kernel

private def box27823_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram2_left.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b892b6968598b38593b193b783b073b253925385b265b253b2b341914073b898b3b493b7838273b25353b2b341b041b431403143b973b832b5b493b753b25343b1))).map Grid.toRows)
private def box27823_4_gram3_run0 : Option (Grid 12) := box27823_4_gram3_run0Rows.map Grid.ofRows
private theorem box27823_4_gram3_run0_eq : (box27823_4_gram2_left.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b892b6968598b38593b193b783b073b253925385b265b253b2b341914073b898b3b493b7838273b25353b2b341b041b431403143b973b832b5b493b753b25343b1)) = box27823_4_gram3_run0 := by decide +kernel

private def box27823_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_run0.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b8))).map Grid.toRows)
private def box27823_4_gram3_run32 : Option (Grid 12) := box27823_4_gram3_run32Rows.map Grid.ofRows
private theorem box27823_4_gram3_run32_eq : (box27823_4_gram3_run0.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b8)) = box27823_4_gram3_run32 := by decide +kernel

private def box27823_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_run32.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6))).map Grid.toRows)
private def box27823_4_gram3_run64 : Option (Grid 12) := box27823_4_gram3_run64Rows.map Grid.ofRows
private theorem box27823_4_gram3_run64_eq : (box27823_4_gram3_run32.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6)) = box27823_4_gram3_run64 := by decide +kernel

private def box27823_4_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_run64.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b2539253))).map Grid.toRows)
private def box27823_4_gram3_run96 : Option (Grid 12) := box27823_4_gram3_run96Rows.map Grid.ofRows
private theorem box27823_4_gram3_run96_eq : (box27823_4_gram3_run64.bind (run row27823Orientation.signs 32 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b2539253)) = box27823_4_gram3_run96 := by decide +kernel

private def box27823_4_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_run96.bind (run row27823Orientation.signs 8 0x63b932b992b663b565b3b0739653b253))).map Grid.toRows)
private def box27823_4_gram3_run128 : Option (Grid 12) := box27823_4_gram3_run128Rows.map Grid.ofRows
private theorem box27823_4_gram3_run128_eq : (box27823_4_gram3_run96.bind (run row27823Orientation.signs 8 0x63b932b992b663b565b3b0739653b253)) = box27823_4_gram3_run128 := by decide +kernel

private theorem box27823_4_gram3_run : box27823_4_gram2_left.bind (run row27823Orientation.signs 136 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b892b6968598b38593b193b783b073b253925385b265b253b2b341914073b898b3b493b7838273b25353b2b341b041b431403143b973b832b5b493b753b25343b1) = box27823_4_gram3_run128 :=
  run_from_eq row27823Orientation.signs 32 104 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b892b6968598b38593b193b783b073b253925385b265b253b2b341914073b898b3b493b7838273b25353b2b341b041b431403143b973b832b5b493b753b25343b1 box27823_4_gram3_run0_eq (run_from_eq row27823Orientation.signs 32 72 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b8 box27823_4_gram3_run32_eq (run_from_eq row27823Orientation.signs 32 40 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6 box27823_4_gram3_run64_eq (run_from_eq row27823Orientation.signs 32 8 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b2539253 box27823_4_gram3_run96_eq (box27823_4_gram3_run128_eq))))

private def box27823_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram3_run128 0 0 1 11 (57609872450333) false).map Grid.toRows)
private def box27823_4_gram3_left : Option (Grid 12) := box27823_4_gram3_leftRows.map Grid.ofRows
private theorem box27823_4_gram3_left_eq : splitChild? row27823Orientation.signs box27823_4_gram3_run128 0 0 1 11 (57609872450333) false = box27823_4_gram3_left := by decide +kernel

private def box27823_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram3_run128 0 0 1 11 (57609872450333) true).map Grid.toRows)
private def box27823_4_gram3_right : Option (Grid 12) := box27823_4_gram3_rightRows.map Grid.ofRows
private theorem box27823_4_gram3_right_eq : splitChild? row27823Orientation.signs box27823_4_gram3_run128 0 0 1 11 (57609872450333) true = box27823_4_gram3_right := by decide +kernel

private def box27823_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_left.bind (run row27823Orientation.signs 32 0x324042a732a7a39474939783a9539753a253a57353b2a56232b973b8a38792b6a39465b3b783b253925353b2b34142b0b49063b932b973b892b6a9b4b783b0839653b253925365b253b243b1b341b490))).map Grid.toRows)
private def box27823_4_gram4_run0 : Option (Grid 12) := box27823_4_gram4_run0Rows.map Grid.ofRows
private theorem box27823_4_gram4_run0_eq : (box27823_4_gram3_left.bind (run row27823Orientation.signs 32 0x324042a732a7a39474939783a9539753a253a57353b2a56232b973b8a38792b6a39465b3b783b253925353b2b34142b0b49063b932b973b892b6a9b4b783b0839653b253925365b253b243b1b341b490)) = box27823_4_gram4_run0 := by decide +kernel

private def box27823_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram4_run0.bind (run row27823Orientation.signs 8 0x324042a732a7a39474939783a9539753))).map Grid.toRows)
private def box27823_4_gram4_run32 : Option (Grid 12) := box27823_4_gram4_run32Rows.map Grid.ofRows
private theorem box27823_4_gram4_run32_eq : (box27823_4_gram4_run0.bind (run row27823Orientation.signs 8 0x324042a732a7a39474939783a9539753)) = box27823_4_gram4_run32 := by decide +kernel

private theorem box27823_4_gram4_run : box27823_4_gram3_left.bind (run row27823Orientation.signs 40 0x324042a732a7a39474939783a9539753a253a57353b2a56232b973b8a38792b6a39465b3b783b253925353b2b34142b0b49063b932b973b892b6a9b4b783b0839653b253925365b253b243b1b341b490) = box27823_4_gram4_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0x324042a732a7a39474939783a9539753a253a57353b2a56232b973b8a38792b6a39465b3b783b253925353b2b34142b0b49063b932b973b892b6a9b4b783b0839653b253925365b253b243b1b341b490 box27823_4_gram4_run0_eq (box27823_4_gram4_run32_eq)

def box27823_4_gram4 : Tree 12 := .close 40 0x324042a732a7a39474939783a9539753a253a57353b2a56232b973b8a38792b6a39465b3b783b253925353b2b34142b0b49063b932b973b892b6a9b4b783b0839653b253925365b253b243b1b341b490
private theorem box27823_4_gram4_checked : box27823_4_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram4_run (by decide +kernel)

private def box27823_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram3_right.bind (run row27823Orientation.signs 1 0xb431))).map Grid.toRows)
private def box27823_4_gram5_run0 : Option (Grid 12) := box27823_4_gram5_run0Rows.map Grid.ofRows
private theorem box27823_4_gram5_run0_eq : (box27823_4_gram3_right.bind (run row27823Orientation.signs 1 0xb431)) = box27823_4_gram5_run0 := by decide +kernel

private theorem box27823_4_gram5_run : box27823_4_gram3_right.bind (run row27823Orientation.signs 1 0xb431) = box27823_4_gram5_run0 :=
  box27823_4_gram5_run0_eq

def box27823_4_gram5 : Tree 12 := .close 1 0xb431
private theorem box27823_4_gram5_checked : box27823_4_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram5_run (by decide +kernel)

def box27823_4_gram3 : Tree 12 := .split 136 0x63b932b992b663b565b3b0739653b253925365b253b263b932b973b892b663b565b3b783b08380739653b253925365b253b2b3414031b49063b932b973b892b663b565b3b783b08380739653b253925365b253b243b1b341b49063b932b992b663b5b0739653b253925365b253b242312130421063b932b973b892b663b5b253925365b253b2b341b490213032b992b6b193b783b083b0738073b253925353b2b341b490914032b973b892b6b783b083b0738073b253925353b2b3414031b49032b973b86598b07343b1b341b49073b892b6968598b38593b193b783b073b253925385b265b253b2b341914073b898b3b493b7838273b25353b2b341b041b431403143b973b832b5b493b753b25343b1 1 11 (57609872450333) box27823_4_gram4 box27823_4_gram5
private theorem box27823_4_gram3_checked : box27823_4_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram3_run box27823_4_gram3_left_eq box27823_4_gram3_right_eq box27823_4_gram4_checked box27823_4_gram5_checked

private theorem box27823_4_gram6_run : box27823_4_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_4_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_4_gram2_right

private def box27823_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram2_right 0 0 1 11 (59031491669520) false).map Grid.toRows)
private def box27823_4_gram6_left : Option (Grid 12) := box27823_4_gram6_leftRows.map Grid.ofRows
private theorem box27823_4_gram6_left_eq : splitChild? row27823Orientation.signs box27823_4_gram2_right 0 0 1 11 (59031491669520) false = box27823_4_gram6_left := by decide +kernel

private def box27823_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram2_right 0 0 1 11 (59031491669520) true).map Grid.toRows)
private def box27823_4_gram6_right : Option (Grid 12) := box27823_4_gram6_rightRows.map Grid.ofRows
private theorem box27823_4_gram6_right_eq : splitChild? row27823Orientation.signs box27823_4_gram2_right 0 0 1 11 (59031491669520) true = box27823_4_gram6_right := by decide +kernel

private def box27823_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram6_left.bind (run row27823Orientation.signs 3 0x5021321021b5))).map Grid.toRows)
private def box27823_4_gram7_run0 : Option (Grid 12) := box27823_4_gram7_run0Rows.map Grid.ofRows
private theorem box27823_4_gram7_run0_eq : (box27823_4_gram6_left.bind (run row27823Orientation.signs 3 0x5021321021b5)) = box27823_4_gram7_run0 := by decide +kernel

private theorem box27823_4_gram7_run : box27823_4_gram6_left.bind (run row27823Orientation.signs 3 0x5021321021b5) = box27823_4_gram7_run0 :=
  box27823_4_gram7_run0_eq

private def box27823_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram7_run0 0 0 3 11 (-121381513110282) false).map Grid.toRows)
private def box27823_4_gram7_left : Option (Grid 12) := box27823_4_gram7_leftRows.map Grid.ofRows
private theorem box27823_4_gram7_left_eq : splitChild? row27823Orientation.signs box27823_4_gram7_run0 0 0 3 11 (-121381513110282) false = box27823_4_gram7_left := by decide +kernel

private def box27823_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram7_run0 0 0 3 11 (-121381513110282) true).map Grid.toRows)
private def box27823_4_gram7_right : Option (Grid 12) := box27823_4_gram7_rightRows.map Grid.ofRows
private theorem box27823_4_gram7_right_eq : splitChild? row27823Orientation.signs box27823_4_gram7_run0 0 0 3 11 (-121381513110282) true = box27823_4_gram7_right := by decide +kernel

private def box27823_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram7_left.bind (run row27823Orientation.signs 14 0x42515490659885939783b08380739753403143b973b898b3b75343b1))).map Grid.toRows)
private def box27823_4_gram8_run0 : Option (Grid 12) := box27823_4_gram8_run0Rows.map Grid.ofRows
private theorem box27823_4_gram8_run0_eq : (box27823_4_gram7_left.bind (run row27823Orientation.signs 14 0x42515490659885939783b08380739753403143b973b898b3b75343b1)) = box27823_4_gram8_run0 := by decide +kernel

private theorem box27823_4_gram8_run : box27823_4_gram7_left.bind (run row27823Orientation.signs 14 0x42515490659885939783b08380739753403143b973b898b3b75343b1) = box27823_4_gram8_run0 :=
  box27823_4_gram8_run0_eq

private def box27823_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram8_run0 0 0 1 11 (41887871612607) false).map Grid.toRows)
private def box27823_4_gram8_left : Option (Grid 12) := box27823_4_gram8_leftRows.map Grid.ofRows
private theorem box27823_4_gram8_left_eq : splitChild? row27823Orientation.signs box27823_4_gram8_run0 0 0 1 11 (41887871612607) false = box27823_4_gram8_left := by decide +kernel

private def box27823_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram8_run0 0 0 1 11 (41887871612607) true).map Grid.toRows)
private def box27823_4_gram8_right : Option (Grid 12) := box27823_4_gram8_rightRows.map Grid.ofRows
private theorem box27823_4_gram8_right_eq : splitChild? row27823Orientation.signs box27823_4_gram8_run0 0 0 1 11 (41887871612607) true = box27823_4_gram8_right := by decide +kernel

private def box27823_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram8_left.bind (run row27823Orientation.signs 32 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b490321042a7a386a2769053605365b260b2763252b142b132b140b1b251b051502121b0b49074905310321063b963b521b570959685b49376b265b250b1b251b051b031))).map Grid.toRows)
private def box27823_4_gram9_run0 : Option (Grid 12) := box27823_4_gram9_run0Rows.map Grid.ofRows
private theorem box27823_4_gram9_run0_eq : (box27823_4_gram8_left.bind (run row27823Orientation.signs 32 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b490321042a7a386a2769053605365b260b2763252b142b132b140b1b251b051502121b0b49074905310321063b963b521b570959685b49376b265b250b1b251b051b031)) = box27823_4_gram9_run0 := by decide +kernel

private def box27823_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram9_run0.bind (run row27823Orientation.signs 20 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b4903210))).map Grid.toRows)
private def box27823_4_gram9_run32 : Option (Grid 12) := box27823_4_gram9_run32Rows.map Grid.ofRows
private theorem box27823_4_gram9_run32_eq : (box27823_4_gram9_run0.bind (run row27823Orientation.signs 20 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b4903210)) = box27823_4_gram9_run32 := by decide +kernel

private theorem box27823_4_gram9_run : box27823_4_gram8_left.bind (run row27823Orientation.signs 52 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b490321042a7a386a2769053605365b260b2763252b142b132b140b1b251b051502121b0b49074905310321063b963b521b570959685b49376b265b250b1b251b051b031) = box27823_4_gram9_run32 :=
  run_from_eq row27823Orientation.signs 32 20 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b490321042a7a386a2769053605365b260b2763252b142b132b140b1b251b051502121b0b49074905310321063b963b521b570959685b49376b265b250b1b251b051b031 box27823_4_gram9_run0_eq (box27823_4_gram9_run32_eq)

def box27823_4_gram9 : Tree 12 := .close 52 0xa094a9539053a5b240b2ba72a372a062ba4252b142b132b140b1b241b4215321502121b0b490321042a7a386a2769053605365b260b2763252b142b132b140b1b251b051502121b0b49074905310321063b963b521b570959685b49376b265b250b1b251b051b031
private theorem box27823_4_gram9_checked : box27823_4_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram9_run (by decide +kernel)

private def box27823_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram8_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031))).map Grid.toRows)
private def box27823_4_gram10_run0 : Option (Grid 12) := box27823_4_gram10_run0Rows.map Grid.ofRows
private theorem box27823_4_gram10_run0_eq : (box27823_4_gram8_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031)) = box27823_4_gram10_run0 := by decide +kernel

private theorem box27823_4_gram10_run : box27823_4_gram8_right.bind (run row27823Orientation.signs 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031) = box27823_4_gram10_run0 :=
  box27823_4_gram10_run0_eq

def box27823_4_gram10 : Tree 12 := .close 14 0xb062b042b24042b660b4b0414231403164a8b493849384b143b1b031
private theorem box27823_4_gram10_checked : box27823_4_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram10_run (by decide +kernel)

def box27823_4_gram8 : Tree 12 := .split 14 0x42515490659885939783b08380739753403143b973b898b3b75343b1 1 11 (41887871612607) box27823_4_gram9 box27823_4_gram10
private theorem box27823_4_gram8_checked : box27823_4_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram8_run box27823_4_gram8_left_eq box27823_4_gram8_right_eq box27823_4_gram9_checked box27823_4_gram10_checked

private def box27823_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram7_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3))).map Grid.toRows)
private def box27823_4_gram11_run0 : Option (Grid 12) := box27823_4_gram11_run0Rows.map Grid.ofRows
private theorem box27823_4_gram11_run0_eq : (box27823_4_gram7_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3)) = box27823_4_gram11_run0 := by decide +kernel

private theorem box27823_4_gram11_run : box27823_4_gram7_right.bind (run row27823Orientation.signs 7 0xb08380318193a19491b391b898b3) = box27823_4_gram11_run0 :=
  box27823_4_gram11_run0_eq

private def box27823_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram11_run0 0 0 1 11 (41887871612607) false).map Grid.toRows)
private def box27823_4_gram11_left : Option (Grid 12) := box27823_4_gram11_leftRows.map Grid.ofRows
private theorem box27823_4_gram11_left_eq : splitChild? row27823Orientation.signs box27823_4_gram11_run0 0 0 1 11 (41887871612607) false = box27823_4_gram11_left := by decide +kernel

private def box27823_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram11_run0 0 0 1 11 (41887871612607) true).map Grid.toRows)
private def box27823_4_gram11_right : Option (Grid 12) := box27823_4_gram11_rightRows.map Grid.ofRows
private theorem box27823_4_gram11_right_eq : splitChild? row27823Orientation.signs box27823_4_gram11_run0 0 0 1 11 (41887871612607) true = box27823_4_gram11_right := by decide +kernel

private def box27823_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram11_left.bind (run row27823Orientation.signs 16 0xa184a18284b182b1a281b25121b0b4908490b2108493908380b1b251b051b031))).map Grid.toRows)
private def box27823_4_gram12_run0 : Option (Grid 12) := box27823_4_gram12_run0Rows.map Grid.ofRows
private theorem box27823_4_gram12_run0_eq : (box27823_4_gram11_left.bind (run row27823Orientation.signs 16 0xa184a18284b182b1a281b25121b0b4908490b2108493908380b1b251b051b031)) = box27823_4_gram12_run0 := by decide +kernel

private theorem box27823_4_gram12_run : box27823_4_gram11_left.bind (run row27823Orientation.signs 16 0xa184a18284b182b1a281b25121b0b4908490b2108493908380b1b251b051b031) = box27823_4_gram12_run0 :=
  box27823_4_gram12_run0_eq

def box27823_4_gram12 : Tree 12 := .close 16 0xa184a18284b182b1a281b25121b0b4908490b2108493908380b1b251b051b031
private theorem box27823_4_gram12_checked : box27823_4_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram12_run (by decide +kernel)

private def box27823_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram11_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031))).map Grid.toRows)
private def box27823_4_gram13_run0 : Option (Grid 12) := box27823_4_gram13_run0Rows.map Grid.ofRows
private theorem box27823_4_gram13_run0_eq : (box27823_4_gram11_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031)) = box27823_4_gram13_run0 := by decide +kernel

private theorem box27823_4_gram13_run : box27823_4_gram11_right.bind (run row27823Orientation.signs 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031) = box27823_4_gram13_run0 :=
  box27823_4_gram13_run0_eq

def box27823_4_gram13 : Tree 12 := .close 14 0xa094a06260b1a981a28121b061a861b5a18491b3849384b143b1b031
private theorem box27823_4_gram13_checked : box27823_4_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram13_run (by decide +kernel)

def box27823_4_gram11 : Tree 12 := .split 7 0xb08380318193a19491b391b898b3 1 11 (41887871612607) box27823_4_gram12 box27823_4_gram13
private theorem box27823_4_gram11_checked : box27823_4_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram11_run box27823_4_gram11_left_eq box27823_4_gram11_right_eq box27823_4_gram12_checked box27823_4_gram13_checked

def box27823_4_gram7 : Tree 12 := .split 3 0x5021321021b5 3 11 (-121381513110282) box27823_4_gram8 box27823_4_gram11
private theorem box27823_4_gram7_checked : box27823_4_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram7_run box27823_4_gram7_left_eq box27823_4_gram7_right_eq box27823_4_gram8_checked box27823_4_gram11_checked

private def box27823_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram6_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1))).map Grid.toRows)
private def box27823_4_gram14_run0 : Option (Grid 12) := box27823_4_gram14_run0Rows.map Grid.ofRows
private theorem box27823_4_gram14_run0_eq : (box27823_4_gram6_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1)) = box27823_4_gram14_run0 := by decide +kernel

private theorem box27823_4_gram14_run : box27823_4_gram6_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1) = box27823_4_gram14_run0 :=
  box27823_4_gram14_run0_eq

private def box27823_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram14_run0 0 0 3 11 (-121381513110282) false).map Grid.toRows)
private def box27823_4_gram14_left : Option (Grid 12) := box27823_4_gram14_leftRows.map Grid.ofRows
private theorem box27823_4_gram14_left_eq : splitChild? row27823Orientation.signs box27823_4_gram14_run0 0 0 3 11 (-121381513110282) false = box27823_4_gram14_left := by decide +kernel

private def box27823_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram14_run0 0 0 3 11 (-121381513110282) true).map Grid.toRows)
private def box27823_4_gram14_right : Option (Grid 12) := box27823_4_gram14_rightRows.map Grid.ofRows
private theorem box27823_4_gram14_right_eq : splitChild? row27823Orientation.signs box27823_4_gram14_run0 0 0 3 11 (-121381513110282) true = box27823_4_gram14_right := by decide +kernel

private def box27823_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram14_left.bind (run row27823Orientation.signs 21 0x312032a7a394a253a5b1a981a341534154903210a184849343b973b898b391b3b753a3b143b150b1b031))).map Grid.toRows)
private def box27823_4_gram15_run0 : Option (Grid 12) := box27823_4_gram15_run0Rows.map Grid.ofRows
private theorem box27823_4_gram15_run0_eq : (box27823_4_gram14_left.bind (run row27823Orientation.signs 21 0x312032a7a394a253a5b1a981a341534154903210a184849343b973b898b391b3b753a3b143b150b1b031)) = box27823_4_gram15_run0 := by decide +kernel

private theorem box27823_4_gram15_run : box27823_4_gram14_left.bind (run row27823Orientation.signs 21 0x312032a7a394a253a5b1a981a341534154903210a184849343b973b898b391b3b753a3b143b150b1b031) = box27823_4_gram15_run0 :=
  box27823_4_gram15_run0_eq

def box27823_4_gram15 : Tree 12 := .close 21 0x312032a7a394a253a5b1a981a341534154903210a184849343b973b898b391b3b753a3b143b150b1b031
private theorem box27823_4_gram15_checked : box27823_4_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram15_run (by decide +kernel)

private def box27823_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram14_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3))).map Grid.toRows)
private def box27823_4_gram16_run0 : Option (Grid 12) := box27823_4_gram16_run0Rows.map Grid.ofRows
private theorem box27823_4_gram16_run0_eq : (box27823_4_gram14_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3)) = box27823_4_gram16_run0 := by decide +kernel

private theorem box27823_4_gram16_run : box27823_4_gram14_right.bind (run row27823Orientation.signs 11 0xa094a981a04161a8a184a186618464a8849398b391b3) = box27823_4_gram16_run0 :=
  box27823_4_gram16_run0_eq

private def box27823_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram16_run0 0 0 1 11 (76175111726433) false).map Grid.toRows)
private def box27823_4_gram16_left : Option (Grid 12) := box27823_4_gram16_leftRows.map Grid.ofRows
private theorem box27823_4_gram16_left_eq : splitChild? row27823Orientation.signs box27823_4_gram16_run0 0 0 1 11 (76175111726433) false = box27823_4_gram16_left := by decide +kernel

private def box27823_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram16_run0 0 0 1 11 (76175111726433) true).map Grid.toRows)
private def box27823_4_gram16_right : Option (Grid 12) := box27823_4_gram16_rightRows.map Grid.ofRows
private theorem box27823_4_gram16_right_eq : splitChild? row27823Orientation.signs box27823_4_gram16_run0 0 0 1 11 (76175111726433) true = box27823_4_gram16_right := by decide +kernel

private def box27823_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram16_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031))).map Grid.toRows)
private def box27823_4_gram17_run0 : Option (Grid 12) := box27823_4_gram17_run0Rows.map Grid.ofRows
private theorem box27823_4_gram17_run0_eq : (box27823_4_gram16_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031)) = box27823_4_gram17_run0 := by decide +kernel

private theorem box27823_4_gram17_run : box27823_4_gram16_left.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031) = box27823_4_gram17_run0 :=
  box27823_4_gram17_run0_eq

def box27823_4_gram17 : Tree 12 := .close 17 0xa0949083a06280a1a28121b060b4a18481b3b493a06284b1a2b180b160b1ba81b031
private theorem box27823_4_gram17_checked : box27823_4_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram17_run (by decide +kernel)

private def box27823_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram16_right.bind (run row27823Orientation.signs 16 0x9140913090a4a062a981a2814031215060b4a18484b143b150b1b481b041b031))).map Grid.toRows)
private def box27823_4_gram18_run0 : Option (Grid 12) := box27823_4_gram18_run0Rows.map Grid.ofRows
private theorem box27823_4_gram18_run0_eq : (box27823_4_gram16_right.bind (run row27823Orientation.signs 16 0x9140913090a4a062a981a2814031215060b4a18484b143b150b1b481b041b031)) = box27823_4_gram18_run0 := by decide +kernel

private theorem box27823_4_gram18_run : box27823_4_gram16_right.bind (run row27823Orientation.signs 16 0x9140913090a4a062a981a2814031215060b4a18484b143b150b1b481b041b031) = box27823_4_gram18_run0 :=
  box27823_4_gram18_run0_eq

def box27823_4_gram18 : Tree 12 := .close 16 0x9140913090a4a062a981a2814031215060b4a18484b143b150b1b481b041b031
private theorem box27823_4_gram18_checked : box27823_4_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram18_run (by decide +kernel)

def box27823_4_gram16 : Tree 12 := .split 11 0xa094a981a04161a8a184a186618464a8849398b391b3 1 11 (76175111726433) box27823_4_gram17 box27823_4_gram18
private theorem box27823_4_gram16_checked : box27823_4_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram16_run box27823_4_gram16_left_eq box27823_4_gram16_right_eq box27823_4_gram17_checked box27823_4_gram18_checked

def box27823_4_gram14 : Tree 12 := .split 5 0xb041403161b884b143b1 3 11 (-121381513110282) box27823_4_gram15 box27823_4_gram16
private theorem box27823_4_gram14_checked : box27823_4_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram14_run box27823_4_gram14_left_eq box27823_4_gram14_right_eq box27823_4_gram15_checked box27823_4_gram16_checked

def box27823_4_gram6 : Tree 12 := .split 0 0x0 1 11 (59031491669520) box27823_4_gram7 box27823_4_gram14
private theorem box27823_4_gram6_checked : box27823_4_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram6_run box27823_4_gram6_left_eq box27823_4_gram6_right_eq box27823_4_gram7_checked box27823_4_gram14_checked

def box27823_4_gram2 : Tree 12 := .split 0 0x0 3 11 (-142076827746756) box27823_4_gram3 box27823_4_gram6
private theorem box27823_4_gram2_checked : box27823_4_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram2_run box27823_4_gram2_left_eq box27823_4_gram2_right_eq box27823_4_gram3_checked box27823_4_gram6_checked

private def box27823_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981a281a18498b391b3849398b121509140b310a186a08660b4618498b384b150b1b041b0314031b31061b864a871b5b184b493849398b184b143b1b351b041b031))).map Grid.toRows)
private def box27823_4_gram19_run0 : Option (Grid 12) := box27823_4_gram19_run0Rows.map Grid.ofRows
private theorem box27823_4_gram19_run0_eq : (box27823_4_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981a281a18498b391b3849398b121509140b310a186a08660b4618498b384b150b1b041b0314031b31061b864a871b5b184b493849398b184b143b1b351b041b031)) = box27823_4_gram19_run0 := by decide +kernel

private def box27823_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram19_run0.bind (run row27823Orientation.signs 19 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981))).map Grid.toRows)
private def box27823_4_gram19_run32 : Option (Grid 12) := box27823_4_gram19_run32Rows.map Grid.ofRows
private theorem box27823_4_gram19_run32_eq : (box27823_4_gram19_run0.bind (run row27823Orientation.signs 19 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981)) = box27823_4_gram19_run32 := by decide +kernel

private theorem box27823_4_gram19_run : box27823_4_gram1_right.bind (run row27823Orientation.signs 51 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981a281a18498b391b3849398b121509140b310a186a08660b4618498b384b150b1b041b0314031b31061b864a871b5b184b493849398b184b143b1b351b041b031) = box27823_4_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 19 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981a281a18498b391b3849398b121509140b310a186a08660b4618498b384b150b1b041b0314031b31061b864a871b5b184b493849398b184b143b1b351b041b031 box27823_4_gram19_run0_eq (box27823_4_gram19_run32_eq)

def box27823_4_gram19 : Tree 12 := .close 51 0xa062a2312130a310321021a7a253a062a3b1321021a760b4a394a094b184a184b4938493a981a281a18498b391b3849398b121509140b310a186a08660b4618498b384b150b1b041b0314031b31061b864a871b5b184b493849398b184b143b1b351b041b031
private theorem box27823_4_gram19_checked : box27823_4_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram19_run (by decide +kernel)

def box27823_4_gram1 : Tree 12 := .split 4 0x43b9b183b753b253 1 11 (93318731783346) box27823_4_gram2 box27823_4_gram19
theorem box27823_4_gram1_checked : box27823_4_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram1_run box27823_4_gram1_left_eq box27823_4_gram1_right_eq box27823_4_gram2_checked box27823_4_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
