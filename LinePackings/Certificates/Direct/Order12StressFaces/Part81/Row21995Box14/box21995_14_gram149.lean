module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_14_gram149_run : box21995_14_gram148_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram148_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram148_left

private def box21995_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram148_left 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box21995_14_gram149_left : Option (Grid 12) := box21995_14_gram149_leftRows.map Grid.ofRows
private theorem box21995_14_gram149_left_eq : splitChild? row21995Orientation.signs box21995_14_gram148_left 0 0 1 11 (88248378702519) false = box21995_14_gram149_left := by decide +kernel

private def box21995_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram148_left 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box21995_14_gram149_right : Option (Grid 12) := box21995_14_gram149_rightRows.map Grid.ofRows
private theorem box21995_14_gram149_right_eq : splitChild? row21995Orientation.signs box21995_14_gram148_left 0 0 1 11 (88248378702519) true = box21995_14_gram149_right := by decide +kernel

private theorem box21995_14_gram150_run : box21995_14_gram149_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram149_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram149_left

private def box21995_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram149_left 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram150_left : Option (Grid 12) := box21995_14_gram150_leftRows.map Grid.ofRows
private theorem box21995_14_gram150_left_eq : splitChild? row21995Orientation.signs box21995_14_gram149_left 0 0 0 5 (193216745072153) false = box21995_14_gram150_left := by decide +kernel

private def box21995_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram149_left 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram150_right : Option (Grid 12) := box21995_14_gram150_rightRows.map Grid.ofRows
private theorem box21995_14_gram150_right_eq : splitChild? row21995Orientation.signs box21995_14_gram149_left 0 0 0 5 (193216745072153) true = box21995_14_gram150_right := by decide +kernel

private def box21995_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram150_left.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690b4609083b690a3b8a1b598b3a5b390838253b3103210a3b898b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram151_run0 : Option (Grid 12) := box21995_14_gram151_run0Rows.map Grid.ofRows
private theorem box21995_14_gram151_run0_eq : (box21995_14_gram150_left.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690b4609083b690a3b8a1b598b3a5b390838253b3103210a3b898b38053a8b2a0b2b351b251b05121505310)) = box21995_14_gram151_run0 := by decide +kernel

private theorem box21995_14_gram151_run : box21995_14_gram150_left.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690b4609083b690a3b8a1b598b3a5b390838253b3103210a3b898b38053a8b2a0b2b351b251b05121505310) = box21995_14_gram151_run0 :=
  box21995_14_gram151_run0_eq

private def box21995_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram151_run0 0 0 1 11 (85545196136891) false).map Grid.toRows)
private def box21995_14_gram151_left : Option (Grid 12) := box21995_14_gram151_leftRows.map Grid.ofRows
private theorem box21995_14_gram151_left_eq : splitChild? row21995Orientation.signs box21995_14_gram151_run0 0 0 1 11 (85545196136891) false = box21995_14_gram151_left := by decide +kernel

private def box21995_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram151_run0 0 0 1 11 (85545196136891) true).map Grid.toRows)
private def box21995_14_gram151_right : Option (Grid 12) := box21995_14_gram151_rightRows.map Grid.ofRows
private theorem box21995_14_gram151_right_eq : splitChild? row21995Orientation.signs box21995_14_gram151_run0 0 0 1 11 (85545196136891) true = box21995_14_gram151_right := by decide +kernel

private def box21995_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram151_left.bind (run row21995Orientation.signs 32 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083a83240b18491a6b094b0b4a0b4909460a3b898b3a2b3a0b384939083a3b240b143b091b061b0b4a0b4609460b310a3b898b3a0b3a8b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram152_run0 : Option (Grid 12) := box21995_14_gram152_run0Rows.map Grid.ofRows
private theorem box21995_14_gram152_run0_eq : (box21995_14_gram151_left.bind (run row21995Orientation.signs 32 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083a83240b18491a6b094b0b4a0b4909460a3b898b3a2b3a0b384939083a3b240b143b091b061b0b4a0b4609460b310a3b898b3a0b3a8b240b1b351b251b051b460)) = box21995_14_gram152_run0 := by decide +kernel

private def box21995_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram152_run0.bind (run row21995Orientation.signs 31 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083))).map Grid.toRows)
private def box21995_14_gram152_run32 : Option (Grid 12) := box21995_14_gram152_run32Rows.map Grid.ofRows
private theorem box21995_14_gram152_run32_eq : (box21995_14_gram152_run0.bind (run row21995Orientation.signs 31 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083)) = box21995_14_gram152_run32 := by decide +kernel

private theorem box21995_14_gram152_run : box21995_14_gram151_left.bind (run row21995Orientation.signs 63 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083a83240b18491a6b094b0b4a0b4909460a3b898b3a2b3a0b384939083a3b240b143b091b061b0b4a0b4609460b310a3b898b3a0b3a8b240b1b351b251b051b460) = box21995_14_gram152_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083a83240b18491a6b094b0b4a0b4909460a3b898b3a2b3a0b384939083a3b240b143b091b061b0b4a0b4609460b310a3b898b3a0b3a8b240b1b351b251b051b460 box21995_14_gram152_run0_eq (box21995_14_gram152_run32_eq)

def box21995_14_gram152 : Tree 12 := .close 63 0xa26442a3a253a24343a2a342a5b142b1b4814321a6b0a24084baa3b84296a1b4a0b4a0b3a8b140b194b0b4a0b690b4909460a3b8a1b8a164a0b392839083a83240b18491a6b094b0b4a0b4909460a3b898b3a2b3a0b384939083a3b240b143b091b061b0b4a0b4609460b310a3b898b3a0b3a8b240b1b351b251b051b460
private theorem box21995_14_gram152_checked : box21995_14_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram151_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram152_run (by decide +kernel)

private def box21995_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram151_right.bind (run row21995Orientation.signs 32 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b392839083a832a53240b18491b4a0b460a3b898b3a2b382b3a0b38493a3b240b1435143b091b0b4a0b690b4609460b310a3b8a0b3a8b254b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram153_run0 : Option (Grid 12) := box21995_14_gram153_run0Rows.map Grid.ofRows
private theorem box21995_14_gram153_run0_eq : (box21995_14_gram151_right.bind (run row21995Orientation.signs 32 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b392839083a832a53240b18491b4a0b460a3b898b3a2b382b3a0b38493a3b240b1435143b091b0b4a0b690b4609460b310a3b8a0b3a8b254b140b1b351b251b051b460)) = box21995_14_gram153_run0 := by decide +kernel

private def box21995_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram153_run0.bind (run row21995Orientation.signs 31 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b39283))).map Grid.toRows)
private def box21995_14_gram153_run32 : Option (Grid 12) := box21995_14_gram153_run32Rows.map Grid.ofRows
private theorem box21995_14_gram153_run32_eq : (box21995_14_gram153_run0.bind (run row21995Orientation.signs 31 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b39283)) = box21995_14_gram153_run32 := by decide +kernel

private theorem box21995_14_gram153_run : box21995_14_gram151_right.bind (run row21995Orientation.signs 63 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b392839083a832a53240b18491b4a0b460a3b898b3a2b382b3a0b38493a3b240b1435143b091b0b4a0b690b4609460b310a3b8a0b3a8b254b140b1b351b251b051b460) = box21995_14_gram153_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b392839083a832a53240b18491b4a0b460a3b898b3a2b382b3a0b38493a3b240b1435143b091b0b4a0b690b4609460b310a3b8a0b3a8b254b140b1b351b251b051b460 box21995_14_gram153_run0_eq (box21995_14_gram153_run32_eq)

def box21995_14_gram153 : Tree 12 := .close 63 0xa04343a2a34242b1a0b143214296a1b494b0b4a0b4909460a0b340b194b0b4a0b460a3b8a854a0b384b154b140b1b4a0b690b490946084baa3b8a0b392839083a832a53240b18491b4a0b460a3b898b3a2b382b3a0b38493a3b240b1435143b091b0b4a0b690b4609460b310a3b8a0b3a8b254b140b1b351b251b051b460
private theorem box21995_14_gram153_checked : box21995_14_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram151_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram153_run (by decide +kernel)

def box21995_14_gram151 : Tree 12 := .split 25 0x40b1b46040b1b690b4609083b690a3b8a1b598b3a5b390838253b3103210a3b898b38053a8b2a0b2b351b251b05121505310 1 11 (85545196136891) box21995_14_gram152 box21995_14_gram153
private theorem box21995_14_gram151_checked : box21995_14_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram150_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram151_run box21995_14_gram151_left_eq box21995_14_gram151_right_eq box21995_14_gram152_checked box21995_14_gram153_checked

private def box21995_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram150_right.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690b4609460a0b3908385b154b140b1b4a0b690b460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b280b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram154_run0 : Option (Grid 12) := box21995_14_gram154_run0Rows.map Grid.ofRows
private theorem box21995_14_gram154_run0_eq : (box21995_14_gram150_right.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690b4609460a0b3908385b154b140b1b4a0b690b460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b280b1b351b251b05121505310)) = box21995_14_gram154_run0 := by decide +kernel

private def box21995_14_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram154_run0.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690))).map Grid.toRows)
private def box21995_14_gram154_run32 : Option (Grid 12) := box21995_14_gram154_run32Rows.map Grid.ofRows
private theorem box21995_14_gram154_run32_eq : (box21995_14_gram154_run0.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690)) = box21995_14_gram154_run32 := by decide +kernel

private def box21995_14_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram154_run32.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b1))).map Grid.toRows)
private def box21995_14_gram154_run64 : Option (Grid 12) := box21995_14_gram154_run64Rows.map Grid.ofRows
private theorem box21995_14_gram154_run64_eq : (box21995_14_gram154_run32.bind (run row21995Orientation.signs 32 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b1)) = box21995_14_gram154_run64 := by decide +kernel

private def box21995_14_gram154_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram154_run64.bind (run row21995Orientation.signs 2 0x84baa1b4))).map Grid.toRows)
private def box21995_14_gram154_run96 : Option (Grid 12) := box21995_14_gram154_run96Rows.map Grid.ofRows
private theorem box21995_14_gram154_run96_eq : (box21995_14_gram154_run64.bind (run row21995Orientation.signs 2 0x84baa1b4)) = box21995_14_gram154_run96 := by decide +kernel

private theorem box21995_14_gram154_run : box21995_14_gram150_right.bind (run row21995Orientation.signs 98 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690b4609460a0b3908385b154b140b1b4a0b690b460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b280b1b351b251b05121505310) = box21995_14_gram154_run96 :=
  run_from_eq row21995Orientation.signs 32 66 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690b4609460a0b3908385b154b140b1b4a0b690b460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b280b1b351b251b05121505310 box21995_14_gram154_run0_eq (run_from_eq row21995Orientation.signs 32 34 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690 box21995_14_gram154_run32_eq (run_from_eq row21995Orientation.signs 32 2 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b1 box21995_14_gram154_run64_eq (box21995_14_gram154_run96_eq)))

private def box21995_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram154_run96 0 0 1 11 (85545196136891) false).map Grid.toRows)
private def box21995_14_gram154_left : Option (Grid 12) := box21995_14_gram154_leftRows.map Grid.ofRows
private theorem box21995_14_gram154_left_eq : splitChild? row21995Orientation.signs box21995_14_gram154_run96 0 0 1 11 (85545196136891) false = box21995_14_gram154_left := by decide +kernel

private def box21995_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram154_run96 0 0 1 11 (85545196136891) true).map Grid.toRows)
private def box21995_14_gram154_right : Option (Grid 12) := box21995_14_gram154_rightRows.map Grid.ofRows
private theorem box21995_14_gram154_right_eq : splitChild? row21995Orientation.signs box21995_14_gram154_run96 0 0 1 11 (85545196136891) true = box21995_14_gram154_right := by decide +kernel

private def box21995_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram154_left.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838153a8b185b184b1b48194b0b4909460b31084ba81baa1b8a1b481b498b38153a8b185b184b140b1b481b351b05194b0b4909460))).map Grid.toRows)
private def box21995_14_gram155_run0 : Option (Grid 12) := box21995_14_gram155_run0Rows.map Grid.ofRows
private theorem box21995_14_gram155_run0_eq : (box21995_14_gram154_left.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838153a8b185b184b1b48194b0b4909460b31084ba81baa1b8a1b481b498b38153a8b185b184b140b1b481b351b05194b0b4909460)) = box21995_14_gram155_run0 := by decide +kernel

private def box21995_14_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram155_run0.bind (run row21995Orientation.signs 4 0x8431432184ba81ba))).map Grid.toRows)
private def box21995_14_gram155_run32 : Option (Grid 12) := box21995_14_gram155_run32Rows.map Grid.ofRows
private theorem box21995_14_gram155_run32_eq : (box21995_14_gram155_run0.bind (run row21995Orientation.signs 4 0x8431432184ba81ba)) = box21995_14_gram155_run32 := by decide +kernel

private theorem box21995_14_gram155_run : box21995_14_gram154_left.bind (run row21995Orientation.signs 36 0x8431432184ba81ba43b8a1b84296a1b481b492838153a8b185b184b1b48194b0b4909460b31084ba81baa1b8a1b481b498b38153a8b185b184b140b1b481b351b05194b0b4909460) = box21995_14_gram155_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x8431432184ba81ba43b8a1b84296a1b481b492838153a8b185b184b1b48194b0b4909460b31084ba81baa1b8a1b481b498b38153a8b185b184b140b1b481b351b05194b0b4909460 box21995_14_gram155_run0_eq (box21995_14_gram155_run32_eq)

def box21995_14_gram155 : Tree 12 := .close 36 0x8431432184ba81ba43b8a1b84296a1b481b492838153a8b185b184b1b48194b0b4909460b31084ba81baa1b8a1b481b498b38153a8b185b184b140b1b481b351b05194b0b4909460
private theorem box21995_14_gram155_checked : box21995_14_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram154_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram155_run (by decide +kernel)

private def box21995_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram154_right.bind (run row21995Orientation.signs 26 0x804343626342423184ba63b943b8429680b3928384b1b4814351b4909460b640b31084ba815385b154b140b1b481b051b4909460))).map Grid.toRows)
private def box21995_14_gram156_run0 : Option (Grid 12) := box21995_14_gram156_run0Rows.map Grid.ofRows
private theorem box21995_14_gram156_run0_eq : (box21995_14_gram154_right.bind (run row21995Orientation.signs 26 0x804343626342423184ba63b943b8429680b3928384b1b4814351b4909460b640b31084ba815385b154b140b1b481b051b4909460)) = box21995_14_gram156_run0 := by decide +kernel

private theorem box21995_14_gram156_run : box21995_14_gram154_right.bind (run row21995Orientation.signs 26 0x804343626342423184ba63b943b8429680b3928384b1b4814351b4909460b640b31084ba815385b154b140b1b481b051b4909460) = box21995_14_gram156_run0 :=
  box21995_14_gram156_run0_eq

def box21995_14_gram156 : Tree 12 := .close 26 0x804343626342423184ba63b943b8429680b3928384b1b4814351b4909460b640b31084ba815385b154b140b1b481b051b4909460
private theorem box21995_14_gram156_checked : box21995_14_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram154_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram156_run (by decide +kernel)

def box21995_14_gram154 : Tree 12 := .split 98 0x84baa1b440b1b48194b0b490946084ba40b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b46084baa1b8a1b4a8548153a53285b184b154b140b1b481b46084ba8153a34285b184b142b140b14351b4a0b460815385b154b140b1b4a0b46040b18491b4a0b46094608493815340b1435143b091b0b4a0b690b4609460a0b3908385b154b140b1b4a0b690b460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b280b1b351b251b05121505310 1 11 (85545196136891) box21995_14_gram155 box21995_14_gram156
private theorem box21995_14_gram154_checked : box21995_14_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram150_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram154_run box21995_14_gram154_left_eq box21995_14_gram154_right_eq box21995_14_gram155_checked box21995_14_gram156_checked

def box21995_14_gram150 : Tree 12 := .split 0 0x0 0 5 (193216745072153) box21995_14_gram151 box21995_14_gram154
private theorem box21995_14_gram150_checked : box21995_14_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram150_run box21995_14_gram150_left_eq box21995_14_gram150_right_eq box21995_14_gram151_checked box21995_14_gram154_checked

private theorem box21995_14_gram157_run : box21995_14_gram149_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram149_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram149_right

private def box21995_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram149_right 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram157_left : Option (Grid 12) := box21995_14_gram157_leftRows.map Grid.ofRows
private theorem box21995_14_gram157_left_eq : splitChild? row21995Orientation.signs box21995_14_gram149_right 0 0 0 5 (193216745072153) false = box21995_14_gram157_left := by decide +kernel

private def box21995_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram149_right 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram157_right : Option (Grid 12) := box21995_14_gram157_rightRows.map Grid.ofRows
private theorem box21995_14_gram157_right_eq : splitChild? row21995Orientation.signs box21995_14_gram149_right 0 0 0 5 (193216745072153) true = box21995_14_gram157_right := by decide +kernel

private def box21995_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram157_left.bind (run row21995Orientation.signs 12 0x908382537032b6903210a3b898b38053b351b05121505310))).map Grid.toRows)
private def box21995_14_gram158_run0 : Option (Grid 12) := box21995_14_gram158_run0Rows.map Grid.ofRows
private theorem box21995_14_gram158_run0_eq : (box21995_14_gram157_left.bind (run row21995Orientation.signs 12 0x908382537032b6903210a3b898b38053b351b05121505310)) = box21995_14_gram158_run0 := by decide +kernel

private theorem box21995_14_gram158_run : box21995_14_gram157_left.bind (run row21995Orientation.signs 12 0x908382537032b6903210a3b898b38053b351b05121505310) = box21995_14_gram158_run0 :=
  box21995_14_gram158_run0_eq

private def box21995_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram158_run0 0 0 1 11 (90951561268147) false).map Grid.toRows)
private def box21995_14_gram158_left : Option (Grid 12) := box21995_14_gram158_leftRows.map Grid.ofRows
private theorem box21995_14_gram158_left_eq : splitChild? row21995Orientation.signs box21995_14_gram158_run0 0 0 1 11 (90951561268147) false = box21995_14_gram158_left := by decide +kernel

private def box21995_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram158_run0 0 0 1 11 (90951561268147) true).map Grid.toRows)
private def box21995_14_gram158_right : Option (Grid 12) := box21995_14_gram158_rightRows.map Grid.ofRows
private theorem box21995_14_gram158_right_eq : splitChild? row21995Orientation.signs box21995_14_gram158_run0 0 0 1 11 (90951561268147) true = box21995_14_gram158_right := by decide +kernel

private def box21995_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram158_left.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b3849392839083a8b261b2a13240b14351a6b043b0b4a0b690b4609460a3b898b3a2b382b3a0b39083a3b254b140b1b690b460b310a3b898b3a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram159_run0 : Option (Grid 12) := box21995_14_gram159_run0Rows.map Grid.ofRows
private theorem box21995_14_gram159_run0_eq : (box21995_14_gram158_left.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b3849392839083a8b261b2a13240b14351a6b043b0b4a0b690b4609460a3b898b3a2b382b3a0b39083a3b254b140b1b690b460b310a3b898b3a8b2a0b2b351b251b051)) = box21995_14_gram159_run0 := by decide +kernel

private def box21995_14_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram159_run0.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b38493))).map Grid.toRows)
private def box21995_14_gram159_run32 : Option (Grid 12) := box21995_14_gram159_run32Rows.map Grid.ofRows
private theorem box21995_14_gram159_run32_eq : (box21995_14_gram159_run0.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b38493)) = box21995_14_gram159_run32 := by decide +kernel

private def box21995_14_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram159_run32.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0))).map Grid.toRows)
private def box21995_14_gram159_run64 : Option (Grid 12) := box21995_14_gram159_run64Rows.map Grid.ofRows
private theorem box21995_14_gram159_run64_eq : (box21995_14_gram159_run32.bind (run row21995Orientation.signs 32 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0)) = box21995_14_gram159_run64 := by decide +kernel

private def box21995_14_gram159_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram159_run64.bind (run row21995Orientation.signs 3 0xa24343214296))).map Grid.toRows)
private def box21995_14_gram159_run96 : Option (Grid 12) := box21995_14_gram159_run96Rows.map Grid.ofRows
private theorem box21995_14_gram159_run96_eq : (box21995_14_gram159_run64.bind (run row21995Orientation.signs 3 0xa24343214296)) = box21995_14_gram159_run96 := by decide +kernel

private theorem box21995_14_gram159_run : box21995_14_gram158_left.bind (run row21995Orientation.signs 99 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b3849392839083a8b261b2a13240b14351a6b043b0b4a0b690b4609460a3b898b3a2b382b3a0b39083a3b254b140b1b690b460b310a3b898b3a8b2a0b2b351b251b051) = box21995_14_gram159_run96 :=
  run_from_eq row21995Orientation.signs 32 67 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b3849392839083a8b261b2a13240b14351a6b043b0b4a0b690b4609460a3b898b3a2b382b3a0b39083a3b254b140b1b690b460b310a3b898b3a8b2a0b2b351b251b051 box21995_14_gram159_run0_eq (run_from_eq row21995Orientation.signs 32 35 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b38493 box21995_14_gram159_run32_eq (run_from_eq row21995Orientation.signs 32 3 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0 box21995_14_gram159_run64_eq (box21995_14_gram159_run96_eq)))

def box21995_14_gram159 : Tree 12 := .close 99 0xa2434321429692a3a253a243a342a5b142b1b481432194b0a24084ba4296a1b4a253a342a5b142b1a0b140b1b481432194b0b4a0b490946084ba4296a1b440b1435194b0b4a0b490946054b140b194b0b4a0b460a0b340b1b4a0b460a3b8a1b8a83240b1849194b0a3b0b4a0b4609460a0b3a0b140b191b0b4a0b690b460a3b8a164a0b3849392839083a8b261b2a13240b14351a6b043b0b4a0b690b4609460a3b898b3a2b382b3a0b39083a3b254b140b1b690b460b310a3b898b3a8b2a0b2b351b251b051
private theorem box21995_14_gram159_checked : box21995_14_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram158_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram159_run (by decide +kernel)

private def box21995_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram158_right.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a1649083a8b2a6b098b382b3a0b361b2a132b690b310a3b87385a2b3a8b2a3b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram160_run0 : Option (Grid 12) := box21995_14_gram160_run0Rows.map Grid.ofRows
private theorem box21995_14_gram160_run0_eq : (box21995_14_gram158_right.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a1649083a8b2a6b098b382b3a0b361b2a132b690b310a3b87385a2b3a8b2a3b2a0b285b1b351b251b051)) = box21995_14_gram160_run0 := by decide +kernel

private def box21995_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram160_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1))).map Grid.toRows)
private def box21995_14_gram160_run32 : Option (Grid 12) := box21995_14_gram160_run32Rows.map Grid.ofRows
private theorem box21995_14_gram160_run32_eq : (box21995_14_gram160_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1)) = box21995_14_gram160_run32 := by decide +kernel

private def box21995_14_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram160_run32.bind (run row21995Orientation.signs 3 0xa164a0b140b1))).map Grid.toRows)
private def box21995_14_gram160_run64 : Option (Grid 12) := box21995_14_gram160_run64Rows.map Grid.ofRows
private theorem box21995_14_gram160_run64_eq : (box21995_14_gram160_run32.bind (run row21995Orientation.signs 3 0xa164a0b140b1)) = box21995_14_gram160_run64 := by decide +kernel

private theorem box21995_14_gram160_run : box21995_14_gram158_right.bind (run row21995Orientation.signs 67 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a1649083a8b2a6b098b382b3a0b361b2a132b690b310a3b87385a2b3a8b2a3b2a0b285b1b351b251b051) = box21995_14_gram160_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a1649083a8b2a6b098b382b3a0b361b2a132b690b310a3b87385a2b3a8b2a3b2a0b285b1b351b251b051 box21995_14_gram160_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1 box21995_14_gram160_run32_eq (box21995_14_gram160_run64_eq))

private def box21995_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram160_run64 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram160_left : Option (Grid 12) := box21995_14_gram160_leftRows.map Grid.ofRows
private theorem box21995_14_gram160_left_eq : splitChild? row21995Orientation.signs box21995_14_gram160_run64 0 0 0 5 (190531298960428) false = box21995_14_gram160_left := by decide +kernel

private def box21995_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram160_run64 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram160_right : Option (Grid 12) := box21995_14_gram160_rightRows.map Grid.ofRows
private theorem box21995_14_gram160_right_eq : splitChild? row21995Orientation.signs box21995_14_gram160_run64 0 0 0 5 (190531298960428) true = box21995_14_gram160_right := by decide +kernel

private def box21995_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram160_left.bind (run row21995Orientation.signs 32 0x219661a49283825361b2a132a2b1a271a321a6b091b0b690b6407120321071baa3b8a1b8a16498b3a0b390838153805361b260b2b732a0b140b1b351b251b051a6b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_14_gram161_run0 : Option (Grid 12) := box21995_14_gram161_run0Rows.map Grid.ofRows
private theorem box21995_14_gram161_run0_eq : (box21995_14_gram160_left.bind (run row21995Orientation.signs 32 0x219661a49283825361b2a132a2b1a271a321a6b091b0b690b6407120321071baa3b8a1b8a16498b3a0b390838153805361b260b2b732a0b140b1b351b251b051a6b0b4a0b460325021505310)) = box21995_14_gram161_run0 := by decide +kernel

private def box21995_14_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram161_run0.bind (run row21995Orientation.signs 6 0x219661a49283825361b2a132))).map Grid.toRows)
private def box21995_14_gram161_run32 : Option (Grid 12) := box21995_14_gram161_run32Rows.map Grid.ofRows
private theorem box21995_14_gram161_run32_eq : (box21995_14_gram161_run0.bind (run row21995Orientation.signs 6 0x219661a49283825361b2a132)) = box21995_14_gram161_run32 := by decide +kernel

private theorem box21995_14_gram161_run : box21995_14_gram160_left.bind (run row21995Orientation.signs 38 0x219661a49283825361b2a132a2b1a271a321a6b091b0b690b6407120321071baa3b8a1b8a16498b3a0b390838153805361b260b2b732a0b140b1b351b251b051a6b0b4a0b460325021505310) = box21995_14_gram161_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x219661a49283825361b2a132a2b1a271a321a6b091b0b690b6407120321071baa3b8a1b8a16498b3a0b390838153805361b260b2b732a0b140b1b351b251b051a6b0b4a0b460325021505310 box21995_14_gram161_run0_eq (box21995_14_gram161_run32_eq)

def box21995_14_gram161 : Tree 12 := .close 38 0x219661a49283825361b2a132a2b1a271a321a6b091b0b690b6407120321071baa3b8a1b8a16498b3a0b390838153805361b260b2b732a0b140b1b351b251b051a6b0b4a0b460325021505310
private theorem box21995_14_gram161_checked : box21995_14_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram160_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram161_run (by decide +kernel)

private def box21995_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram160_right.bind (run row21995Orientation.signs 32 0x219661a49264a132a271a231a321a6b094b092b091b0b4a0b690712071baa3b8a1b8a164a0b390838153805361b260b2b73242b1a0b1b351b251b051a6b09460325021505310))).map Grid.toRows)
private def box21995_14_gram162_run0 : Option (Grid 12) := box21995_14_gram162_run0Rows.map Grid.ofRows
private theorem box21995_14_gram162_run0_eq : (box21995_14_gram160_right.bind (run row21995Orientation.signs 32 0x219661a49264a132a271a231a321a6b094b092b091b0b4a0b690712071baa3b8a1b8a164a0b390838153805361b260b2b73242b1a0b1b351b251b051a6b09460325021505310)) = box21995_14_gram162_run0 := by decide +kernel

private def box21995_14_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram162_run0.bind (run row21995Orientation.signs 3 0x219661a49264))).map Grid.toRows)
private def box21995_14_gram162_run32 : Option (Grid 12) := box21995_14_gram162_run32Rows.map Grid.ofRows
private theorem box21995_14_gram162_run32_eq : (box21995_14_gram162_run0.bind (run row21995Orientation.signs 3 0x219661a49264)) = box21995_14_gram162_run32 := by decide +kernel

private theorem box21995_14_gram162_run : box21995_14_gram160_right.bind (run row21995Orientation.signs 35 0x219661a49264a132a271a231a321a6b094b092b091b0b4a0b690712071baa3b8a1b8a164a0b390838153805361b260b2b73242b1a0b1b351b251b051a6b09460325021505310) = box21995_14_gram162_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x219661a49264a132a271a231a321a6b094b092b091b0b4a0b690712071baa3b8a1b8a164a0b390838153805361b260b2b73242b1a0b1b351b251b051a6b09460325021505310 box21995_14_gram162_run0_eq (box21995_14_gram162_run32_eq)

def box21995_14_gram162 : Tree 12 := .close 35 0x219661a49264a132a271a231a321a6b094b092b091b0b4a0b690712071baa3b8a1b8a164a0b390838153805361b260b2b73242b1a0b1b351b251b051a6b09460325021505310
private theorem box21995_14_gram162_checked : box21995_14_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram160_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram162_run (by decide +kernel)

def box21995_14_gram160 : Tree 12 := .split 67 0xa164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a1649083a8b2a6b098b382b3a0b361b2a132b690b310a3b87385a2b3a8b2a3b2a0b285b1b351b251b051 0 5 (190531298960428) box21995_14_gram161 box21995_14_gram162
private theorem box21995_14_gram160_checked : box21995_14_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram160_run box21995_14_gram160_left_eq box21995_14_gram160_right_eq box21995_14_gram161_checked box21995_14_gram162_checked

def box21995_14_gram158 : Tree 12 := .split 12 0x908382537032b6903210a3b898b38053b351b05121505310 1 11 (90951561268147) box21995_14_gram159 box21995_14_gram160
private theorem box21995_14_gram158_checked : box21995_14_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram158_run box21995_14_gram158_left_eq box21995_14_gram158_right_eq box21995_14_gram159_checked box21995_14_gram160_checked

private def box21995_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram157_right.bind (run row21995Orientation.signs 15 0xb690a3b890838253b310321098b38053a8b280b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram163_run0 : Option (Grid 12) := box21995_14_gram163_run0Rows.map Grid.ofRows
private theorem box21995_14_gram163_run0_eq : (box21995_14_gram157_right.bind (run row21995Orientation.signs 15 0xb690a3b890838253b310321098b38053a8b280b1b351b251b05121505310)) = box21995_14_gram163_run0 := by decide +kernel

private theorem box21995_14_gram163_run : box21995_14_gram157_right.bind (run row21995Orientation.signs 15 0xb690a3b890838253b310321098b38053a8b280b1b351b251b05121505310) = box21995_14_gram163_run0 :=
  box21995_14_gram163_run0_eq

private def box21995_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram163_run0 0 0 1 11 (90951561268147) false).map Grid.toRows)
private def box21995_14_gram163_left : Option (Grid 12) := box21995_14_gram163_leftRows.map Grid.ofRows
private theorem box21995_14_gram163_left_eq : splitChild? row21995Orientation.signs box21995_14_gram163_run0 0 0 1 11 (90951561268147) false = box21995_14_gram163_left := by decide +kernel

private def box21995_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram163_run0 0 0 1 11 (90951561268147) true).map Grid.toRows)
private def box21995_14_gram163_right : Option (Grid 12) := box21995_14_gram163_rightRows.map Grid.ofRows
private theorem box21995_14_gram163_right_eq : splitChild? row21995Orientation.signs box21995_14_gram163_run0 0 0 1 11 (90951561268147) true = box21995_14_gram163_right := by decide +kernel

private def box21995_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram163_left.bind (run row21995Orientation.signs 32 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b094b091b061b0b4a0b690b490946084baa3b898b3a0b38493908340b143b0b4a0b4609460b310a3b8a1b598b3a5b3a0b3a8b2a3b2a0b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram164_run0 : Option (Grid 12) := box21995_14_gram164_run0Rows.map Grid.ofRows
private theorem box21995_14_gram164_run0_eq : (box21995_14_gram163_left.bind (run row21995Orientation.signs 32 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b094b091b061b0b4a0b690b490946084baa3b898b3a0b38493908340b143b0b4a0b4609460b310a3b8a1b598b3a5b3a0b3a8b2a3b2a0b240b1b351b251b051b460)) = box21995_14_gram164_run0 := by decide +kernel

private def box21995_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram164_run0.bind (run row21995Orientation.signs 32 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b0))).map Grid.toRows)
private def box21995_14_gram164_run32 : Option (Grid 12) := box21995_14_gram164_run32Rows.map Grid.ofRows
private theorem box21995_14_gram164_run32_eq : (box21995_14_gram164_run0.bind (run row21995Orientation.signs 32 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b0)) = box21995_14_gram164_run32 := by decide +kernel

private def box21995_14_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram164_run32.bind (run row21995Orientation.signs 12 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460))).map Grid.toRows)
private def box21995_14_gram164_run64 : Option (Grid 12) := box21995_14_gram164_run64Rows.map Grid.ofRows
private theorem box21995_14_gram164_run64_eq : (box21995_14_gram164_run32.bind (run row21995Orientation.signs 12 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460)) = box21995_14_gram164_run64 := by decide +kernel

private theorem box21995_14_gram164_run : box21995_14_gram163_left.bind (run row21995Orientation.signs 76 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b094b091b061b0b4a0b690b490946084baa3b898b3a0b38493908340b143b0b4a0b4609460b310a3b8a1b598b3a5b3a0b3a8b2a3b2a0b240b1b351b251b051b460) = box21995_14_gram164_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b094b091b061b0b4a0b690b490946084baa3b898b3a0b38493908340b143b0b4a0b4609460b310a3b8a1b598b3a5b3a0b3a8b2a3b2a0b240b1b351b251b051b460 box21995_14_gram164_run0_eq (run_from_eq row21995Orientation.signs 32 12 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b0 box21995_14_gram164_run32_eq (box21995_14_gram164_run64_eq))

def box21995_14_gram164 : Tree 12 := .close 76 0x926492a342a3a253a243a342a5b1a231432194b0b4a09460a2404296a1b4a0b342b1a0b140b1435194b0b4a0b4909460a3b8a1b8a164a85484b154b140b1b4a0b4909460a2b3a0b3928390838153a53285b140b18491a6b094b091b061b0b4a0b690b490946084baa3b898b3a0b38493908340b143b0b4a0b4609460b310a3b8a1b598b3a5b3a0b3a8b2a3b2a0b240b1b351b251b051b460
private theorem box21995_14_gram164_checked : box21995_14_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram163_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram164_run (by decide +kernel)

private def box21995_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram163_right.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153a53285b140b1a1b091b0b4a0b460a3b898b3a0b3849340b1435143b0b4a0b690b4609460b310a3b8a0b38153a8b2a3b2a0b285b154b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram165_run0 : Option (Grid 12) := box21995_14_gram165_run0Rows.map Grid.ofRows
private theorem box21995_14_gram165_run0_eq : (box21995_14_gram163_right.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153a53285b140b1a1b091b0b4a0b460a3b898b3a0b3849340b1435143b0b4a0b690b4609460b310a3b8a0b38153a8b2a3b2a0b285b154b140b1b351b251b051b460)) = box21995_14_gram165_run0 := by decide +kernel

private def box21995_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram165_run0.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153))).map Grid.toRows)
private def box21995_14_gram165_run32 : Option (Grid 12) := box21995_14_gram165_run32Rows.map Grid.ofRows
private theorem box21995_14_gram165_run32_eq : (box21995_14_gram165_run0.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153)) = box21995_14_gram165_run32 := by decide +kernel

private def box21995_14_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram165_run32.bind (run row21995Orientation.signs 31 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4))).map Grid.toRows)
private def box21995_14_gram165_run64 : Option (Grid 12) := box21995_14_gram165_run64Rows.map Grid.ofRows
private theorem box21995_14_gram165_run64_eq : (box21995_14_gram165_run32.bind (run row21995Orientation.signs 31 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4)) = box21995_14_gram165_run64 := by decide +kernel

private theorem box21995_14_gram165_run : box21995_14_gram163_right.bind (run row21995Orientation.signs 95 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153a53285b140b1a1b091b0b4a0b460a3b898b3a0b3849340b1435143b0b4a0b690b4609460b310a3b8a0b38153a8b2a3b2a0b285b154b140b1b351b251b051b460) = box21995_14_gram165_run64 :=
  run_from_eq row21995Orientation.signs 32 63 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153a53285b140b1a1b091b0b4a0b460a3b898b3a0b3849340b1435143b0b4a0b690b4609460b310a3b8a0b38153a8b2a3b2a0b285b154b140b1b351b251b051b460 box21995_14_gram165_run0_eq (run_from_eq row21995Orientation.signs 32 31 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153 box21995_14_gram165_run32_eq (box21995_14_gram165_run64_eq))

def box21995_14_gram165 : Tree 12 := .close 95 0x5420429654a392a3a253a243a342a5b142b140b1432194b0b4a0b4909460a2404296a1b4a253a342a5b1a0b140b1435194b0b4a0b4909460a1b84296a1b4a0b340b194b0b4a0b4909460a3b8a854a5b3a0b354b140b194b0b4a0b46084baa3b8a84284b142b140b18491b4a0b690b490946084baa2b3a0b3928390838153a53285b140b1a1b091b0b4a0b460a3b898b3a0b3849340b1435143b0b4a0b690b4609460b310a3b8a0b38153a8b2a3b2a0b285b154b140b1b351b251b051b460
private theorem box21995_14_gram165_checked : box21995_14_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram163_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram165_run (by decide +kernel)

def box21995_14_gram163 : Tree 12 := .split 15 0xb690a3b890838253b310321098b38053a8b280b1b351b251b05121505310 1 11 (90951561268147) box21995_14_gram164 box21995_14_gram165
private theorem box21995_14_gram163_checked : box21995_14_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram157_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram163_run box21995_14_gram163_left_eq box21995_14_gram163_right_eq box21995_14_gram164_checked box21995_14_gram165_checked

def box21995_14_gram157 : Tree 12 := .split 0 0x0 0 5 (193216745072153) box21995_14_gram158 box21995_14_gram163
private theorem box21995_14_gram157_checked : box21995_14_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram149_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram157_run box21995_14_gram157_left_eq box21995_14_gram157_right_eq box21995_14_gram158_checked box21995_14_gram163_checked

def box21995_14_gram149 : Tree 12 := .split 0 0x0 1 11 (88248378702519) box21995_14_gram150 box21995_14_gram157
theorem box21995_14_gram149_checked : box21995_14_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram149_run box21995_14_gram149_left_eq box21995_14_gram149_right_eq box21995_14_gram150_checked box21995_14_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
