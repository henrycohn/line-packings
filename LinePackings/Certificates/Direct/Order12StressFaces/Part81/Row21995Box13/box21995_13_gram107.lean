module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_13_gram107_run : box21995_13_gram106_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram106_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram106_left

private def box21995_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram106_left 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box21995_13_gram107_left : Option (Grid 12) := box21995_13_gram107_leftRows.map Grid.ofRows
private theorem box21995_13_gram107_left_eq : splitChild? row21995Orientation.signs box21995_13_gram106_left 0 0 0 5 (198219201960087) false = box21995_13_gram107_left := by decide +kernel

private def box21995_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram106_left 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box21995_13_gram107_right : Option (Grid 12) := box21995_13_gram107_rightRows.map Grid.ofRows
private theorem box21995_13_gram107_right_eq : splitChild? row21995Orientation.signs box21995_13_gram106_left 0 0 0 5 (198219201960087) true = box21995_13_gram107_right := by decide +kernel

private def box21995_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram107_left.bind (run row21995Orientation.signs 4 0x3210805321505310))).map Grid.toRows)
private def box21995_13_gram108_run0 : Option (Grid 12) := box21995_13_gram108_run0Rows.map Grid.ofRows
private theorem box21995_13_gram108_run0_eq : (box21995_13_gram107_left.bind (run row21995Orientation.signs 4 0x3210805321505310)) = box21995_13_gram108_run0 := by decide +kernel

private theorem box21995_13_gram108_run : box21995_13_gram107_left.bind (run row21995Orientation.signs 4 0x3210805321505310) = box21995_13_gram108_run0 :=
  box21995_13_gram108_run0_eq

private def box21995_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram108_run0 0 0 1 11 (76916731102026) false).map Grid.toRows)
private def box21995_13_gram108_left : Option (Grid 12) := box21995_13_gram108_leftRows.map Grid.ofRows
private theorem box21995_13_gram108_left_eq : splitChild? row21995Orientation.signs box21995_13_gram108_run0 0 0 1 11 (76916731102026) false = box21995_13_gram108_left := by decide +kernel

private def box21995_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram108_run0 0 0 1 11 (76916731102026) true).map Grid.toRows)
private def box21995_13_gram108_right : Option (Grid 12) := box21995_13_gram108_rightRows.map Grid.ofRows
private theorem box21995_13_gram108_right_eq : splitChild? row21995Orientation.signs box21995_13_gram108_run0 0 0 1 11 (76916731102026) true = box21995_13_gram108_right := by decide +kernel

private def box21995_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram108_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a040b1b4a0b46040b1b4a0b690b4609083a0b1a1b8a1b598b3a532a132b310a3b8a8b2a3b2a0b2a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram109_run0 : Option (Grid 12) := box21995_13_gram109_run0Rows.map Grid.ofRows
private theorem box21995_13_gram109_run0_eq : (box21995_13_gram108_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a040b1b4a0b46040b1b4a0b690b4609083a0b1a1b8a1b598b3a532a132b310a3b8a8b2a3b2a0b2a2b180b1b351b251b051)) = box21995_13_gram109_run0 := by decide +kernel

private def box21995_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram109_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b460849340b1))).map Grid.toRows)
private def box21995_13_gram109_run32 : Option (Grid 12) := box21995_13_gram109_run32Rows.map Grid.ofRows
private theorem box21995_13_gram109_run32_eq : (box21995_13_gram109_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b460849340b1)) = box21995_13_gram109_run32 := by decide +kernel

private theorem box21995_13_gram109_run : box21995_13_gram108_left.bind (run row21995Orientation.signs 40 0x40b1b4a0b46040b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a040b1b4a0b46040b1b4a0b690b4609083a0b1a1b8a1b598b3a532a132b310a3b8a8b2a3b2a0b2a2b180b1b351b251b051) = box21995_13_gram109_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x40b1b4a0b46040b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a040b1b4a0b46040b1b4a0b690b4609083a0b1a1b8a1b598b3a532a132b310a3b8a8b2a3b2a0b2a2b180b1b351b251b051 box21995_13_gram109_run0_eq (box21995_13_gram109_run32_eq)

private def box21995_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram109_run32 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram109_left : Option (Grid 12) := box21995_13_gram109_leftRows.map Grid.ofRows
private theorem box21995_13_gram109_left_eq : splitChild? row21995Orientation.signs box21995_13_gram109_run32 0 0 0 5 (192848810022344) false = box21995_13_gram109_left := by decide +kernel

private def box21995_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram109_run32 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram109_right : Option (Grid 12) := box21995_13_gram109_rightRows.map Grid.ofRows
private theorem box21995_13_gram109_right_eq : splitChild? row21995Orientation.signs box21995_13_gram109_run32 0 0 0 5 (192848810022344) true = box21995_13_gram109_right := by decide +kernel

private def box21995_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram109_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a8b4a1b481b4a8b184b1b481b4a0b490946084ba908340b1b4a0b490946098b39083a0b140b1849191b0b4a0b4909460b310a1b8a1b498b390838053a8b2b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram110_run0 : Option (Grid 12) := box21995_13_gram110_run0Rows.map Grid.ofRows
private theorem box21995_13_gram110_run0_eq : (box21995_13_gram109_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a8b4a1b481b4a8b184b1b481b4a0b490946084ba908340b1b4a0b490946098b39083a0b140b1849191b0b4a0b4909460b310a1b8a1b498b390838053a8b2b351b251b05121505310)) = box21995_13_gram110_run0 := by decide +kernel

private def box21995_13_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram110_run0.bind (run row21995Orientation.signs 7 0x803181baa1b8a8b4a1b481b4a8b1))).map Grid.toRows)
private def box21995_13_gram110_run32 : Option (Grid 12) := box21995_13_gram110_run32Rows.map Grid.ofRows
private theorem box21995_13_gram110_run32_eq : (box21995_13_gram110_run0.bind (run row21995Orientation.signs 7 0x803181baa1b8a8b4a1b481b4a8b1)) = box21995_13_gram110_run32 := by decide +kernel

private theorem box21995_13_gram110_run : box21995_13_gram109_left.bind (run row21995Orientation.signs 39 0x803181baa1b8a8b4a1b481b4a8b184b1b481b4a0b490946084ba908340b1b4a0b490946098b39083a0b140b1849191b0b4a0b4909460b310a1b8a1b498b390838053a8b2b351b251b05121505310) = box21995_13_gram110_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x803181baa1b8a8b4a1b481b4a8b184b1b481b4a0b490946084ba908340b1b4a0b490946098b39083a0b140b1849191b0b4a0b4909460b310a1b8a1b498b390838053a8b2b351b251b05121505310 box21995_13_gram110_run0_eq (box21995_13_gram110_run32_eq)

def box21995_13_gram110 : Tree 12 := .close 39 0x803181baa1b8a8b4a1b481b4a8b184b1b481b4a0b490946084ba908340b1b4a0b490946098b39083a0b140b1849191b0b4a0b4909460b310a1b8a1b498b390838053a8b2b351b251b05121505310
private theorem box21995_13_gram110_checked : box21995_13_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram110_run (by decide +kernel)

private def box21995_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram109_right.bind (run row21995Orientation.signs 32 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490946084baa16498b3a0b39083825340b18491a6b091b061b0b4a0b690b4909460b3103210a3b898b390838053a8b2a0b140b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_13_gram111_run0 : Option (Grid 12) := box21995_13_gram111_run0Rows.map Grid.ofRows
private theorem box21995_13_gram111_run0_eq : (box21995_13_gram109_right.bind (run row21995Orientation.signs 32 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490946084baa16498b3a0b39083825340b18491a6b091b061b0b4a0b690b4909460b3103210a3b898b390838053a8b2a0b140b1b351b251b051b4a0b46021505310)) = box21995_13_gram111_run0 := by decide +kernel

private def box21995_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram111_run0.bind (run row21995Orientation.signs 15 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490))).map Grid.toRows)
private def box21995_13_gram111_run32 : Option (Grid 12) := box21995_13_gram111_run32Rows.map Grid.ofRows
private theorem box21995_13_gram111_run32_eq : (box21995_13_gram111_run0.bind (run row21995Orientation.signs 15 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490)) = box21995_13_gram111_run32 := by decide +kernel

private theorem box21995_13_gram111_run : box21995_13_gram109_right.bind (run row21995Orientation.signs 47 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490946084baa16498b3a0b39083825340b18491a6b091b061b0b4a0b690b4909460b3103210a3b898b390838053a8b2a0b140b1b351b251b051b4a0b46021505310) = box21995_13_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490946084baa16498b3a0b39083825340b18491a6b091b061b0b4a0b690b4909460b3103210a3b898b390838053a8b2a0b140b1b351b251b051b4a0b46021505310 box21995_13_gram111_run0_eq (box21995_13_gram111_run32_eq)

def box21995_13_gram111 : Tree 12 := .close 47 0x8241823184ba81baa1b84296a8b4a1b481b49283a8b184b194b0b4a0b490946084baa16498b3a0b39083825340b18491a6b091b061b0b4a0b690b4909460b3103210a3b898b390838053a8b2a0b140b1b351b251b051b4a0b46021505310
private theorem box21995_13_gram111_checked : box21995_13_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram111_run (by decide +kernel)

def box21995_13_gram109 : Tree 12 := .split 40 0x40b1b4a0b46040b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a040b1b4a0b46040b1b4a0b690b4609083a0b1a1b8a1b598b3a532a132b310a3b8a8b2a3b2a0b2a2b180b1b351b251b051 0 5 (192848810022344) box21995_13_gram110 box21995_13_gram111
private theorem box21995_13_gram109_checked : box21995_13_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram109_run box21995_13_gram109_left_eq box21995_13_gram109_right_eq box21995_13_gram110_checked box21995_13_gram111_checked

private def box21995_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram108_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051))).map Grid.toRows)
private def box21995_13_gram112_run0 : Option (Grid 12) := box21995_13_gram112_run0Rows.map Grid.ofRows
private theorem box21995_13_gram112_run0_eq : (box21995_13_gram108_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051)) = box21995_13_gram112_run0 := by decide +kernel

private theorem box21995_13_gram112_run : box21995_13_gram108_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051) = box21995_13_gram112_run0 :=
  box21995_13_gram112_run0_eq

private def box21995_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram112_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram112_left : Option (Grid 12) := box21995_13_gram112_leftRows.map Grid.ofRows
private theorem box21995_13_gram112_left_eq : splitChild? row21995Orientation.signs box21995_13_gram112_run0 0 0 0 5 (192848810022344) false = box21995_13_gram112_left := by decide +kernel

private def box21995_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram112_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram112_right : Option (Grid 12) := box21995_13_gram112_rightRows.map Grid.ofRows
private theorem box21995_13_gram112_right_eq : splitChild? row21995Orientation.signs box21995_13_gram112_run0 0 0 0 5 (192848810022344) true = box21995_13_gram112_right := by decide +kernel

private def box21995_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram112_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b140b14391a6b091b0b4a0b690b4909460a3b8a1b598b3a0b390838253b3103210a3b8a1b898b38053a8b2a3b2a0b2a532a132a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram113_run0 : Option (Grid 12) := box21995_13_gram113_run0Rows.map Grid.ofRows
private theorem box21995_13_gram113_run0_eq : (box21995_13_gram112_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b140b14391a6b091b0b4a0b690b4909460a3b8a1b598b3a0b390838253b3103210a3b8a1b898b38053a8b2a3b2a0b2a532a132a2b1b351b251b051325021505310)) = box21995_13_gram113_run0 := by decide +kernel

private def box21995_13_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram113_run0.bind (run row21995Orientation.signs 32 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b1))).map Grid.toRows)
private def box21995_13_gram113_run32 : Option (Grid 12) := box21995_13_gram113_run32Rows.map Grid.ofRows
private theorem box21995_13_gram113_run32_eq : (box21995_13_gram113_run0.bind (run row21995Orientation.signs 32 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b1)) = box21995_13_gram113_run32 := by decide +kernel

private def box21995_13_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram113_run32.bind (run row21995Orientation.signs 9 0x853181baa1b8a1b481b4a8b184b1b481b490))).map Grid.toRows)
private def box21995_13_gram113_run64 : Option (Grid 12) := box21995_13_gram113_run64Rows.map Grid.ofRows
private theorem box21995_13_gram113_run64_eq : (box21995_13_gram113_run32.bind (run row21995Orientation.signs 9 0x853181baa1b8a1b481b4a8b184b1b481b490)) = box21995_13_gram113_run64 := by decide +kernel

private theorem box21995_13_gram113_run : box21995_13_gram112_left.bind (run row21995Orientation.signs 73 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b140b14391a6b091b0b4a0b690b4909460a3b8a1b598b3a0b390838253b3103210a3b8a1b898b38053a8b2a3b2a0b2a532a132a2b1b351b251b051325021505310) = box21995_13_gram113_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b140b14391a6b091b0b4a0b690b4909460a3b8a1b598b3a0b390838253b3103210a3b8a1b898b38053a8b2a3b2a0b2a532a132a2b1b351b251b051325021505310 box21995_13_gram113_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b1 box21995_13_gram113_run32_eq (box21995_13_gram113_run64_eq))

def box21995_13_gram113 : Tree 12 := .close 73 0x853181baa1b8a1b481b4a8b184b1b481b490946084ba81baa1b8a1b440b1b481b46084baa8b184b140b194b0b4a0b460a164a0b340b1849161b0b4a0b690b4609460a3b8a0b38493908343a2a832a2b142b140b14391a6b091b0b4a0b690b4909460a3b8a1b598b3a0b390838253b3103210a3b8a1b898b38053a8b2a3b2a0b2a532a132a2b1b351b251b051325021505310
private theorem box21995_13_gram113_checked : box21995_13_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram113_run (by decide +kernel)

private def box21995_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram112_right.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3849390838253805343a285b1a2b142b140b1439191b0b4a0b4909460b3103210a3b8a1b8a1b598b3a5b3a0b390838053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram114_run0 : Option (Grid 12) := box21995_13_gram114_run0Rows.map Grid.ofRows
private theorem box21995_13_gram114_run0_eq : (box21995_13_gram112_right.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3849390838253805343a285b1a2b142b140b1439191b0b4a0b4909460b3103210a3b8a1b8a1b598b3a5b3a0b390838053a8b2a3b2a0b2b351b251b05121505310)) = box21995_13_gram114_run0 := by decide +kernel

private def box21995_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram114_run0.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3))).map Grid.toRows)
private def box21995_13_gram114_run32 : Option (Grid 12) := box21995_13_gram114_run32Rows.map Grid.ofRows
private theorem box21995_13_gram114_run32_eq : (box21995_13_gram114_run0.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3)) = box21995_13_gram114_run32 := by decide +kernel

private def box21995_13_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram114_run32.bind (run row21995Orientation.signs 8 0x8431432184ba81ba43b8a1b84296a8b4))).map Grid.toRows)
private def box21995_13_gram114_run64 : Option (Grid 12) := box21995_13_gram114_run64Rows.map Grid.ofRows
private theorem box21995_13_gram114_run64_eq : (box21995_13_gram114_run32.bind (run row21995Orientation.signs 8 0x8431432184ba81ba43b8a1b84296a8b4)) = box21995_13_gram114_run64 := by decide +kernel

private theorem box21995_13_gram114_run : box21995_13_gram112_right.bind (run row21995Orientation.signs 72 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3849390838253805343a285b1a2b142b140b1439191b0b4a0b4909460b3103210a3b8a1b8a1b598b3a5b3a0b390838053a8b2a3b2a0b2b351b251b05121505310) = box21995_13_gram114_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3849390838253805343a285b1a2b142b140b1439191b0b4a0b4909460b3103210a3b8a1b8a1b598b3a5b3a0b390838053a8b2a3b2a0b2b351b251b05121505310 box21995_13_gram114_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3 box21995_13_gram114_run32_eq (box21995_13_gram114_run64_eq))

def box21995_13_gram114 : Tree 12 := .close 72 0x8431432184ba81ba43b8a1b84296a8b4a1b481b4a8b184b1b48194b0b4a0b490946084ba40b194b0b4a0b4909460a164a0b392839083815340b1849161b0b4a0b690a690b49084909460a3b898b3a0b3849390838253805343a285b1a2b142b140b1439191b0b4a0b4909460b3103210a3b8a1b8a1b598b3a5b3a0b390838053a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_13_gram114_checked : box21995_13_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram114_run (by decide +kernel)

def box21995_13_gram112 : Tree 12 := .split 8 0xa3b898b3b310a8b2a3b2b351b251b051 0 5 (192848810022344) box21995_13_gram113 box21995_13_gram114
private theorem box21995_13_gram112_checked : box21995_13_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram112_run box21995_13_gram112_left_eq box21995_13_gram112_right_eq box21995_13_gram113_checked box21995_13_gram114_checked

def box21995_13_gram108 : Tree 12 := .split 4 0x3210805321505310 1 11 (76916731102026) box21995_13_gram109 box21995_13_gram112
private theorem box21995_13_gram108_checked : box21995_13_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram108_run box21995_13_gram108_left_eq box21995_13_gram108_right_eq box21995_13_gram109_checked box21995_13_gram112_checked

private def box21995_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram107_right.bind (run row21995Orientation.signs 5 0x21538053325021505310))).map Grid.toRows)
private def box21995_13_gram115_run0 : Option (Grid 12) := box21995_13_gram115_run0Rows.map Grid.ofRows
private theorem box21995_13_gram115_run0_eq : (box21995_13_gram107_right.bind (run row21995Orientation.signs 5 0x21538053325021505310)) = box21995_13_gram115_run0 := by decide +kernel

private theorem box21995_13_gram115_run : box21995_13_gram107_right.bind (run row21995Orientation.signs 5 0x21538053325021505310) = box21995_13_gram115_run0 :=
  box21995_13_gram115_run0_eq

private def box21995_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram115_run0 0 0 1 11 (76916731102026) false).map Grid.toRows)
private def box21995_13_gram115_left : Option (Grid 12) := box21995_13_gram115_leftRows.map Grid.ofRows
private theorem box21995_13_gram115_left_eq : splitChild? row21995Orientation.signs box21995_13_gram115_run0 0 0 1 11 (76916731102026) false = box21995_13_gram115_left := by decide +kernel

private def box21995_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram115_run0 0 0 1 11 (76916731102026) true).map Grid.toRows)
private def box21995_13_gram115_right : Option (Grid 12) := box21995_13_gram115_rightRows.map Grid.ofRows
private theorem box21995_13_gram115_right_eq : splitChild? row21995Orientation.signs box21995_13_gram115_run0 0 0 1 11 (76916731102026) true = box21995_13_gram115_right := by decide +kernel

private def box21995_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram115_left.bind (run row21995Orientation.signs 32 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1a0b140b184918451b4a0b4909460a1b48493a3b254b140b143b091b0b4a0b4909460908340b1b4a0b490946098b3a0b1b310a1b8a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram116_run0 : Option (Grid 12) := box21995_13_gram116_run0Rows.map Grid.ofRows
private theorem box21995_13_gram116_run0_eq : (box21995_13_gram115_left.bind (run row21995Orientation.signs 32 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1a0b140b184918451b4a0b4909460a1b48493a3b254b140b143b091b0b4a0b4909460908340b1b4a0b490946098b3a0b1b310a1b8a8b2a0b280b1b351b251b051)) = box21995_13_gram116_run0 := by decide +kernel

private def box21995_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram116_run0.bind (run row21995Orientation.signs 32 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1))).map Grid.toRows)
private def box21995_13_gram116_run32 : Option (Grid 12) := box21995_13_gram116_run32Rows.map Grid.ofRows
private theorem box21995_13_gram116_run32_eq : (box21995_13_gram116_run0.bind (run row21995Orientation.signs 32 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1)) = box21995_13_gram116_run32 := by decide +kernel

private def box21995_13_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram116_run32.bind (run row21995Orientation.signs 3 0x853181baa1b8))).map Grid.toRows)
private def box21995_13_gram116_run64 : Option (Grid 12) := box21995_13_gram116_run64Rows.map Grid.ofRows
private theorem box21995_13_gram116_run64_eq : (box21995_13_gram116_run32.bind (run row21995Orientation.signs 3 0x853181baa1b8)) = box21995_13_gram116_run64 := by decide +kernel

private theorem box21995_13_gram116_run : box21995_13_gram115_left.bind (run row21995Orientation.signs 67 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1a0b140b184918451b4a0b4909460a1b48493a3b254b140b143b091b0b4a0b4909460908340b1b4a0b490946098b3a0b1b310a1b8a8b2a0b280b1b351b251b051) = box21995_13_gram116_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1a0b140b184918451b4a0b4909460a1b48493a3b254b140b143b091b0b4a0b4909460908340b1b4a0b490946098b3a0b1b310a1b8a8b2a0b280b1b351b251b051 box21995_13_gram116_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1 box21995_13_gram116_run32_eq (box21995_13_gram116_run64_eq))

def box21995_13_gram116 : Tree 12 := .close 67 0x853181baa1b881b4a19491a3a8b1b4909460a940a34084baa3b843b8a1b4a094a3549083a532a8b184b154b1a2b1a0b140b1b481435194a0b4909460984084baa1b484b154b1a0b140b184918451b4a0b4909460a1b48493a3b254b140b143b091b0b4a0b4909460908340b1b4a0b490946098b3a0b1b310a1b8a8b2a0b280b1b351b251b051
private theorem box21995_13_gram116_checked : box21995_13_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram116_run (by decide +kernel)

private def box21995_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram115_right.bind (run row21995Orientation.signs 9 0xb6909083a3b898b3a8b280b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram117_run0 : Option (Grid 12) := box21995_13_gram117_run0Rows.map Grid.ofRows
private theorem box21995_13_gram117_run0_eq : (box21995_13_gram115_right.bind (run row21995Orientation.signs 9 0xb6909083a3b898b3a8b280b1b351b251b051)) = box21995_13_gram117_run0 := by decide +kernel

private theorem box21995_13_gram117_run : box21995_13_gram115_right.bind (run row21995Orientation.signs 9 0xb6909083a3b898b3a8b280b1b351b251b051) = box21995_13_gram117_run0 :=
  box21995_13_gram117_run0_eq

private def box21995_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram117_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram117_left : Option (Grid 12) := box21995_13_gram117_leftRows.map Grid.ofRows
private theorem box21995_13_gram117_left_eq : splitChild? row21995Orientation.signs box21995_13_gram117_run0 0 0 0 5 (203589593897830) false = box21995_13_gram117_left := by decide +kernel

private def box21995_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram117_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram117_right : Option (Grid 12) := box21995_13_gram117_rightRows.map Grid.ofRows
private theorem box21995_13_gram117_right_eq : splitChild? row21995Orientation.signs box21995_13_gram117_run0 0 0 0 5 (203589593897830) true = box21995_13_gram117_right := by decide +kernel

private def box21995_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram117_left.bind (run row21995Orientation.signs 32 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690b4909460a3b898b3a0b3908340b161b0b4a0b4909460b3103210a3b898b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b4609460325021505310))).map Grid.toRows)
private def box21995_13_gram118_run0 : Option (Grid 12) := box21995_13_gram118_run0Rows.map Grid.ofRows
private theorem box21995_13_gram118_run0_eq : (box21995_13_gram117_left.bind (run row21995Orientation.signs 32 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690b4909460a3b898b3a0b3908340b161b0b4a0b4909460b3103210a3b898b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b4609460325021505310)) = box21995_13_gram118_run0 := by decide +kernel

private def box21995_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram118_run0.bind (run row21995Orientation.signs 28 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690))).map Grid.toRows)
private def box21995_13_gram118_run32 : Option (Grid 12) := box21995_13_gram118_run32Rows.map Grid.ofRows
private theorem box21995_13_gram118_run32_eq : (box21995_13_gram118_run0.bind (run row21995Orientation.signs 28 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690)) = box21995_13_gram118_run32 := by decide +kernel

private theorem box21995_13_gram118_run : box21995_13_gram117_left.bind (run row21995Orientation.signs 60 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690b4909460a3b898b3a0b3908340b161b0b4a0b4909460b3103210a3b898b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b4609460325021505310) = box21995_13_gram118_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690b4909460a3b898b3a0b3908340b161b0b4a0b4909460b3103210a3b898b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b4609460325021505310 box21995_13_gram118_run0_eq (box21995_13_gram118_run32_eq)

def box21995_13_gram118 : Tree 12 := .close 60 0x219691a461a4a694a96494b091b061b0b4a0a6909460a940a640a1b8a094a164a064a0b392a392839083815385b140b1a6b0b4a094a0b690b4909460a3b898b3a0b3908340b161b0b4a0b4909460b3103210a3b898b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b4609460325021505310
private theorem box21995_13_gram118_checked : box21995_13_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram117_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram118_run (by decide +kernel)

private def box21995_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram117_right.bind (run row21995Orientation.signs 30 0x91a4a16494b091b061b0b4a0b690a6909460a1b890838153805385b140b1b4a098b3a0b38153a8b2a0b240b1b351b251b051b490b460946021505310))).map Grid.toRows)
private def box21995_13_gram119_run0 : Option (Grid 12) := box21995_13_gram119_run0Rows.map Grid.ofRows
private theorem box21995_13_gram119_run0_eq : (box21995_13_gram117_right.bind (run row21995Orientation.signs 30 0x91a4a16494b091b061b0b4a0b690a6909460a1b890838153805385b140b1b4a098b3a0b38153a8b2a0b240b1b351b251b051b490b460946021505310)) = box21995_13_gram119_run0 := by decide +kernel

private theorem box21995_13_gram119_run : box21995_13_gram117_right.bind (run row21995Orientation.signs 30 0x91a4a16494b091b061b0b4a0b690a6909460a1b890838153805385b140b1b4a098b3a0b38153a8b2a0b240b1b351b251b051b490b460946021505310) = box21995_13_gram119_run0 :=
  box21995_13_gram119_run0_eq

def box21995_13_gram119 : Tree 12 := .close 30 0x91a4a16494b091b061b0b4a0b690a6909460a1b890838153805385b140b1b4a098b3a0b38153a8b2a0b240b1b351b251b051b490b460946021505310
private theorem box21995_13_gram119_checked : box21995_13_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram117_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram119_run (by decide +kernel)

def box21995_13_gram117 : Tree 12 := .split 9 0xb6909083a3b898b3a8b280b1b351b251b051 0 5 (203589593897830) box21995_13_gram118 box21995_13_gram119
private theorem box21995_13_gram117_checked : box21995_13_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram117_run box21995_13_gram117_left_eq box21995_13_gram117_right_eq box21995_13_gram118_checked box21995_13_gram119_checked

def box21995_13_gram115 : Tree 12 := .split 5 0x21538053325021505310 1 11 (76916731102026) box21995_13_gram116 box21995_13_gram117
private theorem box21995_13_gram115_checked : box21995_13_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram107_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram115_run box21995_13_gram115_left_eq box21995_13_gram115_right_eq box21995_13_gram116_checked box21995_13_gram117_checked

def box21995_13_gram107 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box21995_13_gram108 box21995_13_gram115
theorem box21995_13_gram107_checked : box21995_13_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram107_run box21995_13_gram107_left_eq box21995_13_gram107_right_eq box21995_13_gram108_checked box21995_13_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
