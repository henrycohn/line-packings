module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_8_gram50_run : box21995_8_gram30_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram30_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram30_right

private def box21995_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram30_right 0 0 1 11 (80006588117722) false).map Grid.toRows)
private def box21995_8_gram50_left : Option (Grid 12) := box21995_8_gram50_leftRows.map Grid.ofRows
private theorem box21995_8_gram50_left_eq : splitChild? row21995Orientation.signs box21995_8_gram30_right 0 0 1 11 (80006588117722) false = box21995_8_gram50_left := by decide +kernel

private def box21995_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram30_right 0 0 1 11 (80006588117722) true).map Grid.toRows)
private def box21995_8_gram50_right : Option (Grid 12) := box21995_8_gram50_rightRows.map Grid.ofRows
private theorem box21995_8_gram50_right_eq : splitChild? row21995Orientation.signs box21995_8_gram30_right 0 0 1 11 (80006588117722) true = box21995_8_gram50_right := by decide +kernel

private theorem box21995_8_gram51_run : box21995_8_gram50_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram50_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram50_left

private def box21995_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram50_left 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram51_left : Option (Grid 12) := box21995_8_gram51_leftRows.map Grid.ofRows
private theorem box21995_8_gram51_left_eq : splitChild? row21995Orientation.signs box21995_8_gram50_left 0 0 0 5 (196362625661373) false = box21995_8_gram51_left := by decide +kernel

private def box21995_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram50_left 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram51_right : Option (Grid 12) := box21995_8_gram51_rightRows.map Grid.ofRows
private theorem box21995_8_gram51_right_eq : splitChild? row21995Orientation.signs box21995_8_gram50_left 0 0 0 5 (196362625661373) true = box21995_8_gram51_right := by decide +kernel

private def box21995_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram51_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_8_gram52_run0 : Option (Grid 12) := box21995_8_gram52_run0Rows.map Grid.ofRows
private theorem box21995_8_gram52_run0_eq : (box21995_8_gram51_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_8_gram52_run0 := by decide +kernel

private theorem box21995_8_gram52_run : box21995_8_gram51_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_8_gram52_run0 :=
  box21995_8_gram52_run0_eq

private def box21995_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram52_run0 0 0 1 11 (74229032745759) false).map Grid.toRows)
private def box21995_8_gram52_left : Option (Grid 12) := box21995_8_gram52_leftRows.map Grid.ofRows
private theorem box21995_8_gram52_left_eq : splitChild? row21995Orientation.signs box21995_8_gram52_run0 0 0 1 11 (74229032745759) false = box21995_8_gram52_left := by decide +kernel

private def box21995_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram52_run0 0 0 1 11 (74229032745759) true).map Grid.toRows)
private def box21995_8_gram52_right : Option (Grid 12) := box21995_8_gram52_rightRows.map Grid.ofRows
private theorem box21995_8_gram52_right_eq : splitChild? row21995Orientation.signs box21995_8_gram52_run0 0 0 1 11 (74229032745759) true = box21995_8_gram52_right := by decide +kernel

private def box21995_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram52_left.bind (run row21995Orientation.signs 32 0xb481b46084ba81baa1b4a8b140b1b4a1b460a16440b1a6b0b4a0a0b161b0b690a1b8a1b49083a132b460a3b898b3a8b2a3b2b690b3108253a0b285b1a2b180b1b251b051))).map Grid.toRows)
private def box21995_8_gram53_run0 : Option (Grid 12) := box21995_8_gram53_run0Rows.map Grid.ofRows
private theorem box21995_8_gram53_run0_eq : (box21995_8_gram52_left.bind (run row21995Orientation.signs 32 0xb481b46084ba81baa1b4a8b140b1b4a1b460a16440b1a6b0b4a0a0b161b0b690a1b8a1b49083a132b460a3b898b3a8b2a3b2b690b3108253a0b285b1a2b180b1b251b051)) = box21995_8_gram53_run0 := by decide +kernel

private def box21995_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram53_run0.bind (run row21995Orientation.signs 2 0xb481b460))).map Grid.toRows)
private def box21995_8_gram53_run32 : Option (Grid 12) := box21995_8_gram53_run32Rows.map Grid.ofRows
private theorem box21995_8_gram53_run32_eq : (box21995_8_gram53_run0.bind (run row21995Orientation.signs 2 0xb481b460)) = box21995_8_gram53_run32 := by decide +kernel

private theorem box21995_8_gram53_run : box21995_8_gram52_left.bind (run row21995Orientation.signs 34 0xb481b46084ba81baa1b4a8b140b1b4a1b460a16440b1a6b0b4a0a0b161b0b690a1b8a1b49083a132b460a3b898b3a8b2a3b2b690b3108253a0b285b1a2b180b1b251b051) = box21995_8_gram53_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb481b46084ba81baa1b4a8b140b1b4a1b460a16440b1a6b0b4a0a0b161b0b690a1b8a1b49083a132b460a3b898b3a8b2a3b2b690b3108253a0b285b1a2b180b1b251b051 box21995_8_gram53_run0_eq (box21995_8_gram53_run32_eq)

def box21995_8_gram53 : Tree 12 := .close 34 0xb481b46084ba81baa1b4a8b140b1b4a1b460a16440b1a6b0b4a0a0b161b0b690a1b8a1b49083a132b460a3b898b3a8b2a3b2b690b3108253a0b285b1a2b180b1b251b051
private theorem box21995_8_gram53_checked : box21995_8_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram53_run (by decide +kernel)

private def box21995_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram52_right.bind (run row21995Orientation.signs 12 0x54b1b460a3b898b3a8b2a3b2b690b310825385b1b251b051))).map Grid.toRows)
private def box21995_8_gram54_run0 : Option (Grid 12) := box21995_8_gram54_run0Rows.map Grid.ofRows
private theorem box21995_8_gram54_run0_eq : (box21995_8_gram52_right.bind (run row21995Orientation.signs 12 0x54b1b460a3b898b3a8b2a3b2b690b310825385b1b251b051)) = box21995_8_gram54_run0 := by decide +kernel

private theorem box21995_8_gram54_run : box21995_8_gram52_right.bind (run row21995Orientation.signs 12 0x54b1b460a3b898b3a8b2a3b2b690b310825385b1b251b051) = box21995_8_gram54_run0 :=
  box21995_8_gram54_run0_eq

private def box21995_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram54_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram54_left : Option (Grid 12) := box21995_8_gram54_leftRows.map Grid.ofRows
private theorem box21995_8_gram54_left_eq : splitChild? row21995Orientation.signs box21995_8_gram54_run0 0 0 0 5 (190987535341605) false = box21995_8_gram54_left := by decide +kernel

private def box21995_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram54_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram54_right : Option (Grid 12) := box21995_8_gram54_rightRows.map Grid.ofRows
private theorem box21995_8_gram54_right_eq : splitChild? row21995Orientation.signs box21995_8_gram54_run0 0 0 0 5 (190987535341605) true = box21995_8_gram54_right := by decide +kernel

private def box21995_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram54_left.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460a3b8a1b861a4a16490838253a832a2b1a0b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b182b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_8_gram55_run0 : Option (Grid 12) := box21995_8_gram55_run0Rows.map Grid.ofRows
private theorem box21995_8_gram55_run0_eq : (box21995_8_gram54_left.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460a3b8a1b861a4a16490838253a832a2b1a0b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b182b1b351b251b0514051325021505310)) = box21995_8_gram55_run0 := by decide +kernel

private def box21995_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram55_run0.bind (run row21995Orientation.signs 13 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460))).map Grid.toRows)
private def box21995_8_gram55_run32 : Option (Grid 12) := box21995_8_gram55_run32Rows.map Grid.ofRows
private theorem box21995_8_gram55_run32_eq : (box21995_8_gram55_run0.bind (run row21995Orientation.signs 13 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460)) = box21995_8_gram55_run32 := by decide +kernel

private theorem box21995_8_gram55_run : box21995_8_gram54_left.bind (run row21995Orientation.signs 45 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460a3b8a1b861a4a16490838253a832a2b1a0b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b182b1b351b251b0514051325021505310) = box21995_8_gram55_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460a3b8a1b861a4a16490838253a832a2b1a0b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b182b1b351b251b0514051325021505310 box21995_8_gram55_run0_eq (box21995_8_gram55_run32_eq)

def box21995_8_gram55 : Tree 12 := .close 45 0x219691a461a4a16492a39283a6b194b091b061b0b4a0b6909460a3b8a1b861a4a16490838253a832a2b1a0b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b182b1b351b251b0514051325021505310
private theorem box21995_8_gram55_checked : box21995_8_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram55_run (by decide +kernel)

private def box21995_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram54_right.bind (run row21995Orientation.signs 24 0xa164a6b161b0b69061a4a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram56_run0 : Option (Grid 12) := box21995_8_gram56_run0Rows.map Grid.ofRows
private theorem box21995_8_gram56_run0_eq : (box21995_8_gram54_right.bind (run row21995Orientation.signs 24 0xa164a6b161b0b69061a4a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310)) = box21995_8_gram56_run0 := by decide +kernel

private theorem box21995_8_gram56_run : box21995_8_gram54_right.bind (run row21995Orientation.signs 24 0xa164a6b161b0b69061a4a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310) = box21995_8_gram56_run0 :=
  box21995_8_gram56_run0_eq

def box21995_8_gram56 : Tree 12 := .close 24 0xa164a6b161b0b69061a4a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310
private theorem box21995_8_gram56_checked : box21995_8_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram56_run (by decide +kernel)

def box21995_8_gram54 : Tree 12 := .split 12 0x54b1b460a3b898b3a8b2a3b2b690b310825385b1b251b051 0 5 (190987535341605) box21995_8_gram55 box21995_8_gram56
private theorem box21995_8_gram54_checked : box21995_8_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram54_run box21995_8_gram54_left_eq box21995_8_gram54_right_eq box21995_8_gram55_checked box21995_8_gram56_checked

def box21995_8_gram52 : Tree 12 := .split 3 0x321021505310 1 11 (74229032745759) box21995_8_gram53 box21995_8_gram54
private theorem box21995_8_gram52_checked : box21995_8_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram52_run box21995_8_gram52_left_eq box21995_8_gram52_right_eq box21995_8_gram53_checked box21995_8_gram54_checked

private def box21995_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram51_right.bind (run row21995Orientation.signs 11 0x3210a3b821538053a8b2a3b2b351b251325021505310))).map Grid.toRows)
private def box21995_8_gram57_run0 : Option (Grid 12) := box21995_8_gram57_run0Rows.map Grid.ofRows
private theorem box21995_8_gram57_run0_eq : (box21995_8_gram51_right.bind (run row21995Orientation.signs 11 0x3210a3b821538053a8b2a3b2b351b251325021505310)) = box21995_8_gram57_run0 := by decide +kernel

private theorem box21995_8_gram57_run : box21995_8_gram51_right.bind (run row21995Orientation.signs 11 0x3210a3b821538053a8b2a3b2b351b251325021505310) = box21995_8_gram57_run0 :=
  box21995_8_gram57_run0_eq

private def box21995_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram57_run0 0 0 1 11 (74229032745759) false).map Grid.toRows)
private def box21995_8_gram57_left : Option (Grid 12) := box21995_8_gram57_leftRows.map Grid.ofRows
private theorem box21995_8_gram57_left_eq : splitChild? row21995Orientation.signs box21995_8_gram57_run0 0 0 1 11 (74229032745759) false = box21995_8_gram57_left := by decide +kernel

private def box21995_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram57_run0 0 0 1 11 (74229032745759) true).map Grid.toRows)
private def box21995_8_gram57_right : Option (Grid 12) := box21995_8_gram57_rightRows.map Grid.ofRows
private theorem box21995_8_gram57_right_eq : splitChild? row21995Orientation.signs box21995_8_gram57_run0 0 0 1 11 (74229032745759) true = box21995_8_gram57_right := by decide +kernel

private def box21995_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram57_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b4a084baa8b140b1b4a18491b6908490b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram58_run0 : Option (Grid 12) := box21995_8_gram58_run0Rows.map Grid.ofRows
private theorem box21995_8_gram58_run0_eq : (box21995_8_gram57_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b4a084baa8b140b1b4a18491b6908490b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051)) = box21995_8_gram58_run0 := by decide +kernel

private def box21995_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram58_run0.bind (run row21995Orientation.signs 3 0xb06440b1b481))).map Grid.toRows)
private def box21995_8_gram58_run32 : Option (Grid 12) := box21995_8_gram58_run32Rows.map Grid.ofRows
private theorem box21995_8_gram58_run32_eq : (box21995_8_gram58_run0.bind (run row21995Orientation.signs 3 0xb06440b1b481)) = box21995_8_gram58_run32 := by decide +kernel

private theorem box21995_8_gram58_run : box21995_8_gram57_left.bind (run row21995Orientation.signs 35 0xb06440b1b481b4a084baa8b140b1b4a18491b6908490b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051) = box21995_8_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb06440b1b481b4a084baa8b140b1b4a18491b6908490b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051 box21995_8_gram58_run0_eq (box21995_8_gram58_run32_eq)

def box21995_8_gram58 : Tree 12 := .close 35 0xb06440b1b481b4a084baa8b140b1b4a18491b6908490b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051
private theorem box21995_8_gram58_checked : box21995_8_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram58_run (by decide +kernel)

private def box21995_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram57_right.bind (run row21995Orientation.signs 23 0xb490a1644391a6b091b061b0b690a3b898b3a0b39083a8b2b310a3b898b38253a8b2a0b285b180b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram59_run0 : Option (Grid 12) := box21995_8_gram59_run0Rows.map Grid.ofRows
private theorem box21995_8_gram59_run0_eq : (box21995_8_gram57_right.bind (run row21995Orientation.signs 23 0xb490a1644391a6b091b061b0b690a3b898b3a0b39083a8b2b310a3b898b38253a8b2a0b285b180b1b351b251b051)) = box21995_8_gram59_run0 := by decide +kernel

private theorem box21995_8_gram59_run : box21995_8_gram57_right.bind (run row21995Orientation.signs 23 0xb490a1644391a6b091b061b0b690a3b898b3a0b39083a8b2b310a3b898b38253a8b2a0b285b180b1b351b251b051) = box21995_8_gram59_run0 :=
  box21995_8_gram59_run0_eq

private def box21995_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram59_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram59_left : Option (Grid 12) := box21995_8_gram59_leftRows.map Grid.ofRows
private theorem box21995_8_gram59_left_eq : splitChild? row21995Orientation.signs box21995_8_gram59_run0 0 0 0 5 (201737715981140) false = box21995_8_gram59_left := by decide +kernel

private def box21995_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram59_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram59_right : Option (Grid 12) := box21995_8_gram59_rightRows.map Grid.ofRows
private theorem box21995_8_gram59_right_eq : splitChild? row21995Orientation.signs box21995_8_gram59_run0 0 0 0 5 (201737715981140) true = box21995_8_gram59_right := by decide +kernel

private def box21995_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram59_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a164a893a342a2b142b14351a6b061b0b4a0b690b49094603210a1b898b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_8_gram60_run0 : Option (Grid 12) := box21995_8_gram60_run0Rows.map Grid.ofRows
private theorem box21995_8_gram60_run0_eq : (box21995_8_gram59_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a164a893a342a2b142b14351a6b061b0b4a0b690b49094603210a1b898b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b46021505310)) = box21995_8_gram60_run0 := by decide +kernel

private def box21995_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram60_run0.bind (run row21995Orientation.signs 2 0x853181ba))).map Grid.toRows)
private def box21995_8_gram60_run32 : Option (Grid 12) := box21995_8_gram60_run32Rows.map Grid.ofRows
private theorem box21995_8_gram60_run32_eq : (box21995_8_gram60_run0.bind (run row21995Orientation.signs 2 0x853181ba)) = box21995_8_gram60_run32 := by decide +kernel

private theorem box21995_8_gram60_run : box21995_8_gram59_left.bind (run row21995Orientation.signs 34 0x853181baa1b8a164a893a342a2b142b14351a6b061b0b4a0b690b49094603210a1b898b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b46021505310) = box21995_8_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x853181baa1b8a164a893a342a2b142b14351a6b061b0b4a0b690b49094603210a1b898b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b46021505310 box21995_8_gram60_run0_eq (box21995_8_gram60_run32_eq)

def box21995_8_gram60 : Tree 12 := .close 34 0x853181baa1b8a164a893a342a2b142b14351a6b061b0b4a0b690b49094603210a1b898b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b46021505310
private theorem box21995_8_gram60_checked : box21995_8_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram60_run (by decide +kernel)

private def box21995_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram59_right.bind (run row21995Orientation.signs 22 0x91a4a194a164a6b094b091b0b4a09460a1b8a0b3908381538053a8b2a0b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_8_gram61_run0 : Option (Grid 12) := box21995_8_gram61_run0Rows.map Grid.ofRows
private theorem box21995_8_gram61_run0_eq : (box21995_8_gram59_right.bind (run row21995Orientation.signs 22 0x91a4a194a164a6b094b091b0b4a09460a1b8a0b3908381538053a8b2a0b240b1b351b251b051b46021505310)) = box21995_8_gram61_run0 := by decide +kernel

private theorem box21995_8_gram61_run : box21995_8_gram59_right.bind (run row21995Orientation.signs 22 0x91a4a194a164a6b094b091b0b4a09460a1b8a0b3908381538053a8b2a0b240b1b351b251b051b46021505310) = box21995_8_gram61_run0 :=
  box21995_8_gram61_run0_eq

def box21995_8_gram61 : Tree 12 := .close 22 0x91a4a194a164a6b094b091b0b4a09460a1b8a0b3908381538053a8b2a0b240b1b351b251b051b46021505310
private theorem box21995_8_gram61_checked : box21995_8_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram61_run (by decide +kernel)

def box21995_8_gram59 : Tree 12 := .split 23 0xb490a1644391a6b091b061b0b690a3b898b3a0b39083a8b2b310a3b898b38253a8b2a0b285b180b1b351b251b051 0 5 (201737715981140) box21995_8_gram60 box21995_8_gram61
private theorem box21995_8_gram59_checked : box21995_8_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram59_run box21995_8_gram59_left_eq box21995_8_gram59_right_eq box21995_8_gram60_checked box21995_8_gram61_checked

def box21995_8_gram57 : Tree 12 := .split 11 0x3210a3b821538053a8b2a3b2b351b251325021505310 1 11 (74229032745759) box21995_8_gram58 box21995_8_gram59
private theorem box21995_8_gram57_checked : box21995_8_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram57_run box21995_8_gram57_left_eq box21995_8_gram57_right_eq box21995_8_gram58_checked box21995_8_gram59_checked

def box21995_8_gram51 : Tree 12 := .split 0 0x0 0 5 (196362625661373) box21995_8_gram52 box21995_8_gram57
private theorem box21995_8_gram51_checked : box21995_8_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram51_run box21995_8_gram51_left_eq box21995_8_gram51_right_eq box21995_8_gram52_checked box21995_8_gram57_checked

private theorem box21995_8_gram62_run : box21995_8_gram50_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram50_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram50_right

private def box21995_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram50_right 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram62_left : Option (Grid 12) := box21995_8_gram62_leftRows.map Grid.ofRows
private theorem box21995_8_gram62_left_eq : splitChild? row21995Orientation.signs box21995_8_gram50_right 0 0 0 5 (196362625661373) false = box21995_8_gram62_left := by decide +kernel

private def box21995_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram50_right 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram62_right : Option (Grid 12) := box21995_8_gram62_rightRows.map Grid.ofRows
private theorem box21995_8_gram62_right_eq : splitChild? row21995Orientation.signs box21995_8_gram50_right 0 0 0 5 (196362625661373) true = box21995_8_gram62_right := by decide +kernel

private def box21995_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram62_left.bind (run row21995Orientation.signs 3 0x325021505310))).map Grid.toRows)
private def box21995_8_gram63_run0 : Option (Grid 12) := box21995_8_gram63_run0Rows.map Grid.ofRows
private theorem box21995_8_gram63_run0_eq : (box21995_8_gram62_left.bind (run row21995Orientation.signs 3 0x325021505310)) = box21995_8_gram63_run0 := by decide +kernel

private theorem box21995_8_gram63_run : box21995_8_gram62_left.bind (run row21995Orientation.signs 3 0x325021505310) = box21995_8_gram63_run0 :=
  box21995_8_gram63_run0_eq

private def box21995_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram63_run0 0 0 1 11 (85784143489685) false).map Grid.toRows)
private def box21995_8_gram63_left : Option (Grid 12) := box21995_8_gram63_leftRows.map Grid.ofRows
private theorem box21995_8_gram63_left_eq : splitChild? row21995Orientation.signs box21995_8_gram63_run0 0 0 1 11 (85784143489685) false = box21995_8_gram63_left := by decide +kernel

private def box21995_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram63_run0 0 0 1 11 (85784143489685) true).map Grid.toRows)
private def box21995_8_gram63_right : Option (Grid 12) := box21995_8_gram63_rightRows.map Grid.ofRows
private theorem box21995_8_gram63_right_eq : splitChild? row21995Orientation.signs box21995_8_gram63_run0 0 0 1 11 (85784143489685) true = box21995_8_gram63_right := by decide +kernel

private def box21995_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram63_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051))).map Grid.toRows)
private def box21995_8_gram64_run0 : Option (Grid 12) := box21995_8_gram64_run0Rows.map Grid.ofRows
private theorem box21995_8_gram64_run0_eq : (box21995_8_gram63_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051)) = box21995_8_gram64_run0 := by decide +kernel

private theorem box21995_8_gram64_run : box21995_8_gram63_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051) = box21995_8_gram64_run0 :=
  box21995_8_gram64_run0_eq

private def box21995_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram64_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram64_left : Option (Grid 12) := box21995_8_gram64_leftRows.map Grid.ofRows
private theorem box21995_8_gram64_left_eq : splitChild? row21995Orientation.signs box21995_8_gram64_run0 0 0 0 5 (190987535341605) false = box21995_8_gram64_left := by decide +kernel

private def box21995_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram64_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram64_right : Option (Grid 12) := box21995_8_gram64_rightRows.map Grid.ofRows
private theorem box21995_8_gram64_right_eq : splitChild? row21995Orientation.signs box21995_8_gram64_run0 0 0 0 5 (190987535341605) true = box21995_8_gram64_right := by decide +kernel

private def box21995_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram64_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b091b061b0b690b460a1b87385a164a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram65_run0 : Option (Grid 12) := box21995_8_gram65_run0Rows.map Grid.ofRows
private theorem box21995_8_gram65_run0_eq : (box21995_8_gram64_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b091b061b0b690b460a1b87385a164a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310)) = box21995_8_gram65_run0 := by decide +kernel

private def box21995_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram65_run0.bind (run row21995Orientation.signs 19 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b0))).map Grid.toRows)
private def box21995_8_gram65_run32 : Option (Grid 12) := box21995_8_gram65_run32Rows.map Grid.ofRows
private theorem box21995_8_gram65_run32_eq : (box21995_8_gram65_run0.bind (run row21995Orientation.signs 19 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b0)) = box21995_8_gram65_run32 := by decide +kernel

private theorem box21995_8_gram65_run : box21995_8_gram64_left.bind (run row21995Orientation.signs 51 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b091b061b0b690b460a1b87385a164a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310) = box21995_8_gram65_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b091b061b0b690b460a1b87385a164a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310 box21995_8_gram65_run0_eq (box21995_8_gram65_run32_eq)

def box21995_8_gram65 : Tree 12 := .close 51 0xa06460a2a072a6b1a0b140b1b4a17051a641a231a3b8a1b8a28761a4a1647132a8b1a891a6b091b061b0b690b460a1b87385a164a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310
private theorem box21995_8_gram65_checked : box21995_8_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram65_run (by decide +kernel)

private def box21995_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram64_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a8b1a0b140b1b4a1a891a6b091b061b0b690b4909460a1b8a164a0b39083a132a6b061b0b690a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram66_run0 : Option (Grid 12) := box21995_8_gram66_run0Rows.map Grid.ofRows
private theorem box21995_8_gram66_run0_eq : (box21995_8_gram64_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a8b1a0b140b1b4a1a891a6b091b061b0b690b4909460a1b8a164a0b39083a132a6b061b0b690a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b051325021505310)) = box21995_8_gram66_run0 := by decide +kernel

private def box21995_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram66_run0.bind (run row21995Orientation.signs 8 0xba41b4a0b4909460a1b8a164a8b1a0b1))).map Grid.toRows)
private def box21995_8_gram66_run32 : Option (Grid 12) := box21995_8_gram66_run32Rows.map Grid.ofRows
private theorem box21995_8_gram66_run32_eq : (box21995_8_gram66_run0.bind (run row21995Orientation.signs 8 0xba41b4a0b4909460a1b8a164a8b1a0b1)) = box21995_8_gram66_run32 := by decide +kernel

private theorem box21995_8_gram66_run : box21995_8_gram64_right.bind (run row21995Orientation.signs 40 0xba41b4a0b4909460a1b8a164a8b1a0b140b1b4a1a891a6b091b061b0b690b4909460a1b8a164a0b39083a132a6b061b0b690a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b051325021505310) = box21995_8_gram66_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xba41b4a0b4909460a1b8a164a8b1a0b140b1b4a1a891a6b091b061b0b690b4909460a1b8a164a0b39083a132a6b061b0b690a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b051325021505310 box21995_8_gram66_run0_eq (box21995_8_gram66_run32_eq)

def box21995_8_gram66 : Tree 12 := .close 40 0xba41b4a0b4909460a1b8a164a8b1a0b140b1b4a1a891a6b091b061b0b690b4909460a1b8a164a0b39083a132a6b061b0b690a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b051325021505310
private theorem box21995_8_gram66_checked : box21995_8_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram66_run (by decide +kernel)

def box21995_8_gram64 : Tree 12 := .split 8 0xa3b898b3a8b2b310825385b1b251b051 0 5 (190987535341605) box21995_8_gram65 box21995_8_gram66
private theorem box21995_8_gram64_checked : box21995_8_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram64_run box21995_8_gram64_left_eq box21995_8_gram64_right_eq box21995_8_gram65_checked box21995_8_gram66_checked

private def box21995_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram63_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2b3107385825385b1b251b051))).map Grid.toRows)
private def box21995_8_gram67_run0 : Option (Grid 12) := box21995_8_gram67_run0Rows.map Grid.ofRows
private theorem box21995_8_gram67_run0_eq : (box21995_8_gram63_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2b3107385825385b1b251b051)) = box21995_8_gram67_run0 := by decide +kernel

private theorem box21995_8_gram67_run : box21995_8_gram63_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2b3107385825385b1b251b051) = box21995_8_gram67_run0 :=
  box21995_8_gram67_run0_eq

private def box21995_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram67_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram67_left : Option (Grid 12) := box21995_8_gram67_leftRows.map Grid.ofRows
private theorem box21995_8_gram67_left_eq : splitChild? row21995Orientation.signs box21995_8_gram67_run0 0 0 0 5 (190987535341605) false = box21995_8_gram67_left := by decide +kernel

private def box21995_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram67_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram67_right : Option (Grid 12) := box21995_8_gram67_rightRows.map Grid.ofRows
private theorem box21995_8_gram67_right_eq : splitChild? row21995Orientation.signs box21995_8_gram67_run0 0 0 0 5 (190987535341605) true = box21995_8_gram67_right := by decide +kernel

private def box21995_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram67_left.bind (run row21995Orientation.signs 32 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b39083a8b261b2a5327532a132a6b0b690b3103210a3b8a087738598b3a2b380b39083825380537053a8b2a3b2a0b27532703282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram68_run0 : Option (Grid 12) := box21995_8_gram68_run0Rows.map Grid.ofRows
private theorem box21995_8_gram68_run0_eq : (box21995_8_gram67_left.bind (run row21995Orientation.signs 32 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b39083a8b261b2a5327532a132a6b0b690b3103210a3b8a087738598b3a2b380b39083825380537053a8b2a3b2a0b27532703282b1b351b251b051325021505310)) = box21995_8_gram68_run0 := by decide +kernel

private def box21995_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram68_run0.bind (run row21995Orientation.signs 32 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b3))).map Grid.toRows)
private def box21995_8_gram68_run32 : Option (Grid 12) := box21995_8_gram68_run32Rows.map Grid.ofRows
private theorem box21995_8_gram68_run32_eq : (box21995_8_gram68_run0.bind (run row21995Orientation.signs 32 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b3)) = box21995_8_gram68_run32 := by decide +kernel

private def box21995_8_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram68_run32.bind (run row21995Orientation.signs 7 0xa751a541a531a32154ba71baa3b8))).map Grid.toRows)
private def box21995_8_gram68_run64 : Option (Grid 12) := box21995_8_gram68_run64Rows.map Grid.ofRows
private theorem box21995_8_gram68_run64_eq : (box21995_8_gram68_run32.bind (run row21995Orientation.signs 7 0xa751a541a531a32154ba71baa3b8)) = box21995_8_gram68_run64 := by decide +kernel

private theorem box21995_8_gram68_run : box21995_8_gram67_left.bind (run row21995Orientation.signs 71 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b39083a8b261b2a5327532a132a6b0b690b3103210a3b8a087738598b3a2b380b39083825380537053a8b2a3b2a0b27532703282b1b351b251b051325021505310) = box21995_8_gram68_run64 :=
  run_from_eq row21995Orientation.signs 32 39 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b39083a8b261b2a5327532a132a6b0b690b3103210a3b8a087738598b3a2b380b39083825380537053a8b2a3b2a0b27532703282b1b351b251b051325021505310 box21995_8_gram68_run0_eq (run_from_eq row21995Orientation.signs 32 7 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b3 box21995_8_gram68_run32_eq (box21995_8_gram68_run64_eq))

def box21995_8_gram68 : Tree 12 := .close 71 0xa751a541a531a32154ba71baa3b8a1b881a7a587a287a164b73275327132a8b1a891b781a6b0b46071ba7385a094a164a0b3b7327532a0b1a0914091a6b091b061b0b6909460a3b87385a164a0b39083a8b261b2a5327532a132a6b0b690b3103210a3b8a087738598b3a2b380b39083825380537053a8b2a3b2a0b27532703282b1b351b251b051325021505310
private theorem box21995_8_gram68_checked : box21995_8_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram68_run (by decide +kernel)

private def box21995_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram67_right.bind (run row21995Orientation.signs 32 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164a2b3a0b3928390838253a8b27532a132a6b061b0b6907120b3103210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram69_run0 : Option (Grid 12) := box21995_8_gram69_run0Rows.map Grid.ofRows
private theorem box21995_8_gram69_run0_eq : (box21995_8_gram67_right.bind (run row21995Orientation.signs 32 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164a2b3a0b3928390838253a8b27532a132a6b061b0b6907120b3103210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_8_gram69_run0 := by decide +kernel

private def box21995_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram69_run0.bind (run row21995Orientation.signs 32 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164))).map Grid.toRows)
private def box21995_8_gram69_run32 : Option (Grid 12) := box21995_8_gram69_run32Rows.map Grid.ofRows
private theorem box21995_8_gram69_run32_eq : (box21995_8_gram69_run0.bind (run row21995Orientation.signs 32 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164)) = box21995_8_gram69_run32 := by decide +kernel

private def box21995_8_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram69_run32.bind (run row21995Orientation.signs 9 0x21a7a287a187219671a461a4a16492a3a253))).map Grid.toRows)
private def box21995_8_gram69_run64 : Option (Grid 12) := box21995_8_gram69_run64Rows.map Grid.ofRows
private theorem box21995_8_gram69_run64_eq : (box21995_8_gram69_run32.bind (run row21995Orientation.signs 9 0x21a7a287a187219671a461a4a16492a3a253)) = box21995_8_gram69_run64 := by decide +kernel

private theorem box21995_8_gram69_run : box21995_8_gram67_right.bind (run row21995Orientation.signs 73 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164a2b3a0b3928390838253a8b27532a132a6b061b0b6907120b3103210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_8_gram69_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164a2b3a0b3928390838253a8b27532a132a6b061b0b6907120b3103210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_8_gram69_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164 box21995_8_gram69_run32_eq (box21995_8_gram69_run64_eq))

def box21995_8_gram69 : Tree 12 := .close 73 0x21a7a287a187219671a461a4a16492a3a253a132a8b1a5b174b1a2b1a891b781a271a32161b0b4a0a69074ba71baa194a094a164a2b3a0b3b732a132a0b1a0914091a6b091b0b690b4909460a3b87385a164a2b3a0b3928390838253a8b27532a132a6b061b0b6907120b3103210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_8_gram69_checked : box21995_8_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram69_run (by decide +kernel)

def box21995_8_gram67 : Tree 12 := .split 9 0xa3b898b3a8b2b3107385825385b1b251b051 0 5 (190987535341605) box21995_8_gram68 box21995_8_gram69
private theorem box21995_8_gram67_checked : box21995_8_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram67_run box21995_8_gram67_left_eq box21995_8_gram67_right_eq box21995_8_gram68_checked box21995_8_gram69_checked

def box21995_8_gram63 : Tree 12 := .split 3 0x325021505310 1 11 (85784143489685) box21995_8_gram64 box21995_8_gram67
private theorem box21995_8_gram63_checked : box21995_8_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram63_run box21995_8_gram63_left_eq box21995_8_gram63_right_eq box21995_8_gram64_checked box21995_8_gram67_checked

private def box21995_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram62_right.bind (run row21995Orientation.signs 4 0x2153325021505310))).map Grid.toRows)
private def box21995_8_gram70_run0 : Option (Grid 12) := box21995_8_gram70_run0Rows.map Grid.ofRows
private theorem box21995_8_gram70_run0_eq : (box21995_8_gram62_right.bind (run row21995Orientation.signs 4 0x2153325021505310)) = box21995_8_gram70_run0 := by decide +kernel

private theorem box21995_8_gram70_run : box21995_8_gram62_right.bind (run row21995Orientation.signs 4 0x2153325021505310) = box21995_8_gram70_run0 :=
  box21995_8_gram70_run0_eq

private def box21995_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram70_run0 0 0 1 11 (85784143489685) false).map Grid.toRows)
private def box21995_8_gram70_left : Option (Grid 12) := box21995_8_gram70_leftRows.map Grid.ofRows
private theorem box21995_8_gram70_left_eq : splitChild? row21995Orientation.signs box21995_8_gram70_run0 0 0 1 11 (85784143489685) false = box21995_8_gram70_left := by decide +kernel

private def box21995_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram70_run0 0 0 1 11 (85784143489685) true).map Grid.toRows)
private def box21995_8_gram70_right : Option (Grid 12) := box21995_8_gram70_rightRows.map Grid.ofRows
private theorem box21995_8_gram70_right_eq : splitChild? row21995Orientation.signs box21995_8_gram70_run0 0 0 1 11 (85784143489685) true = box21995_8_gram70_right := by decide +kernel

private def box21995_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram70_left.bind (run row21995Orientation.signs 18 0x40b1b490b46040b1b46043b0b690b490a3b89083a8b298b38253805385b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram71_run0 : Option (Grid 12) := box21995_8_gram71_run0Rows.map Grid.ofRows
private theorem box21995_8_gram71_run0_eq : (box21995_8_gram70_left.bind (run row21995Orientation.signs 18 0x40b1b490b46040b1b46043b0b690b490a3b89083a8b298b38253805385b1b351b251b051)) = box21995_8_gram71_run0 := by decide +kernel

private theorem box21995_8_gram71_run : box21995_8_gram70_left.bind (run row21995Orientation.signs 18 0x40b1b490b46040b1b46043b0b690b490a3b89083a8b298b38253805385b1b351b251b051) = box21995_8_gram71_run0 :=
  box21995_8_gram71_run0_eq

private def box21995_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram71_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram71_left : Option (Grid 12) := box21995_8_gram71_leftRows.map Grid.ofRows
private theorem box21995_8_gram71_left_eq : splitChild? row21995Orientation.signs box21995_8_gram71_run0 0 0 0 5 (201737715981140) false = box21995_8_gram71_left := by decide +kernel

private def box21995_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram71_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram71_right : Option (Grid 12) := box21995_8_gram71_rightRows.map Grid.ofRows
private theorem box21995_8_gram71_right_eq : splitChild? row21995Orientation.signs box21995_8_gram71_run0 0 0 0 5 (201737715981140) true = box21995_8_gram71_right := by decide +kernel

private def box21995_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram71_left.bind (run row21995Orientation.signs 32 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b390838253a8b2a13240b1a6b091b061b0b690b490b4609460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_8_gram72_run0 : Option (Grid 12) := box21995_8_gram72_run0Rows.map Grid.ofRows
private theorem box21995_8_gram72_run0_eq : (box21995_8_gram71_left.bind (run row21995Orientation.signs 32 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b390838253a8b2a13240b1a6b091b061b0b690b490b4609460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310)) = box21995_8_gram72_run0 := by decide +kernel

private def box21995_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram72_run0.bind (run row21995Orientation.signs 25 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b3))).map Grid.toRows)
private def box21995_8_gram72_run32 : Option (Grid 12) := box21995_8_gram72_run32Rows.map Grid.ofRows
private theorem box21995_8_gram72_run32_eq : (box21995_8_gram72_run0.bind (run row21995Orientation.signs 25 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b3)) = box21995_8_gram72_run32 := by decide +kernel

private theorem box21995_8_gram72_run : box21995_8_gram71_left.bind (run row21995Orientation.signs 57 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b390838253a8b2a13240b1a6b091b061b0b690b490b4609460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310) = box21995_8_gram72_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b390838253a8b2a13240b1a6b091b061b0b690b490b4609460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310 box21995_8_gram72_run0_eq (box21995_8_gram72_run32_eq)

def box21995_8_gram72 : Tree 12 := .close 57 0x8321824084ba81baa1b842b64296219661b491a4a19492a39283a8b140b1b4a194b0b4a0b690b4609460a1b8a16498b3a0b390838253a8b2a13240b1a6b091b061b0b690b490b4609460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_8_gram72_checked : box21995_8_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram72_run (by decide +kernel)

private def box21995_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram71_right.bind (run row21995Orientation.signs 31 0x41baa1b8a194a164a8938153a34285b142b1435191b061b0b4a0a690b4909460321098b3a2b3a0b3908381538053a3b2a0b254b1b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram73_run0 : Option (Grid 12) := box21995_8_gram73_run0Rows.map Grid.ofRows
private theorem box21995_8_gram73_run0_eq : (box21995_8_gram71_right.bind (run row21995Orientation.signs 31 0x41baa1b8a194a164a8938153a34285b142b1435191b061b0b4a0a690b4909460321098b3a2b3a0b3908381538053a3b2a0b254b1b351b251b05121505310)) = box21995_8_gram73_run0 := by decide +kernel

private theorem box21995_8_gram73_run : box21995_8_gram71_right.bind (run row21995Orientation.signs 31 0x41baa1b8a194a164a8938153a34285b142b1435191b061b0b4a0a690b4909460321098b3a2b3a0b3908381538053a3b2a0b254b1b351b251b05121505310) = box21995_8_gram73_run0 :=
  box21995_8_gram73_run0_eq

def box21995_8_gram73 : Tree 12 := .close 31 0x41baa1b8a194a164a8938153a34285b142b1435191b061b0b4a0a690b4909460321098b3a2b3a0b3908381538053a3b2a0b254b1b351b251b05121505310
private theorem box21995_8_gram73_checked : box21995_8_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram73_run (by decide +kernel)

def box21995_8_gram71 : Tree 12 := .split 18 0x40b1b490b46040b1b46043b0b690b490a3b89083a8b298b38253805385b1b351b251b051 0 5 (201737715981140) box21995_8_gram72 box21995_8_gram73
private theorem box21995_8_gram71_checked : box21995_8_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram70_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram71_run box21995_8_gram71_left_eq box21995_8_gram71_right_eq box21995_8_gram72_checked box21995_8_gram73_checked

private def box21995_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram70_right.bind (run row21995Orientation.signs 26 0x40b1b490b46040b1b490b46040b1b49040b1b4608493439191b0b6909460a3b89083738598b382538053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram74_run0 : Option (Grid 12) := box21995_8_gram74_run0Rows.map Grid.ofRows
private theorem box21995_8_gram74_run0_eq : (box21995_8_gram70_right.bind (run row21995Orientation.signs 26 0x40b1b490b46040b1b490b46040b1b49040b1b4608493439191b0b6909460a3b89083738598b382538053a8b285b1b351b251b051)) = box21995_8_gram74_run0 := by decide +kernel

private theorem box21995_8_gram74_run : box21995_8_gram70_right.bind (run row21995Orientation.signs 26 0x40b1b490b46040b1b490b46040b1b49040b1b4608493439191b0b6909460a3b89083738598b382538053a8b285b1b351b251b051) = box21995_8_gram74_run0 :=
  box21995_8_gram74_run0_eq

private def box21995_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram74_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram74_left : Option (Grid 12) := box21995_8_gram74_leftRows.map Grid.ofRows
private theorem box21995_8_gram74_left_eq : splitChild? row21995Orientation.signs box21995_8_gram74_run0 0 0 0 5 (201737715981140) false = box21995_8_gram74_left := by decide +kernel

private def box21995_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram74_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram74_right : Option (Grid 12) := box21995_8_gram74_rightRows.map Grid.ofRows
private theorem box21995_8_gram74_right_eq : splitChild? row21995Orientation.signs box21995_8_gram74_run0 0 0 0 5 (201737715981140) true = box21995_8_gram74_right := by decide +kernel

private def box21995_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram74_left.bind (run row21995Orientation.signs 32 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460a164a0b3908340b18491b78191b061b0b690a690b490b4609460b720712084baa3b898b3a2b3a0b3908380537053a8b2a3b2a0b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram75_run0 : Option (Grid 12) := box21995_8_gram75_run0Rows.map Grid.ofRows
private theorem box21995_8_gram75_run0_eq : (box21995_8_gram74_left.bind (run row21995Orientation.signs 32 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460a164a0b3908340b18491b78191b061b0b690a690b490b4609460b720712084baa3b898b3a2b3a0b3908380537053a8b2a3b2a0b27032b351b251b05121505310)) = box21995_8_gram75_run0 := by decide +kernel

private def box21995_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram75_run0.bind (run row21995Orientation.signs 24 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460))).map Grid.toRows)
private def box21995_8_gram75_run32 : Option (Grid 12) := box21995_8_gram75_run32Rows.map Grid.ofRows
private theorem box21995_8_gram75_run32_eq : (box21995_8_gram75_run0.bind (run row21995Orientation.signs 24 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460)) = box21995_8_gram75_run32 := by decide +kernel

private theorem box21995_8_gram75_run : box21995_8_gram74_left.bind (run row21995Orientation.signs 56 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460a164a0b3908340b18491b78191b061b0b690a690b490b4609460b720712084baa3b898b3a2b3a0b3908380537053a8b2a3b2a0b27032b351b251b05121505310) = box21995_8_gram75_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460a164a0b3908340b18491b78191b061b0b690a690b490b4609460b720712084baa3b898b3a2b3a0b3908380537053a8b2a3b2a0b27032b351b251b05121505310 box21995_8_gram75_run0_eq (box21995_8_gram75_run32_eq)

def box21995_8_gram75 : Tree 12 := .close 56 0xa73232a1a271a351a541a531a231a32171baa3b8a1b87385a194a164a854a132a5b184b154b191b0b4a0a690b4909460a164a0b3908340b18491b78191b061b0b690a690b490b4609460b720712084baa3b898b3a2b3a0b3908380537053a8b2a3b2a0b27032b351b251b05121505310
private theorem box21995_8_gram75_checked : box21995_8_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram75_run (by decide +kernel)

private def box21995_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram74_right.bind (run row21995Orientation.signs 32 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153a8b2a13285b1b78191b061b0b690a6909460b72071203210a3b8a2b3a0b39083825381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310))).map Grid.toRows)
private def box21995_8_gram76_run0 : Option (Grid 12) := box21995_8_gram76_run0Rows.map Grid.ofRows
private theorem box21995_8_gram76_run0_eq : (box21995_8_gram74_right.bind (run row21995Orientation.signs 32 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153a8b2a13285b1b78191b061b0b690a6909460b72071203210a3b8a2b3a0b39083825381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310)) = box21995_8_gram76_run0 := by decide +kernel

private def box21995_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram76_run0.bind (run row21995Orientation.signs 15 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153))).map Grid.toRows)
private def box21995_8_gram76_run32 : Option (Grid 12) := box21995_8_gram76_run32Rows.map Grid.ofRows
private theorem box21995_8_gram76_run32_eq : (box21995_8_gram76_run0.bind (run row21995Orientation.signs 15 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153)) = box21995_8_gram76_run32 := by decide +kernel

private theorem box21995_8_gram76_run : box21995_8_gram74_right.bind (run row21995Orientation.signs 47 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153a8b2a13285b1b78191b061b0b690a6909460b72071203210a3b8a2b3a0b39083825381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310) = box21995_8_gram76_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153a8b2a13285b1b78191b061b0b690a6909460b72071203210a3b8a2b3a0b39083825381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310 box21995_8_gram76_run0_eq (box21995_8_gram76_run32_eq)

def box21995_8_gram76 : Tree 12 := .close 47 0xa372a271a351a531a231a521a32171baa3b8a1b87385a194a164a5b38153a8b2a13285b1b78191b061b0b690a6909460b72071203210a3b8a2b3a0b39083825381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310
private theorem box21995_8_gram76_checked : box21995_8_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram76_run (by decide +kernel)

def box21995_8_gram74 : Tree 12 := .split 26 0x40b1b490b46040b1b490b46040b1b49040b1b4608493439191b0b6909460a3b89083738598b382538053a8b285b1b351b251b051 0 5 (201737715981140) box21995_8_gram75 box21995_8_gram76
private theorem box21995_8_gram74_checked : box21995_8_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram70_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram74_run box21995_8_gram74_left_eq box21995_8_gram74_right_eq box21995_8_gram75_checked box21995_8_gram76_checked

def box21995_8_gram70 : Tree 12 := .split 4 0x2153325021505310 1 11 (85784143489685) box21995_8_gram71 box21995_8_gram74
private theorem box21995_8_gram70_checked : box21995_8_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram70_run box21995_8_gram70_left_eq box21995_8_gram70_right_eq box21995_8_gram71_checked box21995_8_gram74_checked

def box21995_8_gram62 : Tree 12 := .split 0 0x0 0 5 (196362625661373) box21995_8_gram63 box21995_8_gram70
private theorem box21995_8_gram62_checked : box21995_8_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram62_run box21995_8_gram62_left_eq box21995_8_gram62_right_eq box21995_8_gram63_checked box21995_8_gram70_checked

def box21995_8_gram50 : Tree 12 := .split 0 0x0 1 11 (80006588117722) box21995_8_gram51 box21995_8_gram62
theorem box21995_8_gram50_checked : box21995_8_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram50_run box21995_8_gram50_left_eq box21995_8_gram50_right_eq box21995_8_gram51_checked box21995_8_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
