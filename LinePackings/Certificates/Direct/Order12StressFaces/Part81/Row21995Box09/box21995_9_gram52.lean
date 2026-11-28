module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_9_gram52_run : box21995_9_gram30_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram30_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram30_right

private def box21995_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram30_right 0 0 1 11 (80539250930688) false).map Grid.toRows)
private def box21995_9_gram52_left : Option (Grid 12) := box21995_9_gram52_leftRows.map Grid.ofRows
private theorem box21995_9_gram52_left_eq : splitChild? row21995Orientation.signs box21995_9_gram30_right 0 0 1 11 (80539250930688) false = box21995_9_gram52_left := by decide +kernel

private def box21995_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram30_right 0 0 1 11 (80539250930688) true).map Grid.toRows)
private def box21995_9_gram52_right : Option (Grid 12) := box21995_9_gram52_rightRows.map Grid.ofRows
private theorem box21995_9_gram52_right_eq : splitChild? row21995Orientation.signs box21995_9_gram30_right 0 0 1 11 (80539250930688) true = box21995_9_gram52_right := by decide +kernel

private theorem box21995_9_gram53_run : box21995_9_gram52_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram52_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram52_left

private def box21995_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram52_left 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram53_left : Option (Grid 12) := box21995_9_gram53_leftRows.map Grid.ofRows
private theorem box21995_9_gram53_left_eq : splitChild? row21995Orientation.signs box21995_9_gram52_left 0 0 0 5 (196735764336875) false = box21995_9_gram53_left := by decide +kernel

private def box21995_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram52_left 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram53_right : Option (Grid 12) := box21995_9_gram53_rightRows.map Grid.ofRows
private theorem box21995_9_gram53_right_eq : splitChild? row21995Orientation.signs box21995_9_gram52_left 0 0 0 5 (196735764336875) true = box21995_9_gram53_right := by decide +kernel

private def box21995_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram53_left.bind (run row21995Orientation.signs 10 0xb690b720712032107032b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram54_run0 : Option (Grid 12) := box21995_9_gram54_run0Rows.map Grid.ofRows
private theorem box21995_9_gram54_run0_eq : (box21995_9_gram53_left.bind (run row21995Orientation.signs 10 0xb690b720712032107032b251b051325021505310)) = box21995_9_gram54_run0 := by decide +kernel

private theorem box21995_9_gram54_run : box21995_9_gram53_left.bind (run row21995Orientation.signs 10 0xb690b720712032107032b251b051325021505310) = box21995_9_gram54_run0 :=
  box21995_9_gram54_run0_eq

private def box21995_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram54_run0 0 0 1 11 (74817066523810) false).map Grid.toRows)
private def box21995_9_gram54_left : Option (Grid 12) := box21995_9_gram54_leftRows.map Grid.ofRows
private theorem box21995_9_gram54_left_eq : splitChild? row21995Orientation.signs box21995_9_gram54_run0 0 0 1 11 (74817066523810) false = box21995_9_gram54_left := by decide +kernel

private def box21995_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram54_run0 0 0 1 11 (74817066523810) true).map Grid.toRows)
private def box21995_9_gram54_right : Option (Grid 12) := box21995_9_gram54_rightRows.map Grid.ofRows
private theorem box21995_9_gram54_right_eq : splitChild? row21995Orientation.signs box21995_9_gram54_run0 0 0 1 11 (74817066523810) true = box21995_9_gram54_right := by decide +kernel

private def box21995_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram54_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164a6b0b460a0b161b0b690a1b8a1b49083a132a2b1b460a3b8a1b498b3a8b2a3b2a132b690b460b310a3b88253a8b2a3b2a0b285b1a2b180b1b781b351b251b051))).map Grid.toRows)
private def box21995_9_gram55_run0 : Option (Grid 12) := box21995_9_gram55_run0Rows.map Grid.ofRows
private theorem box21995_9_gram55_run0_eq : (box21995_9_gram54_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164a6b0b460a0b161b0b690a1b8a1b49083a132a2b1b460a3b8a1b498b3a8b2a3b2a132b690b460b310a3b88253a8b2a3b2a0b285b1a2b180b1b781b351b251b051)) = box21995_9_gram55_run0 := by decide +kernel

private def box21995_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram55_run0.bind (run row21995Orientation.signs 22 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164))).map Grid.toRows)
private def box21995_9_gram55_run32 : Option (Grid 12) := box21995_9_gram55_run32Rows.map Grid.ofRows
private theorem box21995_9_gram55_run32_eq : (box21995_9_gram55_run0.bind (run row21995Orientation.signs 22 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164)) = box21995_9_gram55_run32 := by decide +kernel

private theorem box21995_9_gram55_run : box21995_9_gram54_left.bind (run row21995Orientation.signs 54 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164a6b0b460a0b161b0b690a1b8a1b49083a132a2b1b460a3b8a1b498b3a8b2a3b2a132b690b460b310a3b88253a8b2a3b2a0b285b1a2b180b1b781b351b251b051) = box21995_9_gram55_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164a6b0b460a0b161b0b690a1b8a1b49083a132a2b1b460a3b8a1b498b3a8b2a3b2a132b690b460b310a3b88253a8b2a3b2a0b285b1a2b180b1b781b351b251b051 box21995_9_gram55_run0_eq (box21995_9_gram55_run32_eq)

def box21995_9_gram55 : Tree 12 := .close 54 0x41baa1b8a1b481b4b481b46084baa85484b154b140b18451b4a0b46084ba8475a5b174b154b140b1b4a1a164a6b0b460a0b161b0b690a1b8a1b49083a132a2b1b460a3b8a1b498b3a8b2a3b2a132b690b460b310a3b88253a8b2a3b2a0b285b1a2b180b1b781b351b251b051
private theorem box21995_9_gram55_checked : box21995_9_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram55_run (by decide +kernel)

private def box21995_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram54_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2a3b2b310825385b1b251b051))).map Grid.toRows)
private def box21995_9_gram56_run0 : Option (Grid 12) := box21995_9_gram56_run0Rows.map Grid.ofRows
private theorem box21995_9_gram56_run0_eq : (box21995_9_gram54_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2a3b2b310825385b1b251b051)) = box21995_9_gram56_run0 := by decide +kernel

private theorem box21995_9_gram56_run : box21995_9_gram54_right.bind (run row21995Orientation.signs 9 0xa3b898b3a8b2a3b2b310825385b1b251b051) = box21995_9_gram56_run0 :=
  box21995_9_gram56_run0_eq

private def box21995_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram56_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram56_left : Option (Grid 12) := box21995_9_gram56_leftRows.map Grid.ofRows
private theorem box21995_9_gram56_left_eq : splitChild? row21995Orientation.signs box21995_9_gram56_run0 0 0 0 5 (191362525401392) false = box21995_9_gram56_left := by decide +kernel

private def box21995_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram56_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram56_right : Option (Grid 12) := box21995_9_gram56_rightRows.map Grid.ofRows
private theorem box21995_9_gram56_right_eq : splitChild? row21995Orientation.signs box21995_9_gram56_run0 0 0 0 5 (191362525401392) true = box21995_9_gram56_right := by decide +kernel

private def box21995_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram56_left.bind (run row21995Orientation.signs 32 0xb281b261b6418231b4a081baa1b861a4a164a8b1a0b140b1b4a1a6b061b0b690b460a1b8a1649083a8b2a0b1a6b061b0b690a1b898b3a0b3908382538053a8b2a0b2a132a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram57_run0 : Option (Grid 12) := box21995_9_gram57_run0Rows.map Grid.ofRows
private theorem box21995_9_gram57_run0_eq : (box21995_9_gram56_left.bind (run row21995Orientation.signs 32 0xb281b261b6418231b4a081baa1b861a4a164a8b1a0b140b1b4a1a6b061b0b690b460a1b8a1649083a8b2a0b1a6b061b0b690a1b898b3a0b3908382538053a8b2a0b2a132a2b1b351b251b051325021505310)) = box21995_9_gram57_run0 := by decide +kernel

private def box21995_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram57_run0.bind (run row21995Orientation.signs 9 0xb281b261b6418231b4a081baa1b861a4a164))).map Grid.toRows)
private def box21995_9_gram57_run32 : Option (Grid 12) := box21995_9_gram57_run32Rows.map Grid.ofRows
private theorem box21995_9_gram57_run32_eq : (box21995_9_gram57_run0.bind (run row21995Orientation.signs 9 0xb281b261b6418231b4a081baa1b861a4a164)) = box21995_9_gram57_run32 := by decide +kernel

private theorem box21995_9_gram57_run : box21995_9_gram56_left.bind (run row21995Orientation.signs 41 0xb281b261b6418231b4a081baa1b861a4a164a8b1a0b140b1b4a1a6b061b0b690b460a1b8a1649083a8b2a0b1a6b061b0b690a1b898b3a0b3908382538053a8b2a0b2a132a2b1b351b251b051325021505310) = box21995_9_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb281b261b6418231b4a081baa1b861a4a164a8b1a0b140b1b4a1a6b061b0b690b460a1b8a1649083a8b2a0b1a6b061b0b690a1b898b3a0b3908382538053a8b2a0b2a132a2b1b351b251b051325021505310 box21995_9_gram57_run0_eq (box21995_9_gram57_run32_eq)

def box21995_9_gram57 : Tree 12 := .close 41 0xb281b261b6418231b4a081baa1b861a4a164a8b1a0b140b1b4a1a6b061b0b690b460a1b8a1649083a8b2a0b1a6b061b0b690a1b898b3a0b3908382538053a8b2a0b2a132a2b1b351b251b051325021505310
private theorem box21995_9_gram57_checked : box21995_9_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram57_run (by decide +kernel)

private def box21995_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram56_right.bind (run row21995Orientation.signs 32 0x81baa1b8a164a8b1a6b161b0b690a1b861a4a1649083a832a2b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram58_run0 : Option (Grid 12) := box21995_9_gram58_run0Rows.map Grid.ofRows
private theorem box21995_9_gram58_run0_eq : (box21995_9_gram56_right.bind (run row21995Orientation.signs 32 0x81baa1b8a164a8b1a6b161b0b690a1b861a4a1649083a832a2b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310)) = box21995_9_gram58_run0 := by decide +kernel

private def box21995_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram58_run0.bind (run row21995Orientation.signs 2 0x81baa1b8))).map Grid.toRows)
private def box21995_9_gram58_run32 : Option (Grid 12) := box21995_9_gram58_run32Rows.map Grid.ofRows
private theorem box21995_9_gram58_run32_eq : (box21995_9_gram58_run0.bind (run row21995Orientation.signs 2 0x81baa1b8)) = box21995_9_gram58_run32 := by decide +kernel

private theorem box21995_9_gram58_run : box21995_9_gram56_right.bind (run row21995Orientation.signs 34 0x81baa1b8a164a8b1a6b161b0b690a1b861a4a1649083a832a2b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310) = box21995_9_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x81baa1b8a164a8b1a6b161b0b690a1b861a4a1649083a832a2b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310 box21995_9_gram58_run0_eq (box21995_9_gram58_run32_eq)

def box21995_9_gram58 : Tree 12 := .close 34 0x81baa1b8a164a8b1a6b161b0b690a1b861a4a1649083a832a2b1a6b061b0b6903210a1b898b3a0b3908382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310
private theorem box21995_9_gram58_checked : box21995_9_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram58_run (by decide +kernel)

def box21995_9_gram56 : Tree 12 := .split 9 0xa3b898b3a8b2a3b2b310825385b1b251b051 0 5 (191362525401392) box21995_9_gram57 box21995_9_gram58
private theorem box21995_9_gram56_checked : box21995_9_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram56_run box21995_9_gram56_left_eq box21995_9_gram56_right_eq box21995_9_gram57_checked box21995_9_gram58_checked

def box21995_9_gram54 : Tree 12 := .split 10 0xb690b720712032107032b251b051325021505310 1 11 (74817066523810) box21995_9_gram55 box21995_9_gram56
private theorem box21995_9_gram54_checked : box21995_9_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram54_run box21995_9_gram54_left_eq box21995_9_gram54_right_eq box21995_9_gram55_checked box21995_9_gram56_checked

private def box21995_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram53_right.bind (run row21995Orientation.signs 10 0xa3b82153a8b2a3b232108053b351b25121505310))).map Grid.toRows)
private def box21995_9_gram59_run0 : Option (Grid 12) := box21995_9_gram59_run0Rows.map Grid.ofRows
private theorem box21995_9_gram59_run0_eq : (box21995_9_gram53_right.bind (run row21995Orientation.signs 10 0xa3b82153a8b2a3b232108053b351b25121505310)) = box21995_9_gram59_run0 := by decide +kernel

private theorem box21995_9_gram59_run : box21995_9_gram53_right.bind (run row21995Orientation.signs 10 0xa3b82153a8b2a3b232108053b351b25121505310) = box21995_9_gram59_run0 :=
  box21995_9_gram59_run0_eq

private def box21995_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram59_run0 0 0 1 11 (74817066523810) false).map Grid.toRows)
private def box21995_9_gram59_left : Option (Grid 12) := box21995_9_gram59_leftRows.map Grid.ofRows
private theorem box21995_9_gram59_left_eq : splitChild? row21995Orientation.signs box21995_9_gram59_run0 0 0 1 11 (74817066523810) false = box21995_9_gram59_left := by decide +kernel

private def box21995_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram59_run0 0 0 1 11 (74817066523810) true).map Grid.toRows)
private def box21995_9_gram59_right : Option (Grid 12) := box21995_9_gram59_rightRows.map Grid.ofRows
private theorem box21995_9_gram59_right_eq : splitChild? row21995Orientation.signs box21995_9_gram59_run0 0 0 1 11 (74817066523810) true = box21995_9_gram59_right := by decide +kernel

private def box21995_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram59_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460946084baa164a0b140b1b4a1a6b0b690b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram60_run0 : Option (Grid 12) := box21995_9_gram60_run0Rows.map Grid.ofRows
private theorem box21995_9_gram60_run0_eq : (box21995_9_gram59_left.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460946084baa164a0b140b1b4a1a6b0b690b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051)) = box21995_9_gram60_run0 := by decide +kernel

private def box21995_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram60_run0.bind (run row21995Orientation.signs 14 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460))).map Grid.toRows)
private def box21995_9_gram60_run32 : Option (Grid 12) := box21995_9_gram60_run32Rows.map Grid.ofRows
private theorem box21995_9_gram60_run32_eq : (box21995_9_gram60_run0.bind (run row21995Orientation.signs 14 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460)) = box21995_9_gram60_run32 := by decide +kernel

private theorem box21995_9_gram60_run : box21995_9_gram59_left.bind (run row21995Orientation.signs 46 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460946084baa164a0b140b1b4a1a6b0b690b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051) = box21995_9_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460946084baa164a0b140b1b4a1a6b0b690b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051 box21995_9_gram60_run0_eq (box21995_9_gram60_run32_eq)

def box21995_9_gram60 : Tree 12 := .close 46 0x853181baa1b8a194a164a854a5b184b154b18491b4a094a0a690b460946084baa164a0b140b1b4a1a6b0b690b460a164849390834391a6b091b061b0b690946098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051
private theorem box21995_9_gram60_checked : box21995_9_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram60_run (by decide +kernel)

private def box21995_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram59_right.bind (run row21995Orientation.signs 15 0xb6909083439191b0a3b898b390839460b31098b3a8b280b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram61_run0 : Option (Grid 12) := box21995_9_gram61_run0Rows.map Grid.ofRows
private theorem box21995_9_gram61_run0_eq : (box21995_9_gram59_right.bind (run row21995Orientation.signs 15 0xb6909083439191b0a3b898b390839460b31098b3a8b280b1b351b251b051)) = box21995_9_gram61_run0 := by decide +kernel

private theorem box21995_9_gram61_run : box21995_9_gram59_right.bind (run row21995Orientation.signs 15 0xb6909083439191b0a3b898b390839460b31098b3a8b280b1b351b251b051) = box21995_9_gram61_run0 :=
  box21995_9_gram61_run0_eq

private def box21995_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram61_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram61_left : Option (Grid 12) := box21995_9_gram61_leftRows.map Grid.ofRows
private theorem box21995_9_gram61_left_eq : splitChild? row21995Orientation.signs box21995_9_gram61_run0 0 0 0 5 (202109003272358) false = box21995_9_gram61_left := by decide +kernel

private def box21995_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram61_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram61_right : Option (Grid 12) := box21995_9_gram61_rightRows.map Grid.ofRows
private theorem box21995_9_gram61_right_eq : splitChild? row21995Orientation.signs box21995_9_gram61_run0 0 0 0 5 (202109003272358) true = box21995_9_gram61_right := by decide +kernel

private def box21995_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram61_left.bind (run row21995Orientation.signs 32 0xb06440b1b4a1b690b460a1b8a164a8939083a342a2b142b140b14351a6b061b0b4a0b690b49094603210a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_9_gram62_run0 : Option (Grid 12) := box21995_9_gram62_run0Rows.map Grid.ofRows
private theorem box21995_9_gram62_run0_eq : (box21995_9_gram61_left.bind (run row21995Orientation.signs 32 0xb06440b1b4a1b690b460a1b8a164a8939083a342a2b142b140b14351a6b061b0b4a0b690b49094603210a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b490b46021505310)) = box21995_9_gram62_run0 := by decide +kernel

private def box21995_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram62_run0.bind (run row21995Orientation.signs 9 0xb06440b1b4a1b690b460a1b8a164a8939083))).map Grid.toRows)
private def box21995_9_gram62_run32 : Option (Grid 12) := box21995_9_gram62_run32Rows.map Grid.ofRows
private theorem box21995_9_gram62_run32_eq : (box21995_9_gram62_run0.bind (run row21995Orientation.signs 9 0xb06440b1b4a1b690b460a1b8a164a8939083)) = box21995_9_gram62_run32 := by decide +kernel

private theorem box21995_9_gram62_run : box21995_9_gram61_left.bind (run row21995Orientation.signs 41 0xb06440b1b4a1b690b460a1b8a164a8939083a342a2b142b140b14351a6b061b0b4a0b690b49094603210a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b490b46021505310) = box21995_9_gram62_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb06440b1b4a1b690b460a1b8a164a8939083a342a2b142b140b14351a6b061b0b4a0b690b49094603210a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b490b46021505310 box21995_9_gram62_run0_eq (box21995_9_gram62_run32_eq)

def box21995_9_gram62 : Tree 12 := .close 41 0xb06440b1b4a1b690b460a1b8a164a8939083a342a2b142b140b14351a6b061b0b4a0b690b49094603210a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b140b1b351b251b051b490b46021505310
private theorem box21995_9_gram62_checked : box21995_9_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram62_run (by decide +kernel)

private def box21995_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram61_right.bind (run row21995Orientation.signs 25 0xa490a9609460a640a094a064a0b39083805340b1a6b094b0b4a0b4909460a3b898b3a0b3a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram63_run0 : Option (Grid 12) := box21995_9_gram63_run0Rows.map Grid.ofRows
private theorem box21995_9_gram63_run0_eq : (box21995_9_gram61_right.bind (run row21995Orientation.signs 25 0xa490a9609460a640a094a064a0b39083805340b1a6b094b0b4a0b4909460a3b898b3a0b3a8b2a0b2b351b251b05121505310)) = box21995_9_gram63_run0 := by decide +kernel

private theorem box21995_9_gram63_run : box21995_9_gram61_right.bind (run row21995Orientation.signs 25 0xa490a9609460a640a094a064a0b39083805340b1a6b094b0b4a0b4909460a3b898b3a0b3a8b2a0b2b351b251b05121505310) = box21995_9_gram63_run0 :=
  box21995_9_gram63_run0_eq

def box21995_9_gram63 : Tree 12 := .close 25 0xa490a9609460a640a094a064a0b39083805340b1a6b094b0b4a0b4909460a3b898b3a0b3a8b2a0b2b351b251b05121505310
private theorem box21995_9_gram63_checked : box21995_9_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram63_run (by decide +kernel)

def box21995_9_gram61 : Tree 12 := .split 15 0xb6909083439191b0a3b898b390839460b31098b3a8b280b1b351b251b051 0 5 (202109003272358) box21995_9_gram62 box21995_9_gram63
private theorem box21995_9_gram61_checked : box21995_9_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram61_run box21995_9_gram61_left_eq box21995_9_gram61_right_eq box21995_9_gram62_checked box21995_9_gram63_checked

def box21995_9_gram59 : Tree 12 := .split 10 0xa3b82153a8b2a3b232108053b351b25121505310 1 11 (74817066523810) box21995_9_gram60 box21995_9_gram61
private theorem box21995_9_gram59_checked : box21995_9_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram59_run box21995_9_gram59_left_eq box21995_9_gram59_right_eq box21995_9_gram60_checked box21995_9_gram61_checked

def box21995_9_gram53 : Tree 12 := .split 0 0x0 0 5 (196735764336875) box21995_9_gram54 box21995_9_gram59
private theorem box21995_9_gram53_checked : box21995_9_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram53_run box21995_9_gram53_left_eq box21995_9_gram53_right_eq box21995_9_gram54_checked box21995_9_gram59_checked

private theorem box21995_9_gram64_run : box21995_9_gram52_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram52_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram52_right

private def box21995_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram52_right 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram64_left : Option (Grid 12) := box21995_9_gram64_leftRows.map Grid.ofRows
private theorem box21995_9_gram64_left_eq : splitChild? row21995Orientation.signs box21995_9_gram52_right 0 0 0 5 (196735764336875) false = box21995_9_gram64_left := by decide +kernel

private def box21995_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram52_right 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram64_right : Option (Grid 12) := box21995_9_gram64_rightRows.map Grid.ofRows
private theorem box21995_9_gram64_right_eq : splitChild? row21995Orientation.signs box21995_9_gram52_right 0 0 0 5 (196735764336875) true = box21995_9_gram64_right := by decide +kernel

private def box21995_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram64_left.bind (run row21995Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box21995_9_gram65_run0 : Option (Grid 12) := box21995_9_gram65_run0Rows.map Grid.ofRows
private theorem box21995_9_gram65_run0_eq : (box21995_9_gram64_left.bind (run row21995Orientation.signs 2 0x32505310)) = box21995_9_gram65_run0 := by decide +kernel

private theorem box21995_9_gram65_run : box21995_9_gram64_left.bind (run row21995Orientation.signs 2 0x32505310) = box21995_9_gram65_run0 :=
  box21995_9_gram65_run0_eq

private def box21995_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram65_run0 0 0 1 11 (86261435337565) false).map Grid.toRows)
private def box21995_9_gram65_left : Option (Grid 12) := box21995_9_gram65_leftRows.map Grid.ofRows
private theorem box21995_9_gram65_left_eq : splitChild? row21995Orientation.signs box21995_9_gram65_run0 0 0 1 11 (86261435337565) false = box21995_9_gram65_left := by decide +kernel

private def box21995_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram65_run0 0 0 1 11 (86261435337565) true).map Grid.toRows)
private def box21995_9_gram65_right : Option (Grid 12) := box21995_9_gram65_rightRows.map Grid.ofRows
private theorem box21995_9_gram65_right_eq : splitChild? row21995Orientation.signs box21995_9_gram65_run0 0 0 1 11 (86261435337565) true = box21995_9_gram65_right := by decide +kernel

private def box21995_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram65_left.bind (run row21995Orientation.signs 2 0x825385b1))).map Grid.toRows)
private def box21995_9_gram66_run0 : Option (Grid 12) := box21995_9_gram66_run0Rows.map Grid.ofRows
private theorem box21995_9_gram66_run0_eq : (box21995_9_gram65_left.bind (run row21995Orientation.signs 2 0x825385b1)) = box21995_9_gram66_run0 := by decide +kernel

private theorem box21995_9_gram66_run : box21995_9_gram65_left.bind (run row21995Orientation.signs 2 0x825385b1) = box21995_9_gram66_run0 :=
  box21995_9_gram66_run0_eq

private def box21995_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram66_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram66_left : Option (Grid 12) := box21995_9_gram66_leftRows.map Grid.ofRows
private theorem box21995_9_gram66_left_eq : splitChild? row21995Orientation.signs box21995_9_gram66_run0 0 0 0 5 (191362525401392) false = box21995_9_gram66_left := by decide +kernel

private def box21995_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram66_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram66_right : Option (Grid 12) := box21995_9_gram66_rightRows.map Grid.ofRows
private theorem box21995_9_gram66_right_eq : splitChild? row21995Orientation.signs box21995_9_gram66_run0 0 0 0 5 (191362525401392) true = box21995_9_gram66_right := by decide +kernel

private def box21995_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram66_left.bind (run row21995Orientation.signs 32 0xb481b46084ba40b1b4a1a8918491b460a1b8a1648493a13243914091a6b091b061b0b6909460a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram67_run0 : Option (Grid 12) := box21995_9_gram67_run0Rows.map Grid.ofRows
private theorem box21995_9_gram67_run0_eq : (box21995_9_gram66_left.bind (run row21995Orientation.signs 32 0xb481b46084ba40b1b4a1a8918491b460a1b8a1648493a13243914091a6b091b061b0b6909460a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310)) = box21995_9_gram67_run0 := by decide +kernel

private def box21995_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram67_run0.bind (run row21995Orientation.signs 4 0xb481b46084ba40b1))).map Grid.toRows)
private def box21995_9_gram67_run32 : Option (Grid 12) := box21995_9_gram67_run32Rows.map Grid.ofRows
private theorem box21995_9_gram67_run32_eq : (box21995_9_gram67_run0.bind (run row21995Orientation.signs 4 0xb481b46084ba40b1)) = box21995_9_gram67_run32 := by decide +kernel

private theorem box21995_9_gram67_run : box21995_9_gram66_left.bind (run row21995Orientation.signs 36 0xb481b46084ba40b1b4a1a8918491b460a1b8a1648493a13243914091a6b091b061b0b6909460a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310) = box21995_9_gram67_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb481b46084ba40b1b4a1a8918491b460a1b8a1648493a13243914091a6b091b061b0b6909460a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310 box21995_9_gram67_run0_eq (box21995_9_gram67_run32_eq)

def box21995_9_gram67 : Tree 12 := .close 36 0xb481b46084ba40b1b4a1a8918491b460a1b8a1648493a13243914091a6b091b061b0b6909460a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310
private theorem box21995_9_gram67_checked : box21995_9_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram67_run (by decide +kernel)

private def box21995_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram66_right.bind (run row21995Orientation.signs 32 0x219691a461a492a3a6b1a321946061a4a16440b1a6b091b061b0b4a0b690b4909460a3b8a1b8a0b392839083a8b2a132a3b898b382538053a8b2a3b2a0b2a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram68_run0 : Option (Grid 12) := box21995_9_gram68_run0Rows.map Grid.ofRows
private theorem box21995_9_gram68_run0_eq : (box21995_9_gram66_right.bind (run row21995Orientation.signs 32 0x219691a461a492a3a6b1a321946061a4a16440b1a6b091b061b0b4a0b690b4909460a3b8a1b8a0b392839083a8b2a132a3b898b382538053a8b2a3b2a0b2a2b1b351b251b051325021505310)) = box21995_9_gram68_run0 := by decide +kernel

private def box21995_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram68_run0.bind (run row21995Orientation.signs 6 0x219691a461a492a3a6b1a321))).map Grid.toRows)
private def box21995_9_gram68_run32 : Option (Grid 12) := box21995_9_gram68_run32Rows.map Grid.ofRows
private theorem box21995_9_gram68_run32_eq : (box21995_9_gram68_run0.bind (run row21995Orientation.signs 6 0x219691a461a492a3a6b1a321)) = box21995_9_gram68_run32 := by decide +kernel

private theorem box21995_9_gram68_run : box21995_9_gram66_right.bind (run row21995Orientation.signs 38 0x219691a461a492a3a6b1a321946061a4a16440b1a6b091b061b0b4a0b690b4909460a3b8a1b8a0b392839083a8b2a132a3b898b382538053a8b2a3b2a0b2a2b1b351b251b051325021505310) = box21995_9_gram68_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x219691a461a492a3a6b1a321946061a4a16440b1a6b091b061b0b4a0b690b4909460a3b8a1b8a0b392839083a8b2a132a3b898b382538053a8b2a3b2a0b2a2b1b351b251b051325021505310 box21995_9_gram68_run0_eq (box21995_9_gram68_run32_eq)

def box21995_9_gram68 : Tree 12 := .close 38 0x219691a461a492a3a6b1a321946061a4a16440b1a6b091b061b0b4a0b690b4909460a3b8a1b8a0b392839083a8b2a132a3b898b382538053a8b2a3b2a0b2a2b1b351b251b051325021505310
private theorem box21995_9_gram68_checked : box21995_9_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram68_run (by decide +kernel)

def box21995_9_gram66 : Tree 12 := .split 2 0x825385b1 0 5 (191362525401392) box21995_9_gram67 box21995_9_gram68
private theorem box21995_9_gram66_checked : box21995_9_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram66_run box21995_9_gram66_left_eq box21995_9_gram66_right_eq box21995_9_gram67_checked box21995_9_gram68_checked

private def box21995_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram65_right.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_9_gram69_run0 : Option (Grid 12) := box21995_9_gram69_run0Rows.map Grid.ofRows
private theorem box21995_9_gram69_run0_eq : (box21995_9_gram65_right.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_9_gram69_run0 := by decide +kernel

private theorem box21995_9_gram69_run : box21995_9_gram65_right.bind (run row21995Orientation.signs 1 0x85b1) = box21995_9_gram69_run0 :=
  box21995_9_gram69_run0_eq

private def box21995_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram69_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram69_left : Option (Grid 12) := box21995_9_gram69_leftRows.map Grid.ofRows
private theorem box21995_9_gram69_left_eq : splitChild? row21995Orientation.signs box21995_9_gram69_run0 0 0 0 5 (191362525401392) false = box21995_9_gram69_left := by decide +kernel

private def box21995_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram69_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram69_right : Option (Grid 12) := box21995_9_gram69_rightRows.map Grid.ofRows
private theorem box21995_9_gram69_right_eq : splitChild? row21995Orientation.signs box21995_9_gram69_run0 0 0 0 5 (191362525401392) true = box21995_9_gram69_right := by decide +kernel

private def box21995_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram69_left.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0b6909460a3b8738598b3a2b3a0b380b39083a8b27532713270327120b3103210a3b8738598b3825380537053a8b2a3b2a0b2703282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram70_run0 : Option (Grid 12) := box21995_9_gram70_run0Rows.map Grid.ofRows
private theorem box21995_9_gram70_run0_eq : (box21995_9_gram69_left.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0b6909460a3b8738598b3a2b3a0b380b39083a8b27532713270327120b3103210a3b8738598b3825380537053a8b2a3b2a0b2703282b1b351b251b05121505310)) = box21995_9_gram70_run0 := by decide +kernel

private def box21995_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram70_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0))).map Grid.toRows)
private def box21995_9_gram70_run32 : Option (Grid 12) := box21995_9_gram70_run32Rows.map Grid.ofRows
private theorem box21995_9_gram70_run32_eq : (box21995_9_gram70_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0)) = box21995_9_gram70_run32 := by decide +kernel

private def box21995_9_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram70_run32.bind (run row21995Orientation.signs 20 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a1))).map Grid.toRows)
private def box21995_9_gram70_run64 : Option (Grid 12) := box21995_9_gram70_run64Rows.map Grid.ofRows
private theorem box21995_9_gram70_run64_eq : (box21995_9_gram70_run32.bind (run row21995Orientation.signs 20 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a1)) = box21995_9_gram70_run64 := by decide +kernel

private theorem box21995_9_gram70_run : box21995_9_gram69_left.bind (run row21995Orientation.signs 84 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0b6909460a3b8738598b3a2b3a0b380b39083a8b27532713270327120b3103210a3b8738598b3825380537053a8b2a3b2a0b2703282b1b351b251b05121505310) = box21995_9_gram70_run64 :=
  run_from_eq row21995Orientation.signs 32 52 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0b6909460a3b8738598b3a2b3a0b380b39083a8b27532713270327120b3103210a3b8738598b3825380537053a8b2a3b2a0b2703282b1b351b251b05121505310 box21995_9_gram70_run0_eq (run_from_eq row21995Orientation.signs 32 20 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0 box21995_9_gram70_run32_eq (box21995_9_gram70_run64_eq))

def box21995_9_gram70 : Tree 12 := .close 84 0x7462764276b142b1b7a1b2a1b481a271b261b62184ba74ba81baa18771a461a4a164a8b174b1b4a18491b781a6b0b46074baa1b8a187a087a1647052b732a0b1a8914091a6b091b061b0b690b46094607385a164a0b3849390837532a13243914091a6b091b061b0b6909460a3b8738598b3a2b3a0b380b39083a8b27532713270327120b3103210a3b8738598b3825380537053a8b2a3b2a0b2703282b1b351b251b05121505310
private theorem box21995_9_gram70_checked : box21995_9_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram70_run (by decide +kernel)

private def box21995_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram69_right.bind (run row21995Orientation.signs 32 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532a1324091a6b091b061b0b6909460a3b8738598b3a2b3a0b39083a8b2b7207120b3103210a3b898b3825380537053a8b2a3b2a0b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram71_run0 : Option (Grid 12) := box21995_9_gram71_run0Rows.map Grid.ofRows
private theorem box21995_9_gram71_run0_eq : (box21995_9_gram69_right.bind (run row21995Orientation.signs 32 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532a1324091a6b091b061b0b6909460a3b8738598b3a2b3a0b39083a8b2b7207120b3103210a3b898b3825380537053a8b2a3b2a0b27032b351b251b05121505310)) = box21995_9_gram71_run0 := by decide +kernel

private def box21995_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram71_run0.bind (run row21995Orientation.signs 32 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532))).map Grid.toRows)
private def box21995_9_gram71_run32 : Option (Grid 12) := box21995_9_gram71_run32Rows.map Grid.ofRows
private theorem box21995_9_gram71_run32_eq : (box21995_9_gram71_run0.bind (run row21995Orientation.signs 32 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532)) = box21995_9_gram71_run32 := by decide +kernel

private def box21995_9_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram71_run32.bind (run row21995Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box21995_9_gram71_run64 : Option (Grid 12) := box21995_9_gram71_run64Rows.map Grid.ofRows
private theorem box21995_9_gram71_run64_eq : (box21995_9_gram71_run32.bind (run row21995Orientation.signs 1 0x21a7)) = box21995_9_gram71_run64 := by decide +kernel

private theorem box21995_9_gram71_run : box21995_9_gram69_right.bind (run row21995Orientation.signs 65 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532a1324091a6b091b061b0b6909460a3b8738598b3a2b3a0b39083a8b2b7207120b3103210a3b898b3825380537053a8b2a3b2a0b27032b351b251b05121505310) = box21995_9_gram71_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532a1324091a6b091b061b0b6909460a3b8738598b3a2b3a0b39083a8b2b7207120b3103210a3b898b3825380537053a8b2a3b2a0b27032b351b251b05121505310 box21995_9_gram71_run0_eq (run_from_eq row21995Orientation.signs 32 1 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532 box21995_9_gram71_run32_eq (box21995_9_gram71_run64_eq))

def box21995_9_gram71 : Tree 12 := .close 65 0x21a7a287219671a461a4a164a2538253a8b1a5b185b174b1b4a1a3b0a69074ba81baa3b8a1b8a194a164b732a0b1a891a6b092b0b46094607385a164a0b390837532a1324091a6b091b061b0b6909460a3b8738598b3a2b3a0b39083a8b2b7207120b3103210a3b898b3825380537053a8b2a3b2a0b27032b351b251b05121505310
private theorem box21995_9_gram71_checked : box21995_9_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram71_run (by decide +kernel)

def box21995_9_gram69 : Tree 12 := .split 1 0x85b1 0 5 (191362525401392) box21995_9_gram70 box21995_9_gram71
private theorem box21995_9_gram69_checked : box21995_9_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram69_run box21995_9_gram69_left_eq box21995_9_gram69_right_eq box21995_9_gram70_checked box21995_9_gram71_checked

def box21995_9_gram65 : Tree 12 := .split 2 0x32505310 1 11 (86261435337565) box21995_9_gram66 box21995_9_gram69
private theorem box21995_9_gram65_checked : box21995_9_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram65_run box21995_9_gram65_left_eq box21995_9_gram65_right_eq box21995_9_gram66_checked box21995_9_gram69_checked

private def box21995_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram64_right.bind (run row21995Orientation.signs 4 0x2153325021505310))).map Grid.toRows)
private def box21995_9_gram72_run0 : Option (Grid 12) := box21995_9_gram72_run0Rows.map Grid.ofRows
private theorem box21995_9_gram72_run0_eq : (box21995_9_gram64_right.bind (run row21995Orientation.signs 4 0x2153325021505310)) = box21995_9_gram72_run0 := by decide +kernel

private theorem box21995_9_gram72_run : box21995_9_gram64_right.bind (run row21995Orientation.signs 4 0x2153325021505310) = box21995_9_gram72_run0 :=
  box21995_9_gram72_run0_eq

private def box21995_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram72_run0 0 0 1 11 (86261435337565) false).map Grid.toRows)
private def box21995_9_gram72_left : Option (Grid 12) := box21995_9_gram72_leftRows.map Grid.ofRows
private theorem box21995_9_gram72_left_eq : splitChild? row21995Orientation.signs box21995_9_gram72_run0 0 0 1 11 (86261435337565) false = box21995_9_gram72_left := by decide +kernel

private def box21995_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram72_run0 0 0 1 11 (86261435337565) true).map Grid.toRows)
private def box21995_9_gram72_right : Option (Grid 12) := box21995_9_gram72_rightRows.map Grid.ofRows
private theorem box21995_9_gram72_right_eq : splitChild? row21995Orientation.signs box21995_9_gram72_run0 0 0 1 11 (86261435337565) true = box21995_9_gram72_right := by decide +kernel

private def box21995_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram72_left.bind (run row21995Orientation.signs 16 0x40b1b490b46040b143b0b690b49094609083a3b898b38053a8b2b351b251b051))).map Grid.toRows)
private def box21995_9_gram73_run0 : Option (Grid 12) := box21995_9_gram73_run0Rows.map Grid.ofRows
private theorem box21995_9_gram73_run0_eq : (box21995_9_gram72_left.bind (run row21995Orientation.signs 16 0x40b1b490b46040b143b0b690b49094609083a3b898b38053a8b2b351b251b051)) = box21995_9_gram73_run0 := by decide +kernel

private theorem box21995_9_gram73_run : box21995_9_gram72_left.bind (run row21995Orientation.signs 16 0x40b1b490b46040b143b0b690b49094609083a3b898b38053a8b2b351b251b051) = box21995_9_gram73_run0 :=
  box21995_9_gram73_run0_eq

private def box21995_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram73_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram73_left : Option (Grid 12) := box21995_9_gram73_leftRows.map Grid.ofRows
private theorem box21995_9_gram73_left_eq : splitChild? row21995Orientation.signs box21995_9_gram73_run0 0 0 0 5 (202109003272358) false = box21995_9_gram73_left := by decide +kernel

private def box21995_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram73_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram73_right : Option (Grid 12) := box21995_9_gram73_rightRows.map Grid.ofRows
private theorem box21995_9_gram73_right_eq : splitChild? row21995Orientation.signs box21995_9_gram73_run0 0 0 0 5 (202109003272358) true = box21995_9_gram73_right := by decide +kernel

private def box21995_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram73_left.bind (run row21995Orientation.signs 32 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8a1b8a16498b3a0b390838153a13285b140b1a6b061b0b690b4909460b310a3b898b3a2b3a0b390838053a8b2a3b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_9_gram74_run0 : Option (Grid 12) := box21995_9_gram74_run0Rows.map Grid.ofRows
private theorem box21995_9_gram74_run0_eq : (box21995_9_gram73_left.bind (run row21995Orientation.signs 32 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8a1b8a16498b3a0b390838153a13285b140b1a6b061b0b690b4909460b310a3b898b3a2b3a0b390838053a8b2a3b2a0b240b1b351b251b051b490b46021505310)) = box21995_9_gram74_run0 := by decide +kernel

private def box21995_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram74_run0.bind (run row21995Orientation.signs 24 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8))).map Grid.toRows)
private def box21995_9_gram74_run32 : Option (Grid 12) := box21995_9_gram74_run32Rows.map Grid.ofRows
private theorem box21995_9_gram74_run32_eq : (box21995_9_gram74_run0.bind (run row21995Orientation.signs 24 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8)) = box21995_9_gram74_run32 := by decide +kernel

private theorem box21995_9_gram74_run : box21995_9_gram73_left.bind (run row21995Orientation.signs 56 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8a1b8a16498b3a0b390838153a13285b140b1a6b061b0b690b4909460b310a3b898b3a2b3a0b390838053a8b2a3b2a0b240b1b351b251b051b490b46021505310) = box21995_9_gram74_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8a1b8a16498b3a0b390838153a13285b140b1a6b061b0b690b4909460b310a3b898b3a2b3a0b390838053a8b2a3b2a0b240b1b351b251b051b490b46021505310 box21995_9_gram74_run0_eq (box21995_9_gram74_run32_eq)

def box21995_9_gram74 : Tree 12 := .close 56 0xa941a931a32194b091b0b4a09460a3b8a1b891a4a194a0b39083815385b140b1b4a1a89194b091b0b4a0b4909460a3b8a1b8a16498b3a0b390838153a13285b140b1a6b061b0b690b4909460b310a3b898b3a2b3a0b390838053a8b2a3b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_9_gram74_checked : box21995_9_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram74_run (by decide +kernel)

private def box21995_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram73_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8938153a34285b1a2b142b14351a6b091b061b0b4a0b690b49094603210a1b8a1b598b3a5b3a0b3908381538053a8b2a3b2a0b254b140b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_9_gram75_run0 : Option (Grid 12) := box21995_9_gram75_run0Rows.map Grid.ofRows
private theorem box21995_9_gram75_run0_eq : (box21995_9_gram73_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8938153a34285b1a2b142b14351a6b091b061b0b4a0b690b49094603210a1b8a1b598b3a5b3a0b3908381538053a8b2a3b2a0b254b140b1b351b251b051b490b46021505310)) = box21995_9_gram75_run0 := by decide +kernel

private def box21995_9_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram75_run0.bind (run row21995Orientation.signs 8 0x853181baa1b8a194a164a8938153a342))).map Grid.toRows)
private def box21995_9_gram75_run32 : Option (Grid 12) := box21995_9_gram75_run32Rows.map Grid.ofRows
private theorem box21995_9_gram75_run32_eq : (box21995_9_gram75_run0.bind (run row21995Orientation.signs 8 0x853181baa1b8a194a164a8938153a342)) = box21995_9_gram75_run32 := by decide +kernel

private theorem box21995_9_gram75_run : box21995_9_gram73_right.bind (run row21995Orientation.signs 40 0x853181baa1b8a194a164a8938153a34285b1a2b142b14351a6b091b061b0b4a0b690b49094603210a1b8a1b598b3a5b3a0b3908381538053a8b2a3b2a0b254b140b1b351b251b051b490b46021505310) = box21995_9_gram75_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x853181baa1b8a194a164a8938153a34285b1a2b142b14351a6b091b061b0b4a0b690b49094603210a1b8a1b598b3a5b3a0b3908381538053a8b2a3b2a0b254b140b1b351b251b051b490b46021505310 box21995_9_gram75_run0_eq (box21995_9_gram75_run32_eq)

def box21995_9_gram75 : Tree 12 := .close 40 0x853181baa1b8a194a164a8938153a34285b1a2b142b14351a6b091b061b0b4a0b690b49094603210a1b8a1b598b3a5b3a0b3908381538053a8b2a3b2a0b254b140b1b351b251b051b490b46021505310
private theorem box21995_9_gram75_checked : box21995_9_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram75_run (by decide +kernel)

def box21995_9_gram73 : Tree 12 := .split 16 0x40b1b490b46040b143b0b690b49094609083a3b898b38053a8b2b351b251b051 0 5 (202109003272358) box21995_9_gram74 box21995_9_gram75
private theorem box21995_9_gram73_checked : box21995_9_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram73_run box21995_9_gram73_left_eq box21995_9_gram73_right_eq box21995_9_gram74_checked box21995_9_gram75_checked

private def box21995_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram72_right.bind (run row21995Orientation.signs 5 0xa3b898b3a8b2b351b251))).map Grid.toRows)
private def box21995_9_gram76_run0 : Option (Grid 12) := box21995_9_gram76_run0Rows.map Grid.ofRows
private theorem box21995_9_gram76_run0_eq : (box21995_9_gram72_right.bind (run row21995Orientation.signs 5 0xa3b898b3a8b2b351b251)) = box21995_9_gram76_run0 := by decide +kernel

private theorem box21995_9_gram76_run : box21995_9_gram72_right.bind (run row21995Orientation.signs 5 0xa3b898b3a8b2b351b251) = box21995_9_gram76_run0 :=
  box21995_9_gram76_run0_eq

private def box21995_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram76_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram76_left : Option (Grid 12) := box21995_9_gram76_leftRows.map Grid.ofRows
private theorem box21995_9_gram76_left_eq : splitChild? row21995Orientation.signs box21995_9_gram76_run0 0 0 0 5 (202109003272358) false = box21995_9_gram76_left := by decide +kernel

private def box21995_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram76_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram76_right : Option (Grid 12) := box21995_9_gram76_rightRows.map Grid.ofRows
private theorem box21995_9_gram76_right_eq : splitChild? row21995Orientation.signs box21995_9_gram76_run0 0 0 0 5 (202109003272358) true = box21995_9_gram76_right := by decide +kernel

private def box21995_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram76_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b140b1a6b091b061b0b690b4909460a164a0b39083a13240b161b0b690a690b49094603210a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram77_run0 : Option (Grid 12) := box21995_9_gram77_run0Rows.map Grid.ofRows
private theorem box21995_9_gram77_run0_eq : (box21995_9_gram76_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b140b1a6b091b061b0b690b4909460a164a0b39083a13240b161b0b690a690b49094603210a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310)) = box21995_9_gram77_run0 := by decide +kernel

private def box21995_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram77_run0.bind (run row21995Orientation.signs 12 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b1))).map Grid.toRows)
private def box21995_9_gram77_run32 : Option (Grid 12) := box21995_9_gram77_run32Rows.map Grid.ofRows
private theorem box21995_9_gram77_run32_eq : (box21995_9_gram77_run0.bind (run row21995Orientation.signs 12 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b1)) = box21995_9_gram77_run32 := by decide +kernel

private theorem box21995_9_gram77_run : box21995_9_gram76_left.bind (run row21995Orientation.signs 44 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b140b1a6b091b061b0b690b4909460a164a0b39083a13240b161b0b690a690b49094603210a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310) = box21995_9_gram77_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b140b1a6b091b061b0b690b4909460a164a0b39083a13240b161b0b690a690b49094603210a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310 box21995_9_gram77_run0_eq (box21995_9_gram77_run32_eq)

def box21995_9_gram77 : Tree 12 := .close 44 0x803181baa1b8a1648153a8b185b1a891a690a094a164a0b140b1a6b091b061b0b690b4909460a164a0b39083a13240b161b0b690a690b49094603210a3b898b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_9_gram77_checked : box21995_9_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram77_run (by decide +kernel)

private def box21995_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram76_right.bind (run row21995Orientation.signs 32 0x41baa1b8a194815385b1a89194b091b0b4a0b4909460a164a0b3908340b161b0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram78_run0 : Option (Grid 12) := box21995_9_gram78_run0Rows.map Grid.ofRows
private theorem box21995_9_gram78_run0_eq : (box21995_9_gram76_right.bind (run row21995Orientation.signs 32 0x41baa1b8a194815385b1a89194b091b0b4a0b4909460a164a0b3908340b161b0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310)) = box21995_9_gram78_run0 := by decide +kernel

private def box21995_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram78_run0.bind (run row21995Orientation.signs 3 0x41baa1b8a194))).map Grid.toRows)
private def box21995_9_gram78_run32 : Option (Grid 12) := box21995_9_gram78_run32Rows.map Grid.ofRows
private theorem box21995_9_gram78_run32_eq : (box21995_9_gram78_run0.bind (run row21995Orientation.signs 3 0x41baa1b8a194)) = box21995_9_gram78_run32 := by decide +kernel

private theorem box21995_9_gram78_run : box21995_9_gram76_right.bind (run row21995Orientation.signs 35 0x41baa1b8a194815385b1a89194b091b0b4a0b4909460a164a0b3908340b161b0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310) = box21995_9_gram78_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x41baa1b8a194815385b1a89194b091b0b4a0b4909460a164a0b3908340b161b0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310 box21995_9_gram78_run0_eq (box21995_9_gram78_run32_eq)

def box21995_9_gram78 : Tree 12 := .close 35 0x41baa1b8a194815385b1a89194b091b0b4a0b4909460a164a0b3908340b161b0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310
private theorem box21995_9_gram78_checked : box21995_9_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram78_run (by decide +kernel)

def box21995_9_gram76 : Tree 12 := .split 5 0xa3b898b3a8b2b351b251 0 5 (202109003272358) box21995_9_gram77 box21995_9_gram78
private theorem box21995_9_gram76_checked : box21995_9_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram76_run box21995_9_gram76_left_eq box21995_9_gram76_right_eq box21995_9_gram77_checked box21995_9_gram78_checked

def box21995_9_gram72 : Tree 12 := .split 4 0x2153325021505310 1 11 (86261435337565) box21995_9_gram73 box21995_9_gram76
private theorem box21995_9_gram72_checked : box21995_9_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram72_run box21995_9_gram72_left_eq box21995_9_gram72_right_eq box21995_9_gram73_checked box21995_9_gram76_checked

def box21995_9_gram64 : Tree 12 := .split 0 0x0 0 5 (196735764336875) box21995_9_gram65 box21995_9_gram72
private theorem box21995_9_gram64_checked : box21995_9_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram64_run box21995_9_gram64_left_eq box21995_9_gram64_right_eq box21995_9_gram65_checked box21995_9_gram72_checked

def box21995_9_gram52 : Tree 12 := .split 0 0x0 1 11 (80539250930688) box21995_9_gram53 box21995_9_gram64
theorem box21995_9_gram52_checked : box21995_9_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram52_run box21995_9_gram52_left_eq box21995_9_gram52_right_eq box21995_9_gram53_checked box21995_9_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
