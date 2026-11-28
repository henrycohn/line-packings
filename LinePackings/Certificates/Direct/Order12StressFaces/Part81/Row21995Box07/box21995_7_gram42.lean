module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_7_gram42_run : box21995_7_gram26_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram26_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram26_right

private def box21995_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram26_right 0 0 1 11 (79145591760653) false).map Grid.toRows)
private def box21995_7_gram42_left : Option (Grid 12) := box21995_7_gram42_leftRows.map Grid.ofRows
private theorem box21995_7_gram42_left_eq : splitChild? row21995Orientation.signs box21995_7_gram26_right 0 0 1 11 (79145591760653) false = box21995_7_gram42_left := by decide +kernel

private def box21995_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram26_right 0 0 1 11 (79145591760653) true).map Grid.toRows)
private def box21995_7_gram42_right : Option (Grid 12) := box21995_7_gram42_rightRows.map Grid.ofRows
private theorem box21995_7_gram42_right_eq : splitChild? row21995Orientation.signs box21995_7_gram26_right 0 0 1 11 (79145591760653) true = box21995_7_gram42_right := by decide +kernel

private theorem box21995_7_gram43_run : box21995_7_gram42_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram42_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram42_left

private def box21995_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram42_left 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram43_left : Option (Grid 12) := box21995_7_gram43_leftRows.map Grid.ofRows
private theorem box21995_7_gram43_left_eq : splitChild? row21995Orientation.signs box21995_7_gram42_left 0 0 0 5 (195988626297236) false = box21995_7_gram43_left := by decide +kernel

private def box21995_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram42_left 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram43_right : Option (Grid 12) := box21995_7_gram43_rightRows.map Grid.ofRows
private theorem box21995_7_gram43_right_eq : splitChild? row21995Orientation.signs box21995_7_gram42_left 0 0 0 5 (195988626297236) true = box21995_7_gram43_right := by decide +kernel

private def box21995_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram43_left.bind (run row21995Orientation.signs 7 0xb4608253b6903210b05121505310))).map Grid.toRows)
private def box21995_7_gram44_run0 : Option (Grid 12) := box21995_7_gram44_run0Rows.map Grid.ofRows
private theorem box21995_7_gram44_run0_eq : (box21995_7_gram43_left.bind (run row21995Orientation.signs 7 0xb4608253b6903210b05121505310)) = box21995_7_gram44_run0 := by decide +kernel

private theorem box21995_7_gram44_run : box21995_7_gram43_left.bind (run row21995Orientation.signs 7 0xb4608253b6903210b05121505310) = box21995_7_gram44_run0 :=
  box21995_7_gram44_run0_eq

private def box21995_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram44_run0 0 0 1 11 (73345692731866) false).map Grid.toRows)
private def box21995_7_gram44_left : Option (Grid 12) := box21995_7_gram44_leftRows.map Grid.ofRows
private theorem box21995_7_gram44_left_eq : splitChild? row21995Orientation.signs box21995_7_gram44_run0 0 0 1 11 (73345692731866) false = box21995_7_gram44_left := by decide +kernel

private def box21995_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram44_run0 0 0 1 11 (73345692731866) true).map Grid.toRows)
private def box21995_7_gram44_right : Option (Grid 12) := box21995_7_gram44_rightRows.map Grid.ofRows
private theorem box21995_7_gram44_right_eq : splitChild? row21995Orientation.signs box21995_7_gram44_run0 0 0 1 11 (73345692731866) true = box21995_7_gram44_right := by decide +kernel

private def box21995_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram44_left.bind (run row21995Orientation.signs 32 0xa184a164a8b1a6b184b1b4a18451b46084ba61a4a164849354b140b14391a6b091b061b0b4a0b6909083a0b1b460a1b898b3a8b2a132a2b1b310a3b8a1b48253a8b2a3b2a0b285b180b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram45_run0 : Option (Grid 12) := box21995_7_gram45_run0Rows.map Grid.ofRows
private theorem box21995_7_gram45_run0_eq : (box21995_7_gram44_left.bind (run row21995Orientation.signs 32 0xa184a164a8b1a6b184b1b4a18451b46084ba61a4a164849354b140b14391a6b091b061b0b4a0b6909083a0b1b460a1b898b3a8b2a132a2b1b310a3b8a1b48253a8b2a3b2a0b285b180b1b351b251b051)) = box21995_7_gram45_run0 := by decide +kernel

private def box21995_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram45_run0.bind (run row21995Orientation.signs 8 0xa184a164a8b1a6b184b1b4a18451b460))).map Grid.toRows)
private def box21995_7_gram45_run32 : Option (Grid 12) := box21995_7_gram45_run32Rows.map Grid.ofRows
private theorem box21995_7_gram45_run32_eq : (box21995_7_gram45_run0.bind (run row21995Orientation.signs 8 0xa184a164a8b1a6b184b1b4a18451b460)) = box21995_7_gram45_run32 := by decide +kernel

private theorem box21995_7_gram45_run : box21995_7_gram44_left.bind (run row21995Orientation.signs 40 0xa184a164a8b1a6b184b1b4a18451b46084ba61a4a164849354b140b14391a6b091b061b0b4a0b6909083a0b1b460a1b898b3a8b2a132a2b1b310a3b8a1b48253a8b2a3b2a0b285b180b1b351b251b051) = box21995_7_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa184a164a8b1a6b184b1b4a18451b46084ba61a4a164849354b140b14391a6b091b061b0b4a0b6909083a0b1b460a1b898b3a8b2a132a2b1b310a3b8a1b48253a8b2a3b2a0b285b180b1b351b251b051 box21995_7_gram45_run0_eq (box21995_7_gram45_run32_eq)

def box21995_7_gram45 : Tree 12 := .close 40 0xa184a164a8b1a6b184b1b4a18451b46084ba61a4a164849354b140b14391a6b091b061b0b4a0b6909083a0b1b460a1b898b3a8b2a132a2b1b310a3b8a1b48253a8b2a3b2a0b285b180b1b351b251b051
private theorem box21995_7_gram45_checked : box21995_7_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram45_run (by decide +kernel)

private def box21995_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram44_right.bind (run row21995Orientation.signs 19 0x405154b14391b46091b0b69094609083a3b898b3a8b2b31082538053a3b285b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram46_run0 : Option (Grid 12) := box21995_7_gram46_run0Rows.map Grid.ofRows
private theorem box21995_7_gram46_run0_eq : (box21995_7_gram44_right.bind (run row21995Orientation.signs 19 0x405154b14391b46091b0b69094609083a3b898b3a8b2b31082538053a3b285b1b351b251b051)) = box21995_7_gram46_run0 := by decide +kernel

private theorem box21995_7_gram46_run : box21995_7_gram44_right.bind (run row21995Orientation.signs 19 0x405154b14391b46091b0b69094609083a3b898b3a8b2b31082538053a3b285b1b351b251b051) = box21995_7_gram46_run0 :=
  box21995_7_gram46_run0_eq

private def box21995_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram46_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram46_left : Option (Grid 12) := box21995_7_gram46_leftRows.map Grid.ofRows
private theorem box21995_7_gram46_left_eq : splitChild? row21995Orientation.signs box21995_7_gram46_run0 0 0 0 5 (190611254248866) false = box21995_7_gram46_left := by decide +kernel

private def box21995_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram46_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram46_right : Option (Grid 12) := box21995_7_gram46_rightRows.map Grid.ofRows
private theorem box21995_7_gram46_right_eq : splitChild? row21995Orientation.signs box21995_7_gram46_run0 0 0 0 5 (190611254248866) true = box21995_7_gram46_right := by decide +kernel

private def box21995_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram46_left.bind (run row21995Orientation.signs 23 0xb06440b1b4a1b690a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram47_run0 : Option (Grid 12) := box21995_7_gram47_run0Rows.map Grid.ofRows
private theorem box21995_7_gram47_run0_eq : (box21995_7_gram46_left.bind (run row21995Orientation.signs 23 0xb06440b1b4a1b690a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310)) = box21995_7_gram47_run0 := by decide +kernel

private theorem box21995_7_gram47_run : box21995_7_gram46_left.bind (run row21995Orientation.signs 23 0xb06440b1b4a1b690a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310) = box21995_7_gram47_run0 :=
  box21995_7_gram47_run0_eq

def box21995_7_gram47 : Tree 12 := .close 23 0xb06440b1b4a1b690a1649083a6b061b0b690a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310
private theorem box21995_7_gram47_checked : box21995_7_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram47_run (by decide +kernel)

private def box21995_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram46_right.bind (run row21995Orientation.signs 32 0xa641a6b061b0b690a1b861a4a094a1649083a853a342a532a2b142b1a0b14351a541a6b061b0b690b46094603210a3b8a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_7_gram48_run0 : Option (Grid 12) := box21995_7_gram48_run0Rows.map Grid.ofRows
private theorem box21995_7_gram48_run0_eq : (box21995_7_gram46_right.bind (run row21995Orientation.signs 32 0xa641a6b061b0b690a1b861a4a094a1649083a853a342a532a2b142b1a0b14351a541a6b061b0b690b46094603210a3b8a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b1b351b251b051b46021505310)) = box21995_7_gram48_run0 := by decide +kernel

private def box21995_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram48_run0.bind (run row21995Orientation.signs 10 0xa641a6b061b0b690a1b861a4a094a1649083a853))).map Grid.toRows)
private def box21995_7_gram48_run32 : Option (Grid 12) := box21995_7_gram48_run32Rows.map Grid.ofRows
private theorem box21995_7_gram48_run32_eq : (box21995_7_gram48_run0.bind (run row21995Orientation.signs 10 0xa641a6b061b0b690a1b861a4a094a1649083a853)) = box21995_7_gram48_run32 := by decide +kernel

private theorem box21995_7_gram48_run : box21995_7_gram46_right.bind (run row21995Orientation.signs 42 0xa641a6b061b0b690a1b861a4a094a1649083a853a342a532a2b142b1a0b14351a541a6b061b0b690b46094603210a3b8a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b1b351b251b051b46021505310) = box21995_7_gram48_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xa641a6b061b0b690a1b861a4a094a1649083a853a342a532a2b142b1a0b14351a541a6b061b0b690b46094603210a3b8a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b1b351b251b051b46021505310 box21995_7_gram48_run0_eq (box21995_7_gram48_run32_eq)

def box21995_7_gram48 : Tree 12 := .close 42 0xa641a6b061b0b690a1b861a4a094a1649083a853a342a532a2b142b1a0b14351a541a6b061b0b690b46094603210a3b8a1b8a1b498b3a0b390838053a8b2a3b2a0b2a13254b1a2b1b351b251b051b46021505310
private theorem box21995_7_gram48_checked : box21995_7_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram48_run (by decide +kernel)

def box21995_7_gram46 : Tree 12 := .split 19 0x405154b14391b46091b0b69094609083a3b898b3a8b2b31082538053a3b285b1b351b251b051 0 5 (190611254248866) box21995_7_gram47 box21995_7_gram48
private theorem box21995_7_gram46_checked : box21995_7_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram46_run box21995_7_gram46_left_eq box21995_7_gram46_right_eq box21995_7_gram47_checked box21995_7_gram48_checked

def box21995_7_gram44 : Tree 12 := .split 7 0xb4608253b6903210b05121505310 1 11 (73345692731866) box21995_7_gram45 box21995_7_gram46
private theorem box21995_7_gram44_checked : box21995_7_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram44_run box21995_7_gram44_left_eq box21995_7_gram44_right_eq box21995_7_gram45_checked box21995_7_gram46_checked

private def box21995_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram43_right.bind (run row21995Orientation.signs 19 0x8253215332102153a3b2b4603210a3b82153a8b2b690321021538053b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram49_run0 : Option (Grid 12) := box21995_7_gram49_run0Rows.map Grid.ofRows
private theorem box21995_7_gram49_run0_eq : (box21995_7_gram43_right.bind (run row21995Orientation.signs 19 0x8253215332102153a3b2b4603210a3b82153a8b2b690321021538053b351b251b05121505310)) = box21995_7_gram49_run0 := by decide +kernel

private theorem box21995_7_gram49_run : box21995_7_gram43_right.bind (run row21995Orientation.signs 19 0x8253215332102153a3b2b4603210a3b82153a8b2b690321021538053b351b251b05121505310) = box21995_7_gram49_run0 :=
  box21995_7_gram49_run0_eq

private def box21995_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram49_run0 0 0 1 11 (73345692731866) false).map Grid.toRows)
private def box21995_7_gram49_left : Option (Grid 12) := box21995_7_gram49_leftRows.map Grid.ofRows
private theorem box21995_7_gram49_left_eq : splitChild? row21995Orientation.signs box21995_7_gram49_run0 0 0 1 11 (73345692731866) false = box21995_7_gram49_left := by decide +kernel

private def box21995_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram49_run0 0 0 1 11 (73345692731866) true).map Grid.toRows)
private def box21995_7_gram49_right : Option (Grid 12) := box21995_7_gram49_rightRows.map Grid.ofRows
private theorem box21995_7_gram49_right_eq : splitChild? row21995Orientation.signs box21995_7_gram49_run0 0 0 1 11 (73345692731866) true = box21995_7_gram49_right := by decide +kernel

private def box21995_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram49_left.bind (run row21995Orientation.signs 22 0xa164a690a094a06440b161b0b4a0b690a69094609083a0b1a1b8a1b498b3a8b2a0b2a132a2b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram50_run0 : Option (Grid 12) := box21995_7_gram50_run0Rows.map Grid.ofRows
private theorem box21995_7_gram50_run0_eq : (box21995_7_gram49_left.bind (run row21995Orientation.signs 22 0xa164a690a094a06440b161b0b4a0b690a69094609083a0b1a1b8a1b498b3a8b2a0b2a132a2b1b351b251b051)) = box21995_7_gram50_run0 := by decide +kernel

private theorem box21995_7_gram50_run : box21995_7_gram49_left.bind (run row21995Orientation.signs 22 0xa164a690a094a06440b161b0b4a0b690a69094609083a0b1a1b8a1b498b3a8b2a0b2a132a2b1b351b251b051) = box21995_7_gram50_run0 :=
  box21995_7_gram50_run0_eq

def box21995_7_gram50 : Tree 12 := .close 22 0xa164a690a094a06440b161b0b4a0b690a69094609083a0b1a1b8a1b498b3a8b2a0b2a132a2b1b351b251b051
private theorem box21995_7_gram50_checked : box21995_7_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram50_run (by decide +kernel)

private def box21995_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram49_right.bind (run row21995Orientation.signs 32 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132a5b1a2b1a3b5a132a5b1a2b1a3b5a132a5b1a2b1a164a132a6b091b061b0b690a5b3a2b3a0b39083a3b898b3a8b2b3108253a3b2a0b285b180b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram51_run0 : Option (Grid 12) := box21995_7_gram51_run0Rows.map Grid.ofRows
private theorem box21995_7_gram51_run0_eq : (box21995_7_gram49_right.bind (run row21995Orientation.signs 32 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132a5b1a2b1a3b5a132a5b1a2b1a3b5a132a5b1a2b1a164a132a6b091b061b0b690a5b3a2b3a0b39083a3b898b3a8b2b3108253a3b2a0b285b180b1b351b251b051)) = box21995_7_gram51_run0 := by decide +kernel

private def box21995_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram51_run0.bind (run row21995Orientation.signs 28 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132))).map Grid.toRows)
private def box21995_7_gram51_run32 : Option (Grid 12) := box21995_7_gram51_run32Rows.map Grid.ofRows
private theorem box21995_7_gram51_run32_eq : (box21995_7_gram51_run0.bind (run row21995Orientation.signs 28 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132)) = box21995_7_gram51_run32 := by decide +kernel

private theorem box21995_7_gram51_run : box21995_7_gram49_right.bind (run row21995Orientation.signs 60 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132a5b1a2b1a3b5a132a5b1a2b1a3b5a132a5b1a2b1a164a132a6b091b061b0b690a5b3a2b3a0b39083a3b898b3a8b2b3108253a3b2a0b285b180b1b351b251b051) = box21995_7_gram51_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132a5b1a2b1a3b5a132a5b1a2b1a3b5a132a5b1a2b1a164a132a6b091b061b0b690a5b3a2b3a0b39083a3b898b3a8b2b3108253a3b2a0b285b180b1b351b251b051 box21995_7_gram51_run0_eq (box21995_7_gram51_run32_eq)

private def box21995_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram51_run32 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram51_left : Option (Grid 12) := box21995_7_gram51_leftRows.map Grid.ofRows
private theorem box21995_7_gram51_left_eq : splitChild? row21995Orientation.signs box21995_7_gram51_run32 0 0 0 5 (201365998345606) false = box21995_7_gram51_left := by decide +kernel

private def box21995_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram51_run32 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram51_right : Option (Grid 12) := box21995_7_gram51_rightRows.map Grid.ofRows
private theorem box21995_7_gram51_right_eq : splitChild? row21995Orientation.signs box21995_7_gram51_run32 0 0 0 5 (201365998345606) true = box21995_7_gram51_right := by decide +kernel

private def box21995_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram51_left.bind (run row21995Orientation.signs 9 0xa1b8a164a832a2b1b251a3b0a69032502150))).map Grid.toRows)
private def box21995_7_gram52_run0 : Option (Grid 12) := box21995_7_gram52_run0Rows.map Grid.ofRows
private theorem box21995_7_gram52_run0_eq : (box21995_7_gram51_left.bind (run row21995Orientation.signs 9 0xa1b8a164a832a2b1b251a3b0a69032502150)) = box21995_7_gram52_run0 := by decide +kernel

private theorem box21995_7_gram52_run : box21995_7_gram51_left.bind (run row21995Orientation.signs 9 0xa1b8a164a832a2b1b251a3b0a69032502150) = box21995_7_gram52_run0 :=
  box21995_7_gram52_run0_eq

def box21995_7_gram52 : Tree 12 := .close 9 0xa1b8a164a832a2b1b251a3b0a69032502150
private theorem box21995_7_gram52_checked : box21995_7_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram52_run (by decide +kernel)

private def box21995_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram51_right.bind (run row21995Orientation.signs 7 0xa1b8a1648153a832a3b0a6905310))).map Grid.toRows)
private def box21995_7_gram53_run0 : Option (Grid 12) := box21995_7_gram53_run0Rows.map Grid.ofRows
private theorem box21995_7_gram53_run0_eq : (box21995_7_gram51_right.bind (run row21995Orientation.signs 7 0xa1b8a1648153a832a3b0a6905310)) = box21995_7_gram53_run0 := by decide +kernel

private theorem box21995_7_gram53_run : box21995_7_gram51_right.bind (run row21995Orientation.signs 7 0xa1b8a1648153a832a3b0a6905310) = box21995_7_gram53_run0 :=
  box21995_7_gram53_run0_eq

def box21995_7_gram53 : Tree 12 := .close 7 0xa1b8a1648153a832a3b0a6905310
private theorem box21995_7_gram53_checked : box21995_7_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram53_run (by decide +kernel)

def box21995_7_gram51 : Tree 12 := .split 60 0xa0b1a091a051a164a132a5b1a2b1a6b0a3b5a164a132a5b1a2b1a051a6b0a3b5a164a132a5b1a2b1a051a6b0a132a5b1a2b1a051a3b5a132a5b1a2b1a3b5a132a5b1a2b1a3b5a132a5b1a2b1a164a132a6b091b061b0b690a5b3a2b3a0b39083a3b898b3a8b2b3108253a3b2a0b285b180b1b351b251b051 0 5 (201365998345606) box21995_7_gram52 box21995_7_gram53
private theorem box21995_7_gram51_checked : box21995_7_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram51_run box21995_7_gram51_left_eq box21995_7_gram51_right_eq box21995_7_gram52_checked box21995_7_gram53_checked

def box21995_7_gram49 : Tree 12 := .split 19 0x8253215332102153a3b2b4603210a3b82153a8b2b690321021538053b351b251b05121505310 1 11 (73345692731866) box21995_7_gram50 box21995_7_gram51
private theorem box21995_7_gram49_checked : box21995_7_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram49_run box21995_7_gram49_left_eq box21995_7_gram49_right_eq box21995_7_gram50_checked box21995_7_gram51_checked

def box21995_7_gram43 : Tree 12 := .split 0 0x0 0 5 (195988626297236) box21995_7_gram44 box21995_7_gram49
private theorem box21995_7_gram43_checked : box21995_7_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram43_run box21995_7_gram43_left_eq box21995_7_gram43_right_eq box21995_7_gram44_checked box21995_7_gram49_checked

private theorem box21995_7_gram54_run : box21995_7_gram42_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram42_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram42_right

private def box21995_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram42_right 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram54_left : Option (Grid 12) := box21995_7_gram54_leftRows.map Grid.ofRows
private theorem box21995_7_gram54_left_eq : splitChild? row21995Orientation.signs box21995_7_gram42_right 0 0 0 5 (195988626297236) false = box21995_7_gram54_left := by decide +kernel

private def box21995_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram42_right 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram54_right : Option (Grid 12) := box21995_7_gram54_rightRows.map Grid.ofRows
private theorem box21995_7_gram54_right_eq : splitChild? row21995Orientation.signs box21995_7_gram42_right 0 0 0 5 (195988626297236) true = box21995_7_gram54_right := by decide +kernel

private def box21995_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram54_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_7_gram55_run0 : Option (Grid 12) := box21995_7_gram55_run0Rows.map Grid.ofRows
private theorem box21995_7_gram55_run0_eq : (box21995_7_gram54_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_7_gram55_run0 := by decide +kernel

private theorem box21995_7_gram55_run : box21995_7_gram54_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_7_gram55_run0 :=
  box21995_7_gram55_run0_eq

private def box21995_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram55_run0 0 0 1 11 (84945490789440) false).map Grid.toRows)
private def box21995_7_gram55_left : Option (Grid 12) := box21995_7_gram55_leftRows.map Grid.ofRows
private theorem box21995_7_gram55_left_eq : splitChild? row21995Orientation.signs box21995_7_gram55_run0 0 0 1 11 (84945490789440) false = box21995_7_gram55_left := by decide +kernel

private def box21995_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram55_run0 0 0 1 11 (84945490789440) true).map Grid.toRows)
private def box21995_7_gram55_right : Option (Grid 12) := box21995_7_gram55_rightRows.map Grid.ofRows
private theorem box21995_7_gram55_right_eq : splitChild? row21995Orientation.signs box21995_7_gram55_run0 0 0 1 11 (84945490789440) true = box21995_7_gram55_right := by decide +kernel

private def box21995_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram55_left.bind (run row21995Orientation.signs 9 0x7385b690a3b898b3a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram56_run0 : Option (Grid 12) := box21995_7_gram56_run0Rows.map Grid.ofRows
private theorem box21995_7_gram56_run0_eq : (box21995_7_gram55_left.bind (run row21995Orientation.signs 9 0x7385b690a3b898b3a8b285b1b351b251b051)) = box21995_7_gram56_run0 := by decide +kernel

private theorem box21995_7_gram56_run : box21995_7_gram55_left.bind (run row21995Orientation.signs 9 0x7385b690a3b898b3a8b285b1b351b251b051) = box21995_7_gram56_run0 :=
  box21995_7_gram56_run0_eq

private def box21995_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram56_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram56_left : Option (Grid 12) := box21995_7_gram56_leftRows.map Grid.ofRows
private theorem box21995_7_gram56_left_eq : splitChild? row21995Orientation.signs box21995_7_gram56_run0 0 0 0 5 (190611254248866) false = box21995_7_gram56_left := by decide +kernel

private def box21995_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram56_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram56_right : Option (Grid 12) := box21995_7_gram56_rightRows.map Grid.ofRows
private theorem box21995_7_gram56_right_eq : splitChild? row21995Orientation.signs box21995_7_gram56_run0 0 0 0 5 (190611254248866) true = box21995_7_gram56_right := by decide +kernel

private def box21995_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram56_left.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b39083a8b2b7327532a13271324051a6b061b0b690b3103210a3b8a087738598b3a2b3825380537053a8b2a3b2a0b2753254b182b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_7_gram57_run0 : Option (Grid 12) := box21995_7_gram57_run0Rows.map Grid.ofRows
private theorem box21995_7_gram57_run0_eq : (box21995_7_gram56_left.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b39083a8b2b7327532a13271324051a6b061b0b690b3103210a3b8a087738598b3a2b3825380537053a8b2a3b2a0b2753254b182b1b351b251b051b46021505310)) = box21995_7_gram57_run0 := by decide +kernel

private def box21995_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram57_run0.bind (run row21995Orientation.signs 21 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b3))).map Grid.toRows)
private def box21995_7_gram57_run32 : Option (Grid 12) := box21995_7_gram57_run32Rows.map Grid.ofRows
private theorem box21995_7_gram57_run32_eq : (box21995_7_gram57_run0.bind (run row21995Orientation.signs 21 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b3)) = box21995_7_gram57_run32 := by decide +kernel

private theorem box21995_7_gram57_run : box21995_7_gram56_left.bind (run row21995Orientation.signs 53 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b39083a8b2b7327532a13271324051a6b061b0b690b3103210a3b8a087738598b3a2b3825380537053a8b2a3b2a0b2753254b182b1b351b251b051b46021505310) = box21995_7_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b39083a8b2b7327532a13271324051a6b061b0b690b3103210a3b8a087738598b3a2b3825380537053a8b2a3b2a0b2753254b182b1b351b251b051b46021505310 box21995_7_gram57_run0_eq (box21995_7_gram57_run32_eq)

def box21995_7_gram57 : Tree 12 := .close 53 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b490946074baa1b87385a164a0b39083a8b2b7327532a13271324051a6b061b0b690b3103210a3b8a087738598b3a2b3825380537053a8b2a3b2a0b2753254b182b1b351b251b051b46021505310
private theorem box21995_7_gram57_checked : box21995_7_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram57_run (by decide +kernel)

private def box21995_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram56_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b4909460a1b87385a164a0b39083a8b2b7327532a1327132a6b061b0b6903210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram58_run0 : Option (Grid 12) := box21995_7_gram58_run0Rows.map Grid.ofRows
private theorem box21995_7_gram58_run0_eq : (box21995_7_gram56_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b4909460a1b87385a164a0b39083a8b2b7327532a1327132a6b061b0b6903210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b05121505310)) = box21995_7_gram58_run0 := by decide +kernel

private def box21995_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram58_run0.bind (run row21995Orientation.signs 14 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690))).map Grid.toRows)
private def box21995_7_gram58_run32 : Option (Grid 12) := box21995_7_gram58_run32Rows.map Grid.ofRows
private theorem box21995_7_gram58_run32_eq : (box21995_7_gram58_run0.bind (run row21995Orientation.signs 14 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690)) = box21995_7_gram58_run32 := by decide +kernel

private theorem box21995_7_gram58_run : box21995_7_gram56_right.bind (run row21995Orientation.signs 46 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b4909460a1b87385a164a0b39083a8b2b7327532a1327132a6b061b0b6903210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b05121505310) = box21995_7_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b4909460a1b87385a164a0b39083a8b2b7327532a1327132a6b061b0b6903210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b05121505310 box21995_7_gram58_run0_eq (box21995_7_gram58_run32_eq)

def box21995_7_gram58 : Tree 12 := .close 46 0x41baa1b881a771a4a1647132a8b174b1b4a1a891a6b091b061b0b690b4909460a1b87385a164a0b39083a8b2b7327532a1327132a6b061b0b6903210a3b8738598b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_7_gram58_checked : box21995_7_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram58_run (by decide +kernel)

def box21995_7_gram56 : Tree 12 := .split 9 0x7385b690a3b898b3a8b285b1b351b251b051 0 5 (190611254248866) box21995_7_gram57 box21995_7_gram58
private theorem box21995_7_gram56_checked : box21995_7_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram56_run box21995_7_gram56_left_eq box21995_7_gram56_right_eq box21995_7_gram57_checked box21995_7_gram58_checked

private def box21995_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram55_right.bind (run row21995Orientation.signs 18 0x7385753254b1b4607385b69090837532a3b8738598b3a8b2b3108253805385b1b251b051))).map Grid.toRows)
private def box21995_7_gram59_run0 : Option (Grid 12) := box21995_7_gram59_run0Rows.map Grid.ofRows
private theorem box21995_7_gram59_run0_eq : (box21995_7_gram55_right.bind (run row21995Orientation.signs 18 0x7385753254b1b4607385b69090837532a3b8738598b3a8b2b3108253805385b1b251b051)) = box21995_7_gram59_run0 := by decide +kernel

private theorem box21995_7_gram59_run : box21995_7_gram55_right.bind (run row21995Orientation.signs 18 0x7385753254b1b4607385b69090837532a3b8738598b3a8b2b3108253805385b1b251b051) = box21995_7_gram59_run0 :=
  box21995_7_gram59_run0_eq

private def box21995_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram59_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram59_left : Option (Grid 12) := box21995_7_gram59_leftRows.map Grid.ofRows
private theorem box21995_7_gram59_left_eq : splitChild? row21995Orientation.signs box21995_7_gram59_run0 0 0 0 5 (190611254248866) false = box21995_7_gram59_left := by decide +kernel

private def box21995_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram59_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram59_right : Option (Grid 12) := box21995_7_gram59_rightRows.map Grid.ofRows
private theorem box21995_7_gram59_right_eq : splitChild? row21995Orientation.signs box21995_7_gram59_run0 0 0 0 5 (190611254248866) true = box21995_7_gram59_right := by decide +kernel

private def box21995_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram59_left.bind (run row21995Orientation.signs 32 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b69094607385a164908361b27532a132a6b0b690b3103210a3b8a087738598b3a2b380b3908380537053a8b2a3b2a0b2753282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_7_gram60_run0 : Option (Grid 12) := box21995_7_gram60_run0Rows.map Grid.ofRows
private theorem box21995_7_gram60_run0_eq : (box21995_7_gram59_left.bind (run row21995Orientation.signs 32 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b69094607385a164908361b27532a132a6b0b690b3103210a3b8a087738598b3a2b380b3908380537053a8b2a3b2a0b2753282b1b351b251b0514051325021505310)) = box21995_7_gram60_run0 := by decide +kernel

private def box21995_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram60_run0.bind (run row21995Orientation.signs 15 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b690))).map Grid.toRows)
private def box21995_7_gram60_run32 : Option (Grid 12) := box21995_7_gram60_run32Rows.map Grid.ofRows
private theorem box21995_7_gram60_run32_eq : (box21995_7_gram60_run0.bind (run row21995Orientation.signs 15 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b690)) = box21995_7_gram60_run32 := by decide +kernel

private theorem box21995_7_gram60_run : box21995_7_gram59_left.bind (run row21995Orientation.signs 47 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b69094607385a164908361b27532a132a6b0b690b3103210a3b8a087738598b3a2b380b3908380537053a8b2a3b2a0b2753282b1b351b251b0514051325021505310) = box21995_7_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b69094607385a164908361b27532a132a6b0b690b3103210a3b8a087738598b3a2b380b3908380537053a8b2a3b2a0b2753282b1b351b251b0514051325021505310 box21995_7_gram60_run0_eq (box21995_7_gram60_run32_eq)

def box21995_7_gram60 : Tree 12 := .close 47 0xa352a5b1a271a23171baa3b8a1b8a194a164b7327132a891a6b091b0b69094607385a164908361b27532a132a6b0b690b3103210a3b8a087738598b3a2b380b3908380537053a8b2a3b2a0b2753282b1b351b251b0514051325021505310
private theorem box21995_7_gram60_checked : box21995_7_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram60_run (by decide +kernel)

private def box21995_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram59_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a194a164b7327132a89191b0a69094607385a16490837532a1324091a6b091b061b0b6909460b3103210a3b8738598b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram61_run0 : Option (Grid 12) := box21995_7_gram61_run0Rows.map Grid.ofRows
private theorem box21995_7_gram61_run0_eq : (box21995_7_gram59_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a194a164b7327132a89191b0a69094607385a16490837532a1324091a6b091b061b0b6909460b3103210a3b8738598b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310)) = box21995_7_gram61_run0 := by decide +kernel

private def box21995_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram61_run0.bind (run row21995Orientation.signs 9 0xa271a23171baa3b8a1b8a194a164b7327132))).map Grid.toRows)
private def box21995_7_gram61_run32 : Option (Grid 12) := box21995_7_gram61_run32Rows.map Grid.ofRows
private theorem box21995_7_gram61_run32_eq : (box21995_7_gram61_run0.bind (run row21995Orientation.signs 9 0xa271a23171baa3b8a1b8a194a164b7327132)) = box21995_7_gram61_run32 := by decide +kernel

private theorem box21995_7_gram61_run : box21995_7_gram59_right.bind (run row21995Orientation.signs 41 0xa271a23171baa3b8a1b8a194a164b7327132a89191b0a69094607385a16490837532a1324091a6b091b061b0b6909460b3103210a3b8738598b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310) = box21995_7_gram61_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa271a23171baa3b8a1b8a194a164b7327132a89191b0a69094607385a16490837532a1324091a6b091b061b0b6909460b3103210a3b8738598b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310 box21995_7_gram61_run0_eq (box21995_7_gram61_run32_eq)

def box21995_7_gram61 : Tree 12 := .close 41 0xa271a23171baa3b8a1b8a194a164b7327132a89191b0a69094607385a16490837532a1324091a6b091b061b0b6909460b3103210a3b8738598b3a2b3a0b390838053a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_7_gram61_checked : box21995_7_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram61_run (by decide +kernel)

def box21995_7_gram59 : Tree 12 := .split 18 0x7385753254b1b4607385b69090837532a3b8738598b3a8b2b3108253805385b1b251b051 0 5 (190611254248866) box21995_7_gram60 box21995_7_gram61
private theorem box21995_7_gram59_checked : box21995_7_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram59_run box21995_7_gram59_left_eq box21995_7_gram59_right_eq box21995_7_gram60_checked box21995_7_gram61_checked

def box21995_7_gram55 : Tree 12 := .split 3 0x321021505310 1 11 (84945490789440) box21995_7_gram56 box21995_7_gram59
private theorem box21995_7_gram55_checked : box21995_7_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram55_run box21995_7_gram55_left_eq box21995_7_gram55_right_eq box21995_7_gram56_checked box21995_7_gram59_checked

private def box21995_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram54_right.bind (run row21995Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box21995_7_gram62_run0 : Option (Grid 12) := box21995_7_gram62_run0Rows.map Grid.ofRows
private theorem box21995_7_gram62_run0_eq : (box21995_7_gram54_right.bind (run row21995Orientation.signs 2 0x21505310)) = box21995_7_gram62_run0 := by decide +kernel

private theorem box21995_7_gram62_run : box21995_7_gram54_right.bind (run row21995Orientation.signs 2 0x21505310) = box21995_7_gram62_run0 :=
  box21995_7_gram62_run0_eq

private def box21995_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram62_run0 0 0 1 11 (84945490789440) false).map Grid.toRows)
private def box21995_7_gram62_left : Option (Grid 12) := box21995_7_gram62_leftRows.map Grid.ofRows
private theorem box21995_7_gram62_left_eq : splitChild? row21995Orientation.signs box21995_7_gram62_run0 0 0 1 11 (84945490789440) false = box21995_7_gram62_left := by decide +kernel

private def box21995_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram62_run0 0 0 1 11 (84945490789440) true).map Grid.toRows)
private def box21995_7_gram62_right : Option (Grid 12) := box21995_7_gram62_rightRows.map Grid.ofRows
private theorem box21995_7_gram62_right_eq : splitChild? row21995Orientation.signs box21995_7_gram62_run0 0 0 1 11 (84945490789440) true = box21995_7_gram62_right := by decide +kernel

private def box21995_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram62_left.bind (run row21995Orientation.signs 14 0x54b140b143b0b4909460a3b8908398b38053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram63_run0 : Option (Grid 12) := box21995_7_gram63_run0Rows.map Grid.ofRows
private theorem box21995_7_gram63_run0_eq : (box21995_7_gram62_left.bind (run row21995Orientation.signs 14 0x54b140b143b0b4909460a3b8908398b38053a8b285b1b351b251b051)) = box21995_7_gram63_run0 := by decide +kernel

private theorem box21995_7_gram63_run : box21995_7_gram62_left.bind (run row21995Orientation.signs 14 0x54b140b143b0b4909460a3b8908398b38053a8b285b1b351b251b051) = box21995_7_gram63_run0 :=
  box21995_7_gram63_run0_eq

private def box21995_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram63_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram63_left : Option (Grid 12) := box21995_7_gram63_leftRows.map Grid.ofRows
private theorem box21995_7_gram63_left_eq : splitChild? row21995Orientation.signs box21995_7_gram63_run0 0 0 0 5 (201365998345606) false = box21995_7_gram63_left := by decide +kernel

private def box21995_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram63_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram63_right : Option (Grid 12) := box21995_7_gram63_rightRows.map Grid.ofRows
private theorem box21995_7_gram63_right_eq : splitChild? row21995Orientation.signs box21995_7_gram63_run0 0 0 0 5 (201365998345606) true = box21995_7_gram63_right := by decide +kernel

private def box21995_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram63_left.bind (run row21995Orientation.signs 32 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a13274b154b1b78191b061b0b690a690b4909460b7207120b3103210a3b8a2b3a0b3908382538053a8b2a3b2a0b27432703242b1b3514351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram64_run0 : Option (Grid 12) := box21995_7_gram64_run0Rows.map Grid.ofRows
private theorem box21995_7_gram64_run0_eq : (box21995_7_gram63_left.bind (run row21995Orientation.signs 32 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a13274b154b1b78191b061b0b690a690b4909460b7207120b3103210a3b8a2b3a0b3908382538053a8b2a3b2a0b27432703242b1b3514351b251b051325021505310)) = box21995_7_gram64_run0 := by decide +kernel

private def box21995_7_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram64_run0.bind (run row21995Orientation.signs 19 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a132))).map Grid.toRows)
private def box21995_7_gram64_run32 : Option (Grid 12) := box21995_7_gram64_run32Rows.map Grid.ofRows
private theorem box21995_7_gram64_run32_eq : (box21995_7_gram64_run0.bind (run row21995Orientation.signs 19 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a132)) = box21995_7_gram64_run32 := by decide +kernel

private theorem box21995_7_gram64_run : box21995_7_gram63_left.bind (run row21995Orientation.signs 51 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a13274b154b1b78191b061b0b690a690b4909460b7207120b3103210a3b8a2b3a0b3908382538053a8b2a3b2a0b27432703242b1b3514351b251b051325021505310) = box21995_7_gram64_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a13274b154b1b78191b061b0b690a690b4909460b7207120b3103210a3b8a2b3a0b3908382538053a8b2a3b2a0b27432703242b1b3514351b251b051325021505310 box21995_7_gram64_run0_eq (box21995_7_gram64_run32_eq)

def box21995_7_gram64 : Tree 12 := .close 51 0xa04343a2a372a072a0b140b1b4a1a2714351a231a321a3b8a1b8738571a4a194a164a8b2a13274b154b1b78191b061b0b690a690b4909460b7207120b3103210a3b8a2b3a0b3908382538053a8b2a3b2a0b27432703242b1b3514351b251b051325021505310
private theorem box21995_7_gram64_checked : box21995_7_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram64_run (by decide +kernel)

private def box21995_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram63_right.bind (run row21995Orientation.signs 23 0x91a4a194a16491b061b0b690a6909460a1b8a1b5a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram65_run0 : Option (Grid 12) := box21995_7_gram65_run0Rows.map Grid.ofRows
private theorem box21995_7_gram65_run0_eq : (box21995_7_gram63_right.bind (run row21995Orientation.signs 23 0x91a4a194a16491b061b0b690a6909460a1b8a1b5a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310)) = box21995_7_gram65_run0 := by decide +kernel

private theorem box21995_7_gram65_run : box21995_7_gram63_right.bind (run row21995Orientation.signs 23 0x91a4a194a16491b061b0b690a6909460a1b8a1b5a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310) = box21995_7_gram65_run0 :=
  box21995_7_gram65_run0_eq

def box21995_7_gram65 : Tree 12 := .close 23 0x91a4a194a16491b061b0b690a6909460a1b8a1b5a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310
private theorem box21995_7_gram65_checked : box21995_7_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram65_run (by decide +kernel)

def box21995_7_gram63 : Tree 12 := .split 14 0x54b140b143b0b4909460a3b8908398b38053a8b285b1b351b251b051 0 5 (201365998345606) box21995_7_gram64 box21995_7_gram65
private theorem box21995_7_gram63_checked : box21995_7_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram63_run box21995_7_gram63_left_eq box21995_7_gram63_right_eq box21995_7_gram64_checked box21995_7_gram65_checked

private def box21995_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram62_right.bind (run row21995Orientation.signs 13 0x40b1b460b6909083a3b8738598b38053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram66_run0 : Option (Grid 12) := box21995_7_gram66_run0Rows.map Grid.ofRows
private theorem box21995_7_gram66_run0_eq : (box21995_7_gram62_right.bind (run row21995Orientation.signs 13 0x40b1b460b6909083a3b8738598b38053a8b285b1b351b251b051)) = box21995_7_gram66_run0 := by decide +kernel

private theorem box21995_7_gram66_run : box21995_7_gram62_right.bind (run row21995Orientation.signs 13 0x40b1b460b6909083a3b8738598b38053a8b285b1b351b251b051) = box21995_7_gram66_run0 :=
  box21995_7_gram66_run0_eq

private def box21995_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram66_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram66_left : Option (Grid 12) := box21995_7_gram66_leftRows.map Grid.ofRows
private theorem box21995_7_gram66_left_eq : splitChild? row21995Orientation.signs box21995_7_gram66_run0 0 0 0 5 (201365998345606) false = box21995_7_gram66_left := by decide +kernel

private def box21995_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram66_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram66_right : Option (Grid 12) := box21995_7_gram66_rightRows.map Grid.ofRows
private theorem box21995_7_gram66_right_eq : splitChild? row21995Orientation.signs box21995_7_gram66_run0 0 0 0 5 (201365998345606) true = box21995_7_gram66_right := by decide +kernel

private def box21995_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram66_left.bind (run row21995Orientation.signs 32 0x21a3a27373a2a372a271a231a32171baa3b8a194a164a2b3a8b2b732a1327132a6b091b061b0b6909460b720b3103210a3b87385a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_7_gram67_run0 : Option (Grid 12) := box21995_7_gram67_run0Rows.map Grid.ofRows
private theorem box21995_7_gram67_run0_eq : (box21995_7_gram66_left.bind (run row21995Orientation.signs 32 0x21a3a27373a2a372a271a231a32171baa3b8a194a164a2b3a8b2b732a1327132a6b091b061b0b6909460b720b3103210a3b87385a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310)) = box21995_7_gram67_run0 := by decide +kernel

private def box21995_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram67_run0.bind (run row21995Orientation.signs 10 0x21a3a27373a2a372a271a231a32171baa3b8a194))).map Grid.toRows)
private def box21995_7_gram67_run32 : Option (Grid 12) := box21995_7_gram67_run32Rows.map Grid.ofRows
private theorem box21995_7_gram67_run32_eq : (box21995_7_gram67_run0.bind (run row21995Orientation.signs 10 0x21a3a27373a2a372a271a231a32171baa3b8a194)) = box21995_7_gram67_run32 := by decide +kernel

private theorem box21995_7_gram67_run : box21995_7_gram66_left.bind (run row21995Orientation.signs 42 0x21a3a27373a2a372a271a231a32171baa3b8a194a164a2b3a8b2b732a1327132a6b091b061b0b6909460b720b3103210a3b87385a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310) = box21995_7_gram67_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x21a3a27373a2a372a271a231a32171baa3b8a194a164a2b3a8b2b732a1327132a6b091b061b0b6909460b720b3103210a3b87385a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310 box21995_7_gram67_run0_eq (box21995_7_gram67_run32_eq)

def box21995_7_gram67 : Tree 12 := .close 42 0x21a3a27373a2a372a271a231a32171baa3b8a194a164a2b3a8b2b732a1327132a6b091b061b0b6909460b720b3103210a3b87385a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_7_gram67_checked : box21995_7_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram67_run (by decide +kernel)

private def box21995_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram66_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b8a194a164a8b2a132b781a6b091b061b09460b720a3b8a2b3a0b3908382538053a8b2a3b2a0b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram68_run0 : Option (Grid 12) := box21995_7_gram68_run0Rows.map Grid.ofRows
private theorem box21995_7_gram68_run0_eq : (box21995_7_gram66_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b8a194a164a8b2a132b781a6b091b061b09460b720a3b8a2b3a0b3908382538053a8b2a3b2a0b27132b351b251b051325021505310)) = box21995_7_gram68_run0 := by decide +kernel

private theorem box21995_7_gram68_run : box21995_7_gram66_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b8a194a164a8b2a132b781a6b091b061b09460b720a3b8a2b3a0b3908382538053a8b2a3b2a0b27132b351b251b051325021505310) = box21995_7_gram68_run0 :=
  box21995_7_gram68_run0_eq

def box21995_7_gram68 : Tree 12 := .close 30 0xa271a23171baa3b8a194a164a8b2a132b781a6b091b061b09460b720a3b8a2b3a0b3908382538053a8b2a3b2a0b27132b351b251b051325021505310
private theorem box21995_7_gram68_checked : box21995_7_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram68_run (by decide +kernel)

def box21995_7_gram66 : Tree 12 := .split 13 0x40b1b460b6909083a3b8738598b38053a8b285b1b351b251b051 0 5 (201365998345606) box21995_7_gram67 box21995_7_gram68
private theorem box21995_7_gram66_checked : box21995_7_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram66_run box21995_7_gram66_left_eq box21995_7_gram66_right_eq box21995_7_gram67_checked box21995_7_gram68_checked

def box21995_7_gram62 : Tree 12 := .split 2 0x21505310 1 11 (84945490789440) box21995_7_gram63 box21995_7_gram66
private theorem box21995_7_gram62_checked : box21995_7_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram62_run box21995_7_gram62_left_eq box21995_7_gram62_right_eq box21995_7_gram63_checked box21995_7_gram66_checked

def box21995_7_gram54 : Tree 12 := .split 0 0x0 0 5 (195988626297236) box21995_7_gram55 box21995_7_gram62
private theorem box21995_7_gram54_checked : box21995_7_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram54_run box21995_7_gram54_left_eq box21995_7_gram54_right_eq box21995_7_gram55_checked box21995_7_gram62_checked

def box21995_7_gram42 : Tree 12 := .split 0 0x0 1 11 (79145591760653) box21995_7_gram43 box21995_7_gram54
theorem box21995_7_gram42_checked : box21995_7_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram42_run box21995_7_gram42_left_eq box21995_7_gram42_right_eq box21995_7_gram43_checked box21995_7_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
