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
private theorem box21995_14_gram133_run : box21995_14_gram132_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram132_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram132_left

private def box21995_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram132_left 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box21995_14_gram133_left : Option (Grid 12) := box21995_14_gram133_leftRows.map Grid.ofRows
private theorem box21995_14_gram133_left_eq : splitChild? row21995Orientation.signs box21995_14_gram132_left 0 0 0 5 (198587637295604) false = box21995_14_gram133_left := by decide +kernel

private def box21995_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram132_left 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box21995_14_gram133_right : Option (Grid 12) := box21995_14_gram133_rightRows.map Grid.ofRows
private theorem box21995_14_gram133_right_eq : splitChild? row21995Orientation.signs box21995_14_gram132_left 0 0 0 5 (198587637295604) true = box21995_14_gram133_right := by decide +kernel

private def box21995_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram133_left.bind (run row21995Orientation.signs 4 0x8053325021505310))).map Grid.toRows)
private def box21995_14_gram134_run0 : Option (Grid 12) := box21995_14_gram134_run0Rows.map Grid.ofRows
private theorem box21995_14_gram134_run0_eq : (box21995_14_gram133_left.bind (run row21995Orientation.signs 4 0x8053325021505310)) = box21995_14_gram134_run0 := by decide +kernel

private theorem box21995_14_gram134_run : box21995_14_gram133_left.bind (run row21995Orientation.signs 4 0x8053325021505310) = box21995_14_gram134_run0 :=
  box21995_14_gram134_run0_eq

private def box21995_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram134_run0 0 0 1 11 (77435648440008) false).map Grid.toRows)
private def box21995_14_gram134_left : Option (Grid 12) := box21995_14_gram134_leftRows.map Grid.ofRows
private theorem box21995_14_gram134_left_eq : splitChild? row21995Orientation.signs box21995_14_gram134_run0 0 0 1 11 (77435648440008) false = box21995_14_gram134_left := by decide +kernel

private def box21995_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram134_run0 0 0 1 11 (77435648440008) true).map Grid.toRows)
private def box21995_14_gram134_right : Option (Grid 12) := box21995_14_gram134_rightRows.map Grid.ofRows
private theorem box21995_14_gram134_right_eq : splitChild? row21995Orientation.signs box21995_14_gram134_run0 0 0 1 11 (77435648440008) true = box21995_14_gram134_right := by decide +kernel

private def box21995_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram134_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b460849340b1435154b143b0b4a0946040b1b4a040b1b4a040b1b4a040b1b4a0b690b4609083a0b1b690a3b8a1b898b3a132a2b1b310a3b8a8b2a3b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram135_run0 : Option (Grid 12) := box21995_14_gram135_run0Rows.map Grid.ofRows
private theorem box21995_14_gram135_run0_eq : (box21995_14_gram134_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b460849340b1435154b143b0b4a0946040b1b4a040b1b4a040b1b4a040b1b4a0b690b4609083a0b1b690a3b8a1b898b3a132a2b1b310a3b8a8b2a3b2a0b280b1b351b251b051)) = box21995_14_gram135_run0 := by decide +kernel

private def box21995_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram135_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b460849340b1))).map Grid.toRows)
private def box21995_14_gram135_run32 : Option (Grid 12) := box21995_14_gram135_run32Rows.map Grid.ofRows
private theorem box21995_14_gram135_run32_eq : (box21995_14_gram135_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b460849340b1)) = box21995_14_gram135_run32 := by decide +kernel

private theorem box21995_14_gram135_run : box21995_14_gram134_left.bind (run row21995Orientation.signs 40 0x40b1b4a0b46040b1b4a0b460849340b1435154b143b0b4a0946040b1b4a040b1b4a040b1b4a040b1b4a0b690b4609083a0b1b690a3b8a1b898b3a132a2b1b310a3b8a8b2a3b2a0b280b1b351b251b051) = box21995_14_gram135_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x40b1b4a0b46040b1b4a0b460849340b1435154b143b0b4a0946040b1b4a040b1b4a040b1b4a040b1b4a0b690b4609083a0b1b690a3b8a1b898b3a132a2b1b310a3b8a8b2a3b2a0b280b1b351b251b051 box21995_14_gram135_run0_eq (box21995_14_gram135_run32_eq)

private def box21995_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram135_run32 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram135_left : Option (Grid 12) := box21995_14_gram135_leftRows.map Grid.ofRows
private theorem box21995_14_gram135_left_eq : splitChild? row21995Orientation.signs box21995_14_gram135_run32 0 0 0 5 (193216745072153) false = box21995_14_gram135_left := by decide +kernel

private def box21995_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram135_run32 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram135_right : Option (Grid 12) := box21995_14_gram135_rightRows.map Grid.ofRows
private theorem box21995_14_gram135_right_eq : splitChild? row21995Orientation.signs box21995_14_gram135_run32 0 0 0 5 (193216745072153) true = box21995_14_gram135_right := by decide +kernel

private def box21995_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram135_left.bind (run row21995Orientation.signs 32 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1b4a0b4909460a0b3908340b1849194b091b0b4a0b4909460a3b898b3a0b3908340b1b4a0b4909460b310a3b898b390838053a8b2a0b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram136_run0 : Option (Grid 12) := box21995_14_gram136_run0Rows.map Grid.ofRows
private theorem box21995_14_gram136_run0_eq : (box21995_14_gram135_left.bind (run row21995Orientation.signs 32 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1b4a0b4909460a0b3908340b1849194b091b0b4a0b4909460a3b898b3a0b3908340b1b4a0b4909460b310a3b898b390838053a8b2a0b1b351b251b05121505310)) = box21995_14_gram136_run0 := by decide +kernel

private def box21995_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram136_run0.bind (run row21995Orientation.signs 18 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1))).map Grid.toRows)
private def box21995_14_gram136_run32 : Option (Grid 12) := box21995_14_gram136_run32Rows.map Grid.ofRows
private theorem box21995_14_gram136_run32_eq : (box21995_14_gram136_run0.bind (run row21995Orientation.signs 18 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1)) = box21995_14_gram136_run32 := by decide +kernel

private theorem box21995_14_gram136_run : box21995_14_gram135_left.bind (run row21995Orientation.signs 50 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1b4a0b4909460a0b3908340b1849194b091b0b4a0b4909460a3b898b3a0b3908340b1b4a0b4909460b310a3b898b390838053a8b2a0b1b351b251b05121505310) = box21995_14_gram136_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1b4a0b4909460a0b3908340b1849194b091b0b4a0b4909460a3b898b3a0b3908340b1b4a0b4909460b310a3b898b390838053a8b2a0b1b351b251b05121505310 box21995_14_gram136_run0_eq (box21995_14_gram136_run32_eq)

def box21995_14_gram136 : Tree 12 := .close 50 0xb264b4814231b690b4909460b64084ba43b8908384b140b1b481b4909460984084ba40b1b4a0b4909460a0b3908340b1849194b091b0b4a0b4909460a3b898b3a0b3908340b1b4a0b4909460b310a3b898b390838053a8b2a0b1b351b251b05121505310
private theorem box21995_14_gram136_checked : box21995_14_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram136_run (by decide +kernel)

private def box21995_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram135_right.bind (run row21995Orientation.signs 32 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b094b061b0b4a0b490946098b3a0b39083815385b140b1849191b0b4a0b690b4909460b310a3b898b3a0b390838053a8b240b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram137_run0 : Option (Grid 12) := box21995_14_gram137_run0Rows.map Grid.ofRows
private theorem box21995_14_gram137_run0_eq : (box21995_14_gram135_right.bind (run row21995Orientation.signs 32 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b094b061b0b4a0b490946098b3a0b39083815385b140b1849191b0b4a0b690b4909460b310a3b898b3a0b390838053a8b240b1b351b251b051b4a0b46021505310)) = box21995_14_gram137_run0 := by decide +kernel

private def box21995_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram137_run0.bind (run row21995Orientation.signs 18 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b0))).map Grid.toRows)
private def box21995_14_gram137_run32 : Option (Grid 12) := box21995_14_gram137_run32Rows.map Grid.ofRows
private theorem box21995_14_gram137_run32_eq : (box21995_14_gram137_run0.bind (run row21995Orientation.signs 18 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b0)) = box21995_14_gram137_run32 := by decide +kernel

private theorem box21995_14_gram137_run : box21995_14_gram135_right.bind (run row21995Orientation.signs 50 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b094b061b0b4a0b490946098b3a0b39083815385b140b1849191b0b4a0b690b4909460b310a3b898b3a0b390838053a8b240b1b351b251b051b4a0b46021505310) = box21995_14_gram137_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b094b061b0b4a0b490946098b3a0b39083815385b140b1849191b0b4a0b690b4909460b310a3b898b3a0b390838053a8b240b1b351b251b051b4a0b46021505310 box21995_14_gram137_run0_eq (box21995_14_gram137_run32_eq)

def box21995_14_gram137 : Tree 12 := .close 50 0x803181baa1b8a8b4a1b481b4a8b184b1b481b490946084baa1649083815385b140b1a6b094b061b0b4a0b490946098b3a0b39083815385b140b1849191b0b4a0b690b4909460b310a3b898b3a0b390838053a8b240b1b351b251b051b4a0b46021505310
private theorem box21995_14_gram137_checked : box21995_14_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram137_run (by decide +kernel)

def box21995_14_gram135 : Tree 12 := .split 40 0x40b1b4a0b46040b1b4a0b460849340b1435154b143b0b4a0946040b1b4a040b1b4a040b1b4a040b1b4a0b690b4609083a0b1b690a3b8a1b898b3a132a2b1b310a3b8a8b2a3b2a0b280b1b351b251b051 0 5 (193216745072153) box21995_14_gram136 box21995_14_gram137
private theorem box21995_14_gram135_checked : box21995_14_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram134_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram135_run box21995_14_gram135_left_eq box21995_14_gram135_right_eq box21995_14_gram136_checked box21995_14_gram137_checked

private def box21995_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram134_right.bind (run row21995Orientation.signs 7 0xb460a3b8b690b310a8b2b251b051))).map Grid.toRows)
private def box21995_14_gram138_run0 : Option (Grid 12) := box21995_14_gram138_run0Rows.map Grid.ofRows
private theorem box21995_14_gram138_run0_eq : (box21995_14_gram134_right.bind (run row21995Orientation.signs 7 0xb460a3b8b690b310a8b2b251b051)) = box21995_14_gram138_run0 := by decide +kernel

private theorem box21995_14_gram138_run : box21995_14_gram134_right.bind (run row21995Orientation.signs 7 0xb460a3b8b690b310a8b2b251b051) = box21995_14_gram138_run0 :=
  box21995_14_gram138_run0_eq

private def box21995_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram138_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram138_left : Option (Grid 12) := box21995_14_gram138_leftRows.map Grid.ofRows
private theorem box21995_14_gram138_left_eq : splitChild? row21995Orientation.signs box21995_14_gram138_run0 0 0 0 5 (193216745072153) false = box21995_14_gram138_left := by decide +kernel

private def box21995_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram138_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram138_right : Option (Grid 12) := box21995_14_gram138_rightRows.map Grid.ofRows
private theorem box21995_14_gram138_right_eq : splitChild? row21995Orientation.signs box21995_14_gram138_run0 0 0 0 5 (193216745072153) true = box21995_14_gram138_right := by decide +kernel

private def box21995_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram138_left.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2a83242b140b14391a6b091b061b0b4a0b690b4909460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram139_run0 : Option (Grid 12) := box21995_14_gram139_run0Rows.map Grid.ofRows
private theorem box21995_14_gram139_run0_eq : (box21995_14_gram138_left.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2a83242b140b14391a6b091b061b0b4a0b690b4909460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b2b351b251b05121505310)) = box21995_14_gram139_run0 := by decide +kernel

private def box21995_14_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram139_run0.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2))).map Grid.toRows)
private def box21995_14_gram139_run32 : Option (Grid 12) := box21995_14_gram139_run32Rows.map Grid.ofRows
private theorem box21995_14_gram139_run32_eq : (box21995_14_gram139_run0.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2)) = box21995_14_gram139_run32 := by decide +kernel

private def box21995_14_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram139_run32.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b481))).map Grid.toRows)
private def box21995_14_gram139_run64 : Option (Grid 12) := box21995_14_gram139_run64Rows.map Grid.ofRows
private theorem box21995_14_gram139_run64_eq : (box21995_14_gram139_run32.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b481)) = box21995_14_gram139_run64 := by decide +kernel

private def box21995_14_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram139_run64.bind (run row21995Orientation.signs 8 0x8432824182314231432184ba81ba43b8))).map Grid.toRows)
private def box21995_14_gram139_run96 : Option (Grid 12) := box21995_14_gram139_run96Rows.map Grid.ofRows
private theorem box21995_14_gram139_run96_eq : (box21995_14_gram139_run64.bind (run row21995Orientation.signs 8 0x8432824182314231432184ba81ba43b8)) = box21995_14_gram139_run96 := by decide +kernel

private theorem box21995_14_gram139_run : box21995_14_gram138_left.bind (run row21995Orientation.signs 104 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2a83242b140b14391a6b091b061b0b4a0b690b4909460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b2b351b251b05121505310) = box21995_14_gram139_run96 :=
  run_from_eq row21995Orientation.signs 32 72 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2a83242b140b14391a6b091b061b0b4a0b690b4909460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b2b351b251b05121505310 box21995_14_gram139_run0_eq (run_from_eq row21995Orientation.signs 32 40 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2 box21995_14_gram139_run32_eq (run_from_eq row21995Orientation.signs 32 8 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b481 box21995_14_gram139_run64_eq (box21995_14_gram139_run96_eq)))

def box21995_14_gram139 : Tree 12 := .close 104 0x8432824182314231432184ba81ba43b8a1b84296a1b481b48153a8b185b184b1b48194b0b490946084ba81baa1b8a1b481b440b1b48194b0b490946084ba40b1b48194b0b490946084baa8b140b1b48194b0b4a0b46084ba40b1b4a0b460a164a0b384b140b18491a6b0b4a0b4609460a3b8a0b3a8b1a0b140b1b4a0b690b460a3b8a1b8a164a0b384939283908343a2a83242b140b14391a6b091b061b0b4a0b690b4909460a3b8a1b598b3a5b3a2b3a0b390838253a3b2b3103210a3b898b38053a8b2a0b2b351b251b05121505310
private theorem box21995_14_gram139_checked : box21995_14_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram138_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram139_run (by decide +kernel)

private def box21995_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram138_right.bind (run row21995Orientation.signs 32 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460a0b384939083815385b140b1439191b0b4a0b690b4909460a3b898b3a0b3908340b1b4a0b310a3b898b3a0b38053a8b2a0b280b140b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram140_run0 : Option (Grid 12) := box21995_14_gram140_run0Rows.map Grid.ofRows
private theorem box21995_14_gram140_run0_eq : (box21995_14_gram138_right.bind (run row21995Orientation.signs 32 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460a0b384939083815385b140b1439191b0b4a0b690b4909460a3b898b3a0b3908340b1b4a0b310a3b898b3a0b38053a8b2a0b280b140b1b351b251b05121505310)) = box21995_14_gram140_run0 := by decide +kernel

private def box21995_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram140_run0.bind (run row21995Orientation.signs 32 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460))).map Grid.toRows)
private def box21995_14_gram140_run32 : Option (Grid 12) := box21995_14_gram140_run32Rows.map Grid.ofRows
private theorem box21995_14_gram140_run32_eq : (box21995_14_gram140_run0.bind (run row21995Orientation.signs 32 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460)) = box21995_14_gram140_run32 := by decide +kernel

private def box21995_14_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram140_run32.bind (run row21995Orientation.signs 6 0xb1a4a1848493819391839843))).map Grid.toRows)
private def box21995_14_gram140_run64 : Option (Grid 12) := box21995_14_gram140_run64Rows.map Grid.ofRows
private theorem box21995_14_gram140_run64_eq : (box21995_14_gram140_run32.bind (run row21995Orientation.signs 6 0xb1a4a1848493819391839843)) = box21995_14_gram140_run64 := by decide +kernel

private theorem box21995_14_gram140_run : box21995_14_gram138_right.bind (run row21995Orientation.signs 70 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460a0b384939083815385b140b1439191b0b4a0b690b4909460a3b898b3a0b3908340b1b4a0b310a3b898b3a0b38053a8b2a0b280b140b1b351b251b05121505310) = box21995_14_gram140_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460a0b384939083815385b140b1439191b0b4a0b690b4909460a3b898b3a0b3908340b1b4a0b310a3b898b3a0b38053a8b2a0b280b140b1b351b251b05121505310 box21995_14_gram140_run0_eq (run_from_eq row21995Orientation.signs 32 6 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460 box21995_14_gram140_run32_eq (box21995_14_gram140_run64_eq))

def box21995_14_gram140 : Tree 12 := .close 70 0xb1a4a18484938193918398434381435194b0b4909460984084ba81baa1b8a1b481b4a8b184b154b140b1b481b4a0b490946084baa1b440b194b0b4a0b490946040b1849191b0b4a08490b460a0b384939083815385b140b1439191b0b4a0b690b4909460a3b898b3a0b3908340b1b4a0b310a3b898b3a0b38053a8b2a0b280b140b1b351b251b05121505310
private theorem box21995_14_gram140_checked : box21995_14_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram138_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram140_run (by decide +kernel)

def box21995_14_gram138 : Tree 12 := .split 7 0xb460a3b8b690b310a8b2b251b051 0 5 (193216745072153) box21995_14_gram139 box21995_14_gram140
private theorem box21995_14_gram138_checked : box21995_14_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram134_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram138_run box21995_14_gram138_left_eq box21995_14_gram138_right_eq box21995_14_gram139_checked box21995_14_gram140_checked

def box21995_14_gram134 : Tree 12 := .split 4 0x8053325021505310 1 11 (77435648440008) box21995_14_gram135 box21995_14_gram138
private theorem box21995_14_gram134_checked : box21995_14_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram133_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram134_run box21995_14_gram134_left_eq box21995_14_gram134_right_eq box21995_14_gram135_checked box21995_14_gram138_checked

private def box21995_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram133_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310))).map Grid.toRows)
private def box21995_14_gram141_run0 : Option (Grid 12) := box21995_14_gram141_run0Rows.map Grid.ofRows
private theorem box21995_14_gram141_run0_eq : (box21995_14_gram133_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310)) = box21995_14_gram141_run0 := by decide +kernel

private theorem box21995_14_gram141_run : box21995_14_gram133_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310) = box21995_14_gram141_run0 :=
  box21995_14_gram141_run0_eq

private def box21995_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram141_run0 0 0 1 11 (77435648440008) false).map Grid.toRows)
private def box21995_14_gram141_left : Option (Grid 12) := box21995_14_gram141_leftRows.map Grid.ofRows
private theorem box21995_14_gram141_left_eq : splitChild? row21995Orientation.signs box21995_14_gram141_run0 0 0 1 11 (77435648440008) false = box21995_14_gram141_left := by decide +kernel

private def box21995_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram141_run0 0 0 1 11 (77435648440008) true).map Grid.toRows)
private def box21995_14_gram141_right : Option (Grid 12) := box21995_14_gram141_rightRows.map Grid.ofRows
private theorem box21995_14_gram141_right_eq : splitChild? row21995Orientation.signs box21995_14_gram141_run0 0 0 1 11 (77435648440008) true = box21995_14_gram141_right := by decide +kernel

private def box21995_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram141_left.bind (run row21995Orientation.signs 32 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b18491b4a0b4909460849340b1435143b091b0b4a0b4909460a0b3908354b140b1b4a0b4909460a3b898b3a0b3a0b1b310a3b8a1b8a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram142_run0 : Option (Grid 12) := box21995_14_gram142_run0Rows.map Grid.ofRows
private theorem box21995_14_gram142_run0_eq : (box21995_14_gram141_left.bind (run row21995Orientation.signs 32 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b18491b4a0b4909460849340b1435143b091b0b4a0b4909460a0b3908354b140b1b4a0b4909460a3b898b3a0b3a0b1b310a3b8a1b8a8b2a0b280b1b351b251b051)) = box21995_14_gram142_run0 := by decide +kernel

private def box21995_14_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram142_run0.bind (run row21995Orientation.signs 32 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b1))).map Grid.toRows)
private def box21995_14_gram142_run32 : Option (Grid 12) := box21995_14_gram142_run32Rows.map Grid.ofRows
private theorem box21995_14_gram142_run32_eq : (box21995_14_gram142_run0.bind (run row21995Orientation.signs 32 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b1)) = box21995_14_gram142_run32 := by decide +kernel

private def box21995_14_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram142_run32.bind (run row21995Orientation.signs 16 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1))).map Grid.toRows)
private def box21995_14_gram142_run64 : Option (Grid 12) := box21995_14_gram142_run64Rows.map Grid.ofRows
private theorem box21995_14_gram142_run64_eq : (box21995_14_gram142_run32.bind (run row21995Orientation.signs 16 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1)) = box21995_14_gram142_run64 := by decide +kernel

private theorem box21995_14_gram142_run : box21995_14_gram141_left.bind (run row21995Orientation.signs 80 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b18491b4a0b4909460849340b1435143b091b0b4a0b4909460a0b3908354b140b1b4a0b4909460a3b898b3a0b3a0b1b310a3b8a1b8a8b2a0b280b1b351b251b051) = box21995_14_gram142_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b18491b4a0b4909460849340b1435143b091b0b4a0b4909460a0b3908354b140b1b4a0b4909460a3b898b3a0b3a0b1b310a3b8a1b8a8b2a0b280b1b351b251b051 box21995_14_gram142_run0_eq (run_from_eq row21995Orientation.signs 32 16 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b1 box21995_14_gram142_run32_eq (box21995_14_gram142_run64_eq))

private def box21995_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram142_run64 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram142_left : Option (Grid 12) := box21995_14_gram142_leftRows.map Grid.ofRows
private theorem box21995_14_gram142_left_eq : splitChild? row21995Orientation.signs box21995_14_gram142_run64 0 0 0 5 (203958529519055) false = box21995_14_gram142_left := by decide +kernel

private def box21995_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram142_run64 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram142_right : Option (Grid 12) := box21995_14_gram142_rightRows.map Grid.ofRows
private theorem box21995_14_gram142_right_eq : splitChild? row21995Orientation.signs box21995_14_gram142_run64 0 0 0 5 (203958529519055) true = box21995_14_gram142_right := by decide +kernel

private def box21995_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram142_left.bind (run row21995Orientation.signs 18 0x43626341423161b0321063b943b88493b481b351435194a0b690b49094602150b6405310))).map Grid.toRows)
private def box21995_14_gram143_run0 : Option (Grid 12) := box21995_14_gram143_run0Rows.map Grid.ofRows
private theorem box21995_14_gram143_run0_eq : (box21995_14_gram142_left.bind (run row21995Orientation.signs 18 0x43626341423161b0321063b943b88493b481b351435194a0b690b49094602150b6405310)) = box21995_14_gram143_run0 := by decide +kernel

private theorem box21995_14_gram143_run : box21995_14_gram142_left.bind (run row21995Orientation.signs 18 0x43626341423161b0321063b943b88493b481b351435194a0b690b49094602150b6405310) = box21995_14_gram143_run0 :=
  box21995_14_gram143_run0_eq

def box21995_14_gram143 : Tree 12 := .close 18 0x43626341423161b0321063b943b88493b481b351435194a0b690b49094602150b6405310
private theorem box21995_14_gram143_checked : box21995_14_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram143_run (by decide +kernel)

private def box21995_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram142_right.bind (run row21995Orientation.signs 12 0x436263424231321063b943b8b481b35143512150b6405310))).map Grid.toRows)
private def box21995_14_gram144_run0 : Option (Grid 12) := box21995_14_gram144_run0Rows.map Grid.ofRows
private theorem box21995_14_gram144_run0_eq : (box21995_14_gram142_right.bind (run row21995Orientation.signs 12 0x436263424231321063b943b8b481b35143512150b6405310)) = box21995_14_gram144_run0 := by decide +kernel

private theorem box21995_14_gram144_run : box21995_14_gram142_right.bind (run row21995Orientation.signs 12 0x436263424231321063b943b8b481b35143512150b6405310) = box21995_14_gram144_run0 :=
  box21995_14_gram144_run0_eq

def box21995_14_gram144 : Tree 12 := .close 12 0x436263424231321063b943b8b481b35143512150b6405310
private theorem box21995_14_gram144_checked : box21995_14_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram144_run (by decide +kernel)

def box21995_14_gram142 : Tree 12 := .split 80 0x84ba43b884b154b140b1b481b490946084ba40b1b48194a0b490946084ba40b1b481b490946084ba908340b1b481b4909460984084ba908340b1b481b4909460984084baa8b184b140b1b4a094a0b4909460a0b140b1b4a0b4909460a1b440b18491b4a0b4909460849340b1435143b091b0b4a0b4909460a0b3908354b140b1b4a0b4909460a3b898b3a0b3a0b1b310a3b8a1b8a8b2a0b280b1b351b251b051 0 5 (203958529519055) box21995_14_gram143 box21995_14_gram144
private theorem box21995_14_gram142_checked : box21995_14_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram141_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram142_run box21995_14_gram142_left_eq box21995_14_gram142_right_eq box21995_14_gram143_checked box21995_14_gram144_checked

private def box21995_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram141_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460849340b14351b4a0b46054b140b143b0b4a0b46040b1b4a0b49040b1b690b4909460a0b3908340b1b460a3b898b3b690b310a8b2a0b285b180b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram145_run0 : Option (Grid 12) := box21995_14_gram145_run0Rows.map Grid.ofRows
private theorem box21995_14_gram145_run0_eq : (box21995_14_gram141_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460849340b14351b4a0b46054b140b143b0b4a0b46040b1b4a0b49040b1b690b4909460a0b3908340b1b460a3b898b3b690b310a8b2a0b285b180b1b351b251b051)) = box21995_14_gram145_run0 := by decide +kernel

private def box21995_14_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram145_run0.bind (run row21995Orientation.signs 9 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460))).map Grid.toRows)
private def box21995_14_gram145_run32 : Option (Grid 12) := box21995_14_gram145_run32Rows.map Grid.ofRows
private theorem box21995_14_gram145_run32_eq : (box21995_14_gram145_run0.bind (run row21995Orientation.signs 9 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460)) = box21995_14_gram145_run32 := by decide +kernel

private theorem box21995_14_gram145_run : box21995_14_gram141_right.bind (run row21995Orientation.signs 41 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460849340b14351b4a0b46054b140b143b0b4a0b46040b1b4a0b49040b1b690b4909460a0b3908340b1b460a3b898b3b690b310a8b2a0b285b180b1b351b251b051) = box21995_14_gram145_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460849340b14351b4a0b46054b140b143b0b4a0b46040b1b4a0b49040b1b690b4909460a0b3908340b1b460a3b898b3b690b310a8b2a0b285b180b1b351b251b051 box21995_14_gram145_run0_eq (box21995_14_gram145_run32_eq)

private def box21995_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram145_run32 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram145_left : Option (Grid 12) := box21995_14_gram145_leftRows.map Grid.ofRows
private theorem box21995_14_gram145_left_eq : splitChild? row21995Orientation.signs box21995_14_gram145_run32 0 0 0 5 (203958529519055) false = box21995_14_gram145_left := by decide +kernel

private def box21995_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram145_run32 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram145_right : Option (Grid 12) := box21995_14_gram145_rightRows.map Grid.ofRows
private theorem box21995_14_gram145_right_eq : splitChild? row21995Orientation.signs box21995_14_gram145_run32 0 0 0 5 (203958529519055) true = box21995_14_gram145_right := by decide +kernel

private def box21995_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram145_left.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b892839083815340b194b0b4a0b490946098b3a0b39083825340b1849191b0b4a0b4909460b3103210a3b8a1b498b3a0b390838053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram146_run0 : Option (Grid 12) := box21995_14_gram146_run0Rows.map Grid.ofRows
private theorem box21995_14_gram146_run0_eq : (box21995_14_gram145_left.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b892839083815340b194b0b4a0b490946098b3a0b39083825340b1849191b0b4a0b4909460b3103210a3b8a1b498b3a0b390838053a8b2a0b2b351b251b05121505310)) = box21995_14_gram146_run0 := by decide +kernel

private def box21995_14_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram146_run0.bind (run row21995Orientation.signs 20 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b89283))).map Grid.toRows)
private def box21995_14_gram146_run32 : Option (Grid 12) := box21995_14_gram146_run32Rows.map Grid.ofRows
private theorem box21995_14_gram146_run32_eq : (box21995_14_gram146_run0.bind (run row21995Orientation.signs 20 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b89283)) = box21995_14_gram146_run32 := by decide +kernel

private theorem box21995_14_gram146_run : box21995_14_gram145_left.bind (run row21995Orientation.signs 52 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b892839083815340b194b0b4a0b490946098b3a0b39083825340b1849191b0b4a0b4909460b3103210a3b8a1b498b3a0b390838053a8b2a0b2b351b251b05121505310) = box21995_14_gram146_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b892839083815340b194b0b4a0b490946098b3a0b39083825340b1849191b0b4a0b4909460b3103210a3b8a1b498b3a0b390838053a8b2a0b2b351b251b05121505310 box21995_14_gram146_run0_eq (box21995_14_gram146_run32_eq)

def box21995_14_gram146 : Tree 12 := .close 52 0x8231824084ba81baa1b84296a8b4a1b481b4a8b184b140b1b48194b0b4a0b490946084baa1b892839083815340b194b0b4a0b490946098b3a0b39083825340b1849191b0b4a0b4909460b3103210a3b8a1b498b3a0b390838053a8b2a0b2b351b251b05121505310
private theorem box21995_14_gram146_checked : box21995_14_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram145_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram146_run (by decide +kernel)

private def box21995_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram145_right.bind (run row21995Orientation.signs 32 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690b490946084baa1b8a0b390838153805385b140b1849194b091b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram147_run0 : Option (Grid 12) := box21995_14_gram147_run0Rows.map Grid.ofRows
private theorem box21995_14_gram147_run0_eq : (box21995_14_gram145_right.bind (run row21995Orientation.signs 32 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690b490946084baa1b8a0b390838153805385b140b1849194b091b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b4a0b46021505310)) = box21995_14_gram147_run0 := by decide +kernel

private def box21995_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram147_run0.bind (run row21995Orientation.signs 15 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690))).map Grid.toRows)
private def box21995_14_gram147_run32 : Option (Grid 12) := box21995_14_gram147_run32Rows.map Grid.ofRows
private theorem box21995_14_gram147_run32_eq : (box21995_14_gram147_run0.bind (run row21995Orientation.signs 15 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690)) = box21995_14_gram147_run32 := by decide +kernel

private theorem box21995_14_gram147_run : box21995_14_gram145_right.bind (run row21995Orientation.signs 47 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690b490946084baa1b8a0b390838153805385b140b1849194b091b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b4a0b46021505310) = box21995_14_gram147_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690b490946084baa1b8a0b390838153805385b140b1849194b091b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b4a0b46021505310 box21995_14_gram147_run0_eq (box21995_14_gram147_run32_eq)

def box21995_14_gram147 : Tree 12 := .close 47 0x41baa1b881b4b1a4a194a164815385b184b1a6b094b091b061b0b4a0b690b490946084baa1b8a0b390838153805385b140b1849194b091b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b4a0b46021505310
private theorem box21995_14_gram147_checked : box21995_14_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram145_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram147_run (by decide +kernel)

def box21995_14_gram145 : Tree 12 := .split 41 0x40b1b4a0b46040b1b4a0b46040b1b4a0b460849340b14351b4a0b46054b140b143b0b4a0b46040b1b4a0b49040b1b690b4909460a0b3908340b1b460a3b898b3b690b310a8b2a0b285b180b1b351b251b051 0 5 (203958529519055) box21995_14_gram146 box21995_14_gram147
private theorem box21995_14_gram145_checked : box21995_14_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram141_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram145_run box21995_14_gram145_left_eq box21995_14_gram145_right_eq box21995_14_gram146_checked box21995_14_gram147_checked

def box21995_14_gram141 : Tree 12 := .split 7 0x2153321021538053325021505310 1 11 (77435648440008) box21995_14_gram142 box21995_14_gram145
private theorem box21995_14_gram141_checked : box21995_14_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram141_run box21995_14_gram141_left_eq box21995_14_gram141_right_eq box21995_14_gram142_checked box21995_14_gram145_checked

def box21995_14_gram133 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box21995_14_gram134 box21995_14_gram141
theorem box21995_14_gram133_checked : box21995_14_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram133_run box21995_14_gram133_left_eq box21995_14_gram133_right_eq box21995_14_gram134_checked box21995_14_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
