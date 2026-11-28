module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram96_right.bind (run row21995Orientation.signs 8 0x321098b321538053b351325021505310))).map Grid.toRows)
private def box21995_12_gram108_run0 : Option (Grid 12) := box21995_12_gram108_run0Rows.map Grid.ofRows
private theorem box21995_12_gram108_run0_eq : (box21995_12_gram96_right.bind (run row21995Orientation.signs 8 0x321098b321538053b351325021505310)) = box21995_12_gram108_run0 := by decide +kernel

private theorem box21995_12_gram108_run : box21995_12_gram96_right.bind (run row21995Orientation.signs 8 0x321098b321538053b351325021505310) = box21995_12_gram108_run0 :=
  box21995_12_gram108_run0_eq

private def box21995_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram108_run0 0 0 1 11 (87463589881357) false).map Grid.toRows)
private def box21995_12_gram108_left : Option (Grid 12) := box21995_12_gram108_leftRows.map Grid.ofRows
private theorem box21995_12_gram108_left_eq : splitChild? row21995Orientation.signs box21995_12_gram108_run0 0 0 1 11 (87463589881357) false = box21995_12_gram108_left := by decide +kernel

private def box21995_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram108_run0 0 0 1 11 (87463589881357) true).map Grid.toRows)
private def box21995_12_gram108_right : Option (Grid 12) := box21995_12_gram108_rightRows.map Grid.ofRows
private theorem box21995_12_gram108_right_eq : splitChild? row21995Orientation.signs box21995_12_gram108_run0 0 0 1 11 (87463589881357) true = box21995_12_gram108_right := by decide +kernel

private def box21995_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram108_left.bind (run row21995Orientation.signs 13 0xa13298b3a2b3b690a3b89083a8b2a3b285b180b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram109_run0 : Option (Grid 12) := box21995_12_gram109_run0Rows.map Grid.ofRows
private theorem box21995_12_gram109_run0_eq : (box21995_12_gram108_left.bind (run row21995Orientation.signs 13 0xa13298b3a2b3b690a3b89083a8b2a3b285b180b1b351b251b051)) = box21995_12_gram109_run0 := by decide +kernel

private theorem box21995_12_gram109_run : box21995_12_gram108_left.bind (run row21995Orientation.signs 13 0xa13298b3a2b3b690a3b89083a8b2a3b285b180b1b351b251b051) = box21995_12_gram109_run0 :=
  box21995_12_gram109_run0_eq

private def box21995_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram109_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram109_left : Option (Grid 12) := box21995_12_gram109_leftRows.map Grid.ofRows
private theorem box21995_12_gram109_left_eq : splitChild? row21995Orientation.signs box21995_12_gram109_run0 0 0 0 5 (203220157994468) false = box21995_12_gram109_left := by decide +kernel

private def box21995_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram109_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram109_right : Option (Grid 12) := box21995_12_gram109_rightRows.map Grid.ofRows
private theorem box21995_12_gram109_right_eq : splitChild? row21995Orientation.signs box21995_12_gram109_run0 0 0 0 5 (203220157994468) true = box21995_12_gram109_right := by decide +kernel

private def box21995_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram109_left.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b4909460a3b898b3a0b390838253815340b1b4a0b49094607120b3103210a3b898b3a0b390838053a8b2a0b2b762a13271327032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram110_run0 : Option (Grid 12) := box21995_12_gram110_run0Rows.map Grid.ofRows
private theorem box21995_12_gram110_run0_eq : (box21995_12_gram109_left.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b4909460a3b898b3a0b390838253815340b1b4a0b49094607120b3103210a3b898b3a0b390838053a8b2a0b2b762a13271327032a2b1b351b251b051325021505310)) = box21995_12_gram110_run0 := by decide +kernel

private def box21995_12_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram110_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b490))).map Grid.toRows)
private def box21995_12_gram110_run32 : Option (Grid 12) := box21995_12_gram110_run32Rows.map Grid.ofRows
private theorem box21995_12_gram110_run32_eq : (box21995_12_gram110_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b490)) = box21995_12_gram110_run32 := by decide +kernel

private def box21995_12_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram110_run32.bind (run row21995Orientation.signs 1 0xa872))).map Grid.toRows)
private def box21995_12_gram110_run64 : Option (Grid 12) := box21995_12_gram110_run64Rows.map Grid.ofRows
private theorem box21995_12_gram110_run64_eq : (box21995_12_gram110_run32.bind (run row21995Orientation.signs 1 0xa872)) = box21995_12_gram110_run64 := by decide +kernel

private theorem box21995_12_gram110_run : box21995_12_gram109_left.bind (run row21995Orientation.signs 65 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b4909460a3b898b3a0b390838253815340b1b4a0b49094607120b3103210a3b898b3a0b390838053a8b2a0b2b762a13271327032a2b1b351b251b051325021505310) = box21995_12_gram110_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b4909460a3b898b3a0b390838253815340b1b4a0b49094607120b3103210a3b898b3a0b390838053a8b2a0b2b762a13271327032a2b1b351b251b051325021505310 box21995_12_gram110_run0_eq (run_from_eq row21995Orientation.signs 32 1 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b490 box21995_12_gram110_run32_eq (box21995_12_gram110_run64_eq))

def box21995_12_gram110 : Tree 12 := .close 65 0xa872a8b1a271a231823181baa3b8a1b871a4a194a1648153a8b185b194b091b0b4a0a6909460a1b8a164a064a0b39083815385b174b140b1a6b061b0b4a0b690b4909460a3b898b3a0b390838253815340b1b4a0b49094607120b3103210a3b898b3a0b390838053a8b2a0b2b762a13271327032a2b1b351b251b051325021505310
private theorem box21995_12_gram110_checked : box21995_12_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram109_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram110_run (by decide +kernel)

private def box21995_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram109_right.bind (run row21995Orientation.signs 32 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0b4a0b4909460a1b8a164a0b390838153805385b140b161b0b4a0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_12_gram111_run0 : Option (Grid 12) := box21995_12_gram111_run0Rows.map Grid.ofRows
private theorem box21995_12_gram111_run0_eq : (box21995_12_gram109_right.bind (run row21995Orientation.signs 32 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0b4a0b4909460a1b8a164a0b390838153805385b140b161b0b4a0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b46021505310)) = box21995_12_gram111_run0 := by decide +kernel

private def box21995_12_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram111_run0.bind (run row21995Orientation.signs 11 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0))).map Grid.toRows)
private def box21995_12_gram111_run32 : Option (Grid 12) := box21995_12_gram111_run32Rows.map Grid.ofRows
private theorem box21995_12_gram111_run32_eq : (box21995_12_gram111_run0.bind (run row21995Orientation.signs 11 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0)) = box21995_12_gram111_run32 := by decide +kernel

private theorem box21995_12_gram111_run : box21995_12_gram109_right.bind (run row21995Orientation.signs 43 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0b4a0b4909460a1b8a164a0b390838153805385b140b161b0b4a0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b46021505310) = box21995_12_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0b4a0b4909460a1b8a164a0b390838153805385b140b161b0b4a0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b46021505310 box21995_12_gram111_run0_eq (box21995_12_gram111_run32_eq)

def box21995_12_gram111 : Tree 12 := .close 43 0x41baa1b8b1a4a194a1648153a8b185b1a6b094b091b0b4a0b4909460a1b8a164a0b390838153805385b140b161b0b4a0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b240b1b351b251b051b46021505310
private theorem box21995_12_gram111_checked : box21995_12_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram111_run (by decide +kernel)

def box21995_12_gram109 : Tree 12 := .split 13 0xa13298b3a2b3b690a3b89083a8b2a3b285b180b1b351b251b051 0 5 (203220157994468) box21995_12_gram110 box21995_12_gram111
private theorem box21995_12_gram109_checked : box21995_12_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram109_run box21995_12_gram109_left_eq box21995_12_gram109_right_eq box21995_12_gram110_checked box21995_12_gram111_checked

private def box21995_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram108_right.bind (run row21995Orientation.signs 9 0xb460b690a3b89083a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram112_run0 : Option (Grid 12) := box21995_12_gram112_run0Rows.map Grid.ofRows
private theorem box21995_12_gram112_run0_eq : (box21995_12_gram108_right.bind (run row21995Orientation.signs 9 0xb460b690a3b89083a8b285b1b351b251b051)) = box21995_12_gram112_run0 := by decide +kernel

private theorem box21995_12_gram112_run : box21995_12_gram108_right.bind (run row21995Orientation.signs 9 0xb460b690a3b89083a8b285b1b351b251b051) = box21995_12_gram112_run0 :=
  box21995_12_gram112_run0_eq

private def box21995_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram112_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram112_left : Option (Grid 12) := box21995_12_gram112_leftRows.map Grid.ofRows
private theorem box21995_12_gram112_left_eq : splitChild? row21995Orientation.signs box21995_12_gram112_run0 0 0 0 5 (203220157994468) false = box21995_12_gram112_left := by decide +kernel

private def box21995_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram112_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram112_right : Option (Grid 12) := box21995_12_gram112_rightRows.map Grid.ofRows
private theorem box21995_12_gram112_right_eq : splitChild? row21995Orientation.signs box21995_12_gram112_run0 0 0 0 5 (203220157994468) true = box21995_12_gram112_right := by decide +kernel

private def box21995_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram112_left.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908354b140b1b490b4609460b7207120b3103210a3b898b39083825381538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram113_run0 : Option (Grid 12) := box21995_12_gram113_run0Rows.map Grid.ofRows
private theorem box21995_12_gram113_run0_eq : (box21995_12_gram112_left.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908354b140b1b490b4609460b7207120b3103210a3b898b39083825381538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_12_gram113_run0 := by decide +kernel

private def box21995_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram113_run0.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690))).map Grid.toRows)
private def box21995_12_gram113_run32 : Option (Grid 12) := box21995_12_gram113_run32Rows.map Grid.ofRows
private theorem box21995_12_gram113_run32_eq : (box21995_12_gram113_run0.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690)) = box21995_12_gram113_run32 := by decide +kernel

private def box21995_12_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram113_run32.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b18491))).map Grid.toRows)
private def box21995_12_gram113_run64 : Option (Grid 12) := box21995_12_gram113_run64Rows.map Grid.ofRows
private theorem box21995_12_gram113_run64_eq : (box21995_12_gram113_run32.bind (run row21995Orientation.signs 32 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b18491)) = box21995_12_gram113_run64 := by decide +kernel

private def box21995_12_gram113_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram113_run64.bind (run row21995Orientation.signs 25 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0))).map Grid.toRows)
private def box21995_12_gram113_run96 : Option (Grid 12) := box21995_12_gram113_run96Rows.map Grid.ofRows
private theorem box21995_12_gram113_run96_eq : (box21995_12_gram113_run64.bind (run row21995Orientation.signs 25 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0)) = box21995_12_gram113_run96 := by decide +kernel

private theorem box21995_12_gram113_run : box21995_12_gram112_left.bind (run row21995Orientation.signs 121 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908354b140b1b490b4609460b7207120b3103210a3b898b39083825381538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_12_gram113_run96 :=
  run_from_eq row21995Orientation.signs 32 89 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908354b140b1b490b4609460b7207120b3103210a3b898b39083825381538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_12_gram113_run0_eq (run_from_eq row21995Orientation.signs 32 57 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690 box21995_12_gram113_run32_eq (run_from_eq row21995Orientation.signs 32 25 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b18491 box21995_12_gram113_run64_eq (box21995_12_gram113_run96_eq)))

def box21995_12_gram113 : Tree 12 := .close 121 0xa762a642764276b142b1b7a1b481a271b261a231b64084ba74ba71baa1b84296a1b481b461a4815385b184b1b781b48194b0a690b490946084ba81baa3b8a1b8a194a094a164a0b3a8b140b1b481a9b094a0a690b4909460a84084baa3b8a094a164a8548153a53285b184b154b140b1849194b0a3b0b4a0a690b460946084ba815385b1a0b140b191b0b4a0b690b460a164a5b3a0b38493928390838153a13285b140b143914351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908354b140b1b490b4609460b7207120b3103210a3b898b39083825381538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_12_gram113_checked : box21995_12_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram113_run (by decide +kernel)

private def box21995_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram112_right.bind (run row21995Orientation.signs 32 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493908382538153a13285b140b143b091b061b0b4a0b690a690b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram114_run0 : Option (Grid 12) := box21995_12_gram114_run0Rows.map Grid.ofRows
private theorem box21995_12_gram114_run0_eq : (box21995_12_gram112_right.bind (run row21995Orientation.signs 32 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493908382538153a13285b140b143b091b061b0b4a0b690a690b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310)) = box21995_12_gram114_run0 := by decide +kernel

private def box21995_12_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram114_run0.bind (run row21995Orientation.signs 32 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493))).map Grid.toRows)
private def box21995_12_gram114_run32 : Option (Grid 12) := box21995_12_gram114_run32Rows.map Grid.ofRows
private theorem box21995_12_gram114_run32_eq : (box21995_12_gram114_run0.bind (run row21995Orientation.signs 32 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493)) = box21995_12_gram114_run32 := by decide +kernel

private theorem box21995_12_gram114_run : box21995_12_gram112_right.bind (run row21995Orientation.signs 64 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493908382538153a13285b140b143b091b061b0b4a0b690a690b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310) = box21995_12_gram114_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493908382538153a13285b140b143b091b061b0b4a0b690a690b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310 box21995_12_gram114_run0_eq (box21995_12_gram114_run32_eq)

def box21995_12_gram114 : Tree 12 := .close 64 0xa194a1849184a854a5b184b154b1b48194a0b490946084baa1b8a1b4a0648153a84285b184b142b1a0b140b1b4a0a690b4908490946084baa164a2b3a0b38493908382538153a13285b140b143b091b061b0b4a0b690a690b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310
private theorem box21995_12_gram114_checked : box21995_12_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram114_run (by decide +kernel)

def box21995_12_gram112 : Tree 12 := .split 9 0xb460b690a3b89083a8b285b1b351b251b051 0 5 (203220157994468) box21995_12_gram113 box21995_12_gram114
private theorem box21995_12_gram112_checked : box21995_12_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram112_run box21995_12_gram112_left_eq box21995_12_gram112_right_eq box21995_12_gram113_checked box21995_12_gram114_checked

def box21995_12_gram108 : Tree 12 := .split 8 0x321098b321538053b351325021505310 1 11 (87463589881357) box21995_12_gram109 box21995_12_gram112
theorem box21995_12_gram108_checked : box21995_12_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram108_run box21995_12_gram108_left_eq box21995_12_gram108_right_eq box21995_12_gram109_checked box21995_12_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
