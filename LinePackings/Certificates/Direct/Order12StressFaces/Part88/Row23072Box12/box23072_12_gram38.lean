module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_12_gram38_run : box23072_12_gram37_left.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram37_left :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram37_left

private def box23072_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram37_left 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23072_12_gram38_left : Option (Grid 12) := box23072_12_gram38_leftRows.map Grid.ofRows
private theorem box23072_12_gram38_left_eq : splitChild? row23072Orientation.signs box23072_12_gram37_left 0 0 0 5 (197849766060296) false = box23072_12_gram38_left := by decide +kernel

private def box23072_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram37_left 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23072_12_gram38_right : Option (Grid 12) := box23072_12_gram38_rightRows.map Grid.ofRows
private theorem box23072_12_gram38_right_eq : splitChild? row23072Orientation.signs box23072_12_gram37_left 0 0 0 5 (197849766060296) true = box23072_12_gram38_right := by decide +kernel

private def box23072_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram38_left.bind (run row23072Orientation.signs 19 0xa164b4906490b460406161b06490b96060527120321061b565b27032b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram39_run0 : Option (Grid 12) := box23072_12_gram39_run0Rows.map Grid.ofRows
private theorem box23072_12_gram39_run0_eq : (box23072_12_gram38_left.bind (run row23072Orientation.signs 19 0xa164b4906490b460406161b06490b96060527120321061b565b27032b251b051325021505310)) = box23072_12_gram39_run0 := by decide +kernel

private theorem box23072_12_gram39_run : box23072_12_gram38_left.bind (run row23072Orientation.signs 19 0xa164b4906490b460406161b06490b96060527120321061b565b27032b251b051325021505310) = box23072_12_gram39_run0 :=
  box23072_12_gram39_run0_eq

private def box23072_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram39_run0 0 0 1 11 (98531849589884) false).map Grid.toRows)
private def box23072_12_gram39_left : Option (Grid 12) := box23072_12_gram39_leftRows.map Grid.ofRows
private theorem box23072_12_gram39_left_eq : splitChild? row23072Orientation.signs box23072_12_gram39_run0 0 0 1 11 (98531849589884) false = box23072_12_gram39_left := by decide +kernel

private def box23072_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram39_run0 0 0 1 11 (98531849589884) true).map Grid.toRows)
private def box23072_12_gram39_right : Option (Grid 12) := box23072_12_gram39_rightRows.map Grid.ofRows
private theorem box23072_12_gram39_right_eq : splitChild? row23072Orientation.signs box23072_12_gram39_run0 0 0 1 11 (98531849589884) true = box23072_12_gram39_right := by decide +kernel

private def box23072_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram39_left.bind (run row23072Orientation.signs 32 0x53a77385a5b485b4a354a5b184b154b1b4814351b49084ba81baa1b454b140b1b4a1846184baa3b8a1b8a164a8b186b1a86161b0b4906490b96086b140b1b051b310))).map Grid.toRows)
private def box23072_12_gram40_run0 : Option (Grid 12) := box23072_12_gram40_run0Rows.map Grid.ofRows
private theorem box23072_12_gram40_run0_eq : (box23072_12_gram39_left.bind (run row23072Orientation.signs 32 0x53a77385a5b485b4a354a5b184b154b1b4814351b49084ba81baa1b454b140b1b4a1846184baa3b8a1b8a164a8b186b1a86161b0b4906490b96086b140b1b051b310)) = box23072_12_gram40_run0 := by decide +kernel

private def box23072_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram40_run0.bind (run row23072Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box23072_12_gram40_run32 : Option (Grid 12) := box23072_12_gram40_run32Rows.map Grid.ofRows
private theorem box23072_12_gram40_run32_eq : (box23072_12_gram40_run0.bind (run row23072Orientation.signs 1 0x53a7)) = box23072_12_gram40_run32 := by decide +kernel

private theorem box23072_12_gram40_run : box23072_12_gram39_left.bind (run row23072Orientation.signs 33 0x53a77385a5b485b4a354a5b184b154b1b4814351b49084ba81baa1b454b140b1b4a1846184baa3b8a1b8a164a8b186b1a86161b0b4906490b96086b140b1b051b310) = box23072_12_gram40_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0x53a77385a5b485b4a354a5b184b154b1b4814351b49084ba81baa1b454b140b1b4a1846184baa3b8a1b8a164a8b186b1a86161b0b4906490b96086b140b1b051b310 box23072_12_gram40_run0_eq (box23072_12_gram40_run32_eq)

def box23072_12_gram40 : Tree 12 := .close 33 0x53a77385a5b485b4a354a5b184b154b1b4814351b49084ba81baa1b454b140b1b4a1846184baa3b8a1b8a164a8b186b1a86161b0b4906490b96086b140b1b051b310
private theorem box23072_12_gram40_checked : box23072_12_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram40_run (by decide +kernel)

private def box23072_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram39_right.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1b490649084ba74ba40b1b4a1a1b8a16476a2a8b1a8618461b490649084baa3b8a18786b1a861406161b06490b960b31061b5738586b185b1b7814061b05161b0))).map Grid.toRows)
private def box23072_12_gram41_run0 : Option (Grid 12) := box23072_12_gram41_run0Rows.map Grid.ofRows
private theorem box23072_12_gram41_run0_eq : (box23072_12_gram39_right.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1b490649084ba74ba40b1b4a1a1b8a16476a2a8b1a8618461b490649084baa3b8a18786b1a861406161b06490b960b31061b5738586b185b1b7814061b05161b0)) = box23072_12_gram41_run0 := by decide +kernel

private def box23072_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram41_run0.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1))).map Grid.toRows)
private def box23072_12_gram41_run32 : Option (Grid 12) := box23072_12_gram41_run32Rows.map Grid.ofRows
private theorem box23072_12_gram41_run32_eq : (box23072_12_gram41_run0.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1)) = box23072_12_gram41_run32 := by decide +kernel

private def box23072_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram41_run32.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1))).map Grid.toRows)
private def box23072_12_gram41_run64 : Option (Grid 12) := box23072_12_gram41_run64Rows.map Grid.ofRows
private theorem box23072_12_gram41_run64_eq : (box23072_12_gram41_run32.bind (run row23072Orientation.signs 32 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1)) = box23072_12_gram41_run64 := by decide +kernel

private def box23072_12_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram41_run64.bind (run row23072Orientation.signs 19 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354))).map Grid.toRows)
private def box23072_12_gram41_run96 : Option (Grid 12) := box23072_12_gram41_run96Rows.map Grid.ofRows
private theorem box23072_12_gram41_run96_eq : (box23072_12_gram41_run64.bind (run row23072Orientation.signs 19 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354)) = box23072_12_gram41_run96 := by decide +kernel

private theorem box23072_12_gram41_run : box23072_12_gram39_right.bind (run row23072Orientation.signs 115 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1b490649084ba74ba40b1b4a1a1b8a16476a2a8b1a8618461b490649084baa3b8a18786b1a861406161b06490b960b31061b5738586b185b1b7814061b05161b0) = box23072_12_gram41_run96 :=
  run_from_eq row23072Orientation.signs 32 83 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1b490649084ba74ba40b1b4a1a1b8a16476a2a8b1a8618461b490649084baa3b8a18786b1a861406161b06490b960b31061b5738586b185b1b7814061b05161b0 box23072_12_gram41_run0_eq (run_from_eq row23072Orientation.signs 32 51 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1 box23072_12_gram41_run32_eq (run_from_eq row23072Orientation.signs 32 19 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1 box23072_12_gram41_run64_eq (box23072_12_gram41_run96_eq)))

private def box23072_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram41_run96 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box23072_12_gram41_left : Option (Grid 12) := box23072_12_gram41_leftRows.map Grid.ofRows
private theorem box23072_12_gram41_left_eq : splitChild? row23072Orientation.signs box23072_12_gram41_run96 0 0 0 5 (192479374126124) false = box23072_12_gram41_left := by decide +kernel

private def box23072_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram41_run96 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box23072_12_gram41_right : Option (Grid 12) := box23072_12_gram41_rightRows.map Grid.ofRows
private theorem box23072_12_gram41_right_eq : splitChild? row23072Orientation.signs box23072_12_gram41_run96 0 0 0 5 (192479374126124) true = box23072_12_gram41_right := by decide +kernel

private def box23072_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram41_left.bind (run row23072Orientation.signs 27 0xa064a07240b1b481a271a6b064b0b4a0b4906490b9607120a1b871a4a253a07260528132a5b1a2b1a0b140b1b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram42_run0 : Option (Grid 12) := box23072_12_gram42_run0Rows.map Grid.ofRows
private theorem box23072_12_gram42_run0_eq : (box23072_12_gram41_left.bind (run row23072Orientation.signs 27 0xa064a07240b1b481a271a6b064b0b4a0b4906490b9607120a1b871a4a253a07260528132a5b1a2b1a0b140b1b251b051325021505310)) = box23072_12_gram42_run0 := by decide +kernel

private theorem box23072_12_gram42_run : box23072_12_gram41_left.bind (run row23072Orientation.signs 27 0xa064a07240b1b481a271a6b064b0b4a0b4906490b9607120a1b871a4a253a07260528132a5b1a2b1a0b140b1b251b051325021505310) = box23072_12_gram42_run0 :=
  box23072_12_gram42_run0_eq

def box23072_12_gram42 : Tree 12 := .close 27 0xa064a07240b1b481a271a6b064b0b4a0b4906490b9607120a1b871a4a253a07260528132a5b1a2b1a0b140b1b251b051325021505310
private theorem box23072_12_gram42_checked : box23072_12_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram42_run (by decide +kernel)

private def box23072_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram41_right.bind (run row23072Orientation.signs 32 0xa094a072a9b140b1b481a2719031a9b091b0b490b960712084baa1b8a1b471a4918498b3a2538132a5b184b140b184617461b351b0517621b4a0b490649032502150b9405310))).map Grid.toRows)
private def box23072_12_gram43_run0 : Option (Grid 12) := box23072_12_gram43_run0Rows.map Grid.ofRows
private theorem box23072_12_gram43_run0_eq : (box23072_12_gram41_right.bind (run row23072Orientation.signs 32 0xa094a072a9b140b1b481a2719031a9b091b0b490b960712084baa1b8a1b471a4918498b3a2538132a5b184b140b184617461b351b0517621b4a0b490649032502150b9405310)) = box23072_12_gram43_run0 := by decide +kernel

private def box23072_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram43_run0.bind (run row23072Orientation.signs 3 0xa094a072a9b1))).map Grid.toRows)
private def box23072_12_gram43_run32 : Option (Grid 12) := box23072_12_gram43_run32Rows.map Grid.ofRows
private theorem box23072_12_gram43_run32_eq : (box23072_12_gram43_run0.bind (run row23072Orientation.signs 3 0xa094a072a9b1)) = box23072_12_gram43_run32 := by decide +kernel

private theorem box23072_12_gram43_run : box23072_12_gram41_right.bind (run row23072Orientation.signs 35 0xa094a072a9b140b1b481a2719031a9b091b0b490b960712084baa1b8a1b471a4918498b3a2538132a5b184b140b184617461b351b0517621b4a0b490649032502150b9405310) = box23072_12_gram43_run32 :=
  run_from_eq row23072Orientation.signs 32 3 0xa094a072a9b140b1b481a2719031a9b091b0b490b960712084baa1b8a1b471a4918498b3a2538132a5b184b140b184617461b351b0517621b4a0b490649032502150b9405310 box23072_12_gram43_run0_eq (box23072_12_gram43_run32_eq)

def box23072_12_gram43 : Tree 12 := .close 35 0xa094a072a9b140b1b481a2719031a9b091b0b490b960712084baa1b8a1b471a4918498b3a2538132a5b184b140b184617461b351b0517621b4a0b490649032502150b9405310
private theorem box23072_12_gram43_checked : box23072_12_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram43_run (by decide +kernel)

def box23072_12_gram41 : Tree 12 := .split 115 0x84ba74ba81ba82a7a1b471a4a164a354a273a253a8b1a5b154b140b1a6b0b4a0b490a164a354a07254b140b174614351a6b0b4a0b490a273a253a072a5b1a0b140b1b4a14385a164a354a273a253a5b154b1b4a14351a6b0b4906490a1b4a354a072a5b154b1a0b140b1b4a1b4904385a1b4a273a253a5b154b140b1b4a1435170517621b49084ba74baa1b471a4a354a5b154b140b1b4a174614351b4904385a16454b140b1b490649084ba74ba40b1b4a1a1b8a16476a2a8b1a8618461b490649084baa3b8a18786b1a861406161b06490b960b31061b5738586b185b1b7814061b05161b0 0 5 (192479374126124) box23072_12_gram42 box23072_12_gram43
private theorem box23072_12_gram41_checked : box23072_12_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram41_run box23072_12_gram41_left_eq box23072_12_gram41_right_eq box23072_12_gram42_checked box23072_12_gram43_checked

def box23072_12_gram39 : Tree 12 := .split 19 0xa164b4906490b460406161b06490b96060527120321061b565b27032b251b051325021505310 1 11 (98531849589884) box23072_12_gram40 box23072_12_gram41
private theorem box23072_12_gram39_checked : box23072_12_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram39_run box23072_12_gram39_left_eq box23072_12_gram39_right_eq box23072_12_gram40_checked box23072_12_gram41_checked

private def box23072_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram38_right.bind (run row23072Orientation.signs 20 0xa16484934351712065103210a19498b3703254b143b091b061b0b490b96061b5b351b05121505310))).map Grid.toRows)
private def box23072_12_gram44_run0 : Option (Grid 12) := box23072_12_gram44_run0Rows.map Grid.ofRows
private theorem box23072_12_gram44_run0_eq : (box23072_12_gram38_right.bind (run row23072Orientation.signs 20 0xa16484934351712065103210a19498b3703254b143b091b061b0b490b96061b5b351b05121505310)) = box23072_12_gram44_run0 := by decide +kernel

private theorem box23072_12_gram44_run : box23072_12_gram38_right.bind (run row23072Orientation.signs 20 0xa16484934351712065103210a19498b3703254b143b091b061b0b490b96061b5b351b05121505310) = box23072_12_gram44_run0 :=
  box23072_12_gram44_run0_eq

private def box23072_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram44_run0 0 0 1 11 (98531849589884) false).map Grid.toRows)
private def box23072_12_gram44_left : Option (Grid 12) := box23072_12_gram44_leftRows.map Grid.ofRows
private theorem box23072_12_gram44_left_eq : splitChild? row23072Orientation.signs box23072_12_gram44_run0 0 0 1 11 (98531849589884) false = box23072_12_gram44_left := by decide +kernel

private def box23072_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram44_run0 0 0 1 11 (98531849589884) true).map Grid.toRows)
private def box23072_12_gram44_right : Option (Grid 12) := box23072_12_gram44_rightRows.map Grid.ofRows
private theorem box23072_12_gram44_right_eq : splitChild? row23072Orientation.signs box23072_12_gram44_run0 0 0 1 11 (98531849589884) true = box23072_12_gram44_right := by decide +kernel

private def box23072_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram44_left.bind (run row23072Orientation.signs 32 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba84b140b1b4a1a1b88453a13254b1a8614351a3b0b460a3b8a164a2b386b154b1a0b1a86161b0b49084906490b960a3b8805386b185b140b1a861b351b251b051))).map Grid.toRows)
private def box23072_12_gram45_run0 : Option (Grid 12) := box23072_12_gram45_run0Rows.map Grid.ofRows
private theorem box23072_12_gram45_run0_eq : (box23072_12_gram44_left.bind (run row23072Orientation.signs 32 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba84b140b1b4a1a1b88453a13254b1a8614351a3b0b460a3b8a164a2b386b154b1a0b1a86161b0b49084906490b960a3b8805386b185b140b1a861b351b251b051)) = box23072_12_gram45_run0 := by decide +kernel

private def box23072_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram45_run0.bind (run row23072Orientation.signs 18 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba))).map Grid.toRows)
private def box23072_12_gram45_run32 : Option (Grid 12) := box23072_12_gram45_run32Rows.map Grid.ofRows
private theorem box23072_12_gram45_run32_eq : (box23072_12_gram45_run0.bind (run row23072Orientation.signs 18 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba)) = box23072_12_gram45_run32 := by decide +kernel

private theorem box23072_12_gram45_run : box23072_12_gram44_left.bind (run row23072Orientation.signs 50 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba84b140b1b4a1a1b88453a13254b1a8614351a3b0b460a3b8a164a2b386b154b1a0b1a86161b0b49084906490b960a3b8805386b185b140b1a861b351b251b051) = box23072_12_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 18 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba84b140b1b4a1a1b88453a13254b1a8614351a3b0b460a3b8a164a2b386b154b1a0b1a86161b0b49084906490b960a3b8805386b185b140b1a861b351b251b051 box23072_12_gram45_run0_eq (box23072_12_gram45_run32_eq)

def box23072_12_gram45 : Tree 12 := .close 50 0xb983984384b143814351984084ba81ba43b8a1b8a1b481b4a8b154b140b1b481b49084ba84b140b1b4a1a1b88453a13254b1a8614351a3b0b460a3b8a164a2b386b154b1a0b1a86161b0b49084906490b960a3b8805386b185b140b1a861b351b251b051
private theorem box23072_12_gram45_checked : box23072_12_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram45_run (by decide +kernel)

private def box23072_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram44_right.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b490a13240b1a3b0b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a2b3a0b3a3b8a96486b165b140b1a86161b0b490b960b46086b18671b351b251b051))).map Grid.toRows)
private def box23072_12_gram46_run0 : Option (Grid 12) := box23072_12_gram46_run0Rows.map Grid.ofRows
private theorem box23072_12_gram46_run0_eq : (box23072_12_gram44_right.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b490a13240b1a3b0b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a2b3a0b3a3b8a96486b165b140b1a86161b0b490b960b46086b18671b351b251b051)) = box23072_12_gram46_run0 := by decide +kernel

private def box23072_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram46_run0.bind (run row23072Orientation.signs 4 0xa16440b1b4a0b490))).map Grid.toRows)
private def box23072_12_gram46_run32 : Option (Grid 12) := box23072_12_gram46_run32Rows.map Grid.ofRows
private theorem box23072_12_gram46_run32_eq : (box23072_12_gram46_run0.bind (run row23072Orientation.signs 4 0xa16440b1b4a0b490)) = box23072_12_gram46_run32 := by decide +kernel

private theorem box23072_12_gram46_run : box23072_12_gram44_right.bind (run row23072Orientation.signs 36 0xa16440b1b4a0b490a13240b1a3b0b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a2b3a0b3a3b8a96486b165b140b1a86161b0b490b960b46086b18671b351b251b051) = box23072_12_gram46_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0xa16440b1b4a0b490a13240b1a3b0b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a2b3a0b3a3b8a96486b165b140b1a86161b0b490b960b46086b18671b351b251b051 box23072_12_gram46_run0_eq (box23072_12_gram46_run32_eq)

private def box23072_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram46_run32 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23072_12_gram46_left : Option (Grid 12) := box23072_12_gram46_leftRows.map Grid.ofRows
private theorem box23072_12_gram46_left_eq : splitChild? row23072Orientation.signs box23072_12_gram46_run32 0 0 0 5 (203220157994468) false = box23072_12_gram46_left := by decide +kernel

private def box23072_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram46_run32 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23072_12_gram46_right : Option (Grid 12) := box23072_12_gram46_rightRows.map Grid.ofRows
private theorem box23072_12_gram46_right_eq : splitChild? row23072Orientation.signs box23072_12_gram46_run32 0 0 0 5 (203220157994468) true = box23072_12_gram46_right := by decide +kernel

private def box23072_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram46_left.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3a2b3a0b38153a8b185b140b1b781a861a6b0a3b061b0b4a0b4906490b96071203210a3b8a0b3815380536052a1327032a2b1a0b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram47_run0 : Option (Grid 12) := box23072_12_gram47_run0Rows.map Grid.ofRows
private theorem box23072_12_gram47_run0_eq : (box23072_12_gram46_left.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3a2b3a0b38153a8b185b140b1b781a861a6b0a3b061b0b4a0b4906490b96071203210a3b8a0b3815380536052a1327032a2b1a0b1b351b251b051325021505310)) = box23072_12_gram47_run0 := by decide +kernel

private def box23072_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram47_run0.bind (run row23072Orientation.signs 21 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3))).map Grid.toRows)
private def box23072_12_gram47_run32 : Option (Grid 12) := box23072_12_gram47_run32Rows.map Grid.ofRows
private theorem box23072_12_gram47_run32_eq : (box23072_12_gram47_run0.bind (run row23072Orientation.signs 21 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3)) = box23072_12_gram47_run32 := by decide +kernel

private theorem box23072_12_gram47_run : box23072_12_gram46_left.bind (run row23072Orientation.signs 53 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3a2b3a0b38153a8b185b140b1b781a861a6b0a3b061b0b4a0b4906490b96071203210a3b8a0b3815380536052a1327032a2b1a0b1b351b251b051325021505310) = box23072_12_gram47_run32 :=
  run_from_eq row23072Orientation.signs 32 21 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3a2b3a0b38153a8b185b140b1b781a861a6b0a3b061b0b4a0b4906490b96071203210a3b8a0b3815380536052a1327032a2b1a0b1b351b251b051325021505310 box23072_12_gram47_run0_eq (box23072_12_gram47_run32_eq)

def box23072_12_gram47 : Tree 12 := .close 53 0x21a771b5a1b4b7a471a4a253a5b174b1b7a1b481a271b4a0b490849084ba74ba71baa1b8b7a8a16498b3a2b3a0b38153a8b185b140b1b781a861a6b0a3b061b0b4a0b4906490b96071203210a3b8a0b3815380536052a1327032a2b1a0b1b351b251b051325021505310
private theorem box23072_12_gram47_checked : box23072_12_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram47_run (by decide +kernel)

private def box23072_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram46_right.bind (run row23072Orientation.signs 32 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a38153a5b185b154b140b14351a3b091b0b4a0b490b960a940a3b8a1b843a5a5b3a0b38153a132a5b154b1a2b1a0b140b1a861b351b251b051b4a0b49021505310))).map Grid.toRows)
private def box23072_12_gram48_run0 : Option (Grid 12) := box23072_12_gram48_run0Rows.map Grid.ofRows
private theorem box23072_12_gram48_run0_eq : (box23072_12_gram46_right.bind (run row23072Orientation.signs 32 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a38153a5b185b154b140b14351a3b091b0b4a0b490b960a940a3b8a1b843a5a5b3a0b38153a132a5b154b1a2b1a0b140b1a861b351b251b051b4a0b49021505310)) = box23072_12_gram48_run0 := by decide +kernel

private def box23072_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram48_run0.bind (run row23072Orientation.signs 17 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a3))).map Grid.toRows)
private def box23072_12_gram48_run32 : Option (Grid 12) := box23072_12_gram48_run32Rows.map Grid.ofRows
private theorem box23072_12_gram48_run32_eq : (box23072_12_gram48_run0.bind (run row23072Orientation.signs 17 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a3)) = box23072_12_gram48_run32 := by decide +kernel

private theorem box23072_12_gram48_run : box23072_12_gram46_right.bind (run row23072Orientation.signs 49 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a38153a5b185b154b140b14351a3b091b0b4a0b490b960a940a3b8a1b843a5a5b3a0b38153a132a5b154b1a2b1a0b140b1a861b351b251b051b4a0b49021505310) = box23072_12_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a38153a5b185b154b140b14351a3b091b0b4a0b490b960a940a3b8a1b843a5a5b3a0b38153a132a5b154b1a2b1a0b140b1a861b351b251b051b4a0b49021505310 box23072_12_gram48_run0_eq (box23072_12_gram48_run32_eq)

def box23072_12_gram48 : Tree 12 := .close 49 0xb154b4a354a354b143a14351a341a531b4a0b49043baa1b8a194a354a9b3b9a354a38153a5b185b154b140b14351a3b091b0b4a0b490b960a940a3b8a1b843a5a5b3a0b38153a132a5b154b1a2b1a0b140b1a861b351b251b051b4a0b49021505310
private theorem box23072_12_gram48_checked : box23072_12_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram48_run (by decide +kernel)

def box23072_12_gram46 : Tree 12 := .split 36 0xa16440b1b4a0b490a13240b1a3b0b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a2b3a0b3a3b8a96486b165b140b1a86161b0b490b960b46086b18671b351b251b051 0 5 (203220157994468) box23072_12_gram47 box23072_12_gram48
private theorem box23072_12_gram46_checked : box23072_12_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram46_run box23072_12_gram46_left_eq box23072_12_gram46_right_eq box23072_12_gram47_checked box23072_12_gram48_checked

def box23072_12_gram44 : Tree 12 := .split 20 0xa16484934351712065103210a19498b3703254b143b091b061b0b490b96061b5b351b05121505310 1 11 (98531849589884) box23072_12_gram45 box23072_12_gram46
private theorem box23072_12_gram44_checked : box23072_12_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram44_run box23072_12_gram44_left_eq box23072_12_gram44_right_eq box23072_12_gram45_checked box23072_12_gram46_checked

def box23072_12_gram38 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box23072_12_gram39 box23072_12_gram44
theorem box23072_12_gram38_checked : box23072_12_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram38_run box23072_12_gram38_left_eq box23072_12_gram38_right_eq box23072_12_gram39_checked box23072_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
