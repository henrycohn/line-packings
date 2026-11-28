module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram132_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_10_gram148_run0 : Option (Grid 12) := box21995_10_gram148_run0Rows.map Grid.ofRows
private theorem box21995_10_gram148_run0_eq : (box21995_10_gram132_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_10_gram148_run0 := by decide +kernel

private theorem box21995_10_gram148_run : box21995_10_gram132_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_10_gram148_run0 :=
  box21995_10_gram148_run0_eq

private def box21995_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram148_run0 0 0 1 11 (97985283427431) false).map Grid.toRows)
private def box21995_10_gram148_left : Option (Grid 12) := box21995_10_gram148_leftRows.map Grid.ofRows
private theorem box21995_10_gram148_left_eq : splitChild? row21995Orientation.signs box21995_10_gram148_run0 0 0 1 11 (97985283427431) false = box21995_10_gram148_left := by decide +kernel

private def box21995_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram148_run0 0 0 1 11 (97985283427431) true).map Grid.toRows)
private def box21995_10_gram148_right : Option (Grid 12) := box21995_10_gram148_rightRows.map Grid.ofRows
private theorem box21995_10_gram148_right_eq : splitChild? row21995Orientation.signs box21995_10_gram148_run0 0 0 1 11 (97985283427431) true = box21995_10_gram148_right := by decide +kernel

private def box21995_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram148_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_10_gram149_run0 : Option (Grid 12) := box21995_10_gram149_run0Rows.map Grid.ofRows
private theorem box21995_10_gram149_run0_eq : (box21995_10_gram148_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_10_gram149_run0 := by decide +kernel

private theorem box21995_10_gram149_run : box21995_10_gram148_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_10_gram149_run0 :=
  box21995_10_gram149_run0_eq

private def box21995_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram149_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram149_left : Option (Grid 12) := box21995_10_gram149_leftRows.map Grid.ofRows
private theorem box21995_10_gram149_left_eq : splitChild? row21995Orientation.signs box21995_10_gram149_run0 0 0 0 5 (202479848235281) false = box21995_10_gram149_left := by decide +kernel

private def box21995_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram149_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram149_right : Option (Grid 12) := box21995_10_gram149_rightRows.map Grid.ofRows
private theorem box21995_10_gram149_right_eq : splitChild? row21995Orientation.signs box21995_10_gram149_run0 0 0 0 5 (202479848235281) true = box21995_10_gram149_right := by decide +kernel

private def box21995_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram149_left.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153a13285b14091a6b091b061b0b6909460a3b898b3a2b3a0b390838153703285b17120b3103210a3b898b38053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram150_run0 : Option (Grid 12) := box21995_10_gram150_run0Rows.map Grid.ofRows
private theorem box21995_10_gram150_run0_eq : (box21995_10_gram149_left.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153a13285b14091a6b091b061b0b6909460a3b898b3a2b3a0b390838153703285b17120b3103210a3b898b38053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_10_gram150_run0 := by decide +kernel

private def box21995_10_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram150_run0.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153))).map Grid.toRows)
private def box21995_10_gram150_run32 : Option (Grid 12) := box21995_10_gram150_run32Rows.map Grid.ofRows
private theorem box21995_10_gram150_run32_eq : (box21995_10_gram150_run0.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153)) = box21995_10_gram150_run32 := by decide +kernel

private def box21995_10_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram150_run32.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0))).map Grid.toRows)
private def box21995_10_gram150_run64 : Option (Grid 12) := box21995_10_gram150_run64Rows.map Grid.ofRows
private theorem box21995_10_gram150_run64_eq : (box21995_10_gram150_run32.bind (run row21995Orientation.signs 32 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0)) = box21995_10_gram150_run64 := by decide +kernel

private def box21995_10_gram150_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram150_run64.bind (run row21995Orientation.signs 16 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1))).map Grid.toRows)
private def box21995_10_gram150_run96 : Option (Grid 12) := box21995_10_gram150_run96Rows.map Grid.ofRows
private theorem box21995_10_gram150_run96_eq : (box21995_10_gram150_run64.bind (run row21995Orientation.signs 16 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1)) = box21995_10_gram150_run96 := by decide +kernel

private theorem box21995_10_gram150_run : box21995_10_gram149_left.bind (run row21995Orientation.signs 112 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153a13285b14091a6b091b061b0b6909460a3b898b3a2b3a0b390838153703285b17120b3103210a3b898b38053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_10_gram150_run96 :=
  run_from_eq row21995Orientation.signs 32 80 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153a13285b14091a6b091b061b0b6909460a3b898b3a2b3a0b390838153703285b17120b3103210a3b898b38053a8b2a3b2a0b27032b351b251b051325021505310 box21995_10_gram150_run0_eq (run_from_eq row21995Orientation.signs 32 48 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153 box21995_10_gram150_run32_eq (run_from_eq row21995Orientation.signs 32 16 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0 box21995_10_gram150_run64_eq (box21995_10_gram150_run96_eq)))

def box21995_10_gram150 : Tree 12 := .close 112 0xb2a1a271b261712071baa1b8b7a8219661a4a16492a391a392838153a8b185b1b781a351a9b0a69081baa3b8a1b882a7a587a164a2b3a0b3a253a8b1a5b1a0b1a891a321a690a3b8a094a164a2b3a0b38153a832a13285b140b1a9b0a3b0b4a0a690b4609460a3b8a094a0b38153a8b2a0b1a09140919460a1644091a6b09460a09140919460a164825385b14091a6b0a09191b061b0b6909460a16490838153a13285b14091a6b091b061b0b6909460a3b898b3a2b3a0b390838153703285b17120b3103210a3b898b38053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_10_gram150_checked : box21995_10_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram150_run (by decide +kernel)

private def box21995_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram149_right.bind (run row21995Orientation.signs 32 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa164815385b140b18491a6b091b061b0b4a0b690b49084909460a1b5a5b3a0b384939083815343b0b4909460a3b898b380b390838053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram151_run0 : Option (Grid 12) := box21995_10_gram151_run0Rows.map Grid.ofRows
private theorem box21995_10_gram151_run0_eq : (box21995_10_gram149_right.bind (run row21995Orientation.signs 32 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa164815385b140b18491a6b091b061b0b4a0b690b49084909460a1b5a5b3a0b384939083815343b0b4909460a3b898b380b390838053a8b2a0b2b351b251b05121505310)) = box21995_10_gram151_run0 := by decide +kernel

private def box21995_10_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram151_run0.bind (run row21995Orientation.signs 17 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa1648153))).map Grid.toRows)
private def box21995_10_gram151_run32 : Option (Grid 12) := box21995_10_gram151_run32Rows.map Grid.ofRows
private theorem box21995_10_gram151_run32_eq : (box21995_10_gram151_run0.bind (run row21995Orientation.signs 17 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa1648153)) = box21995_10_gram151_run32 := by decide +kernel

private theorem box21995_10_gram151_run : box21995_10_gram149_right.bind (run row21995Orientation.signs 49 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa164815385b140b18491a6b091b061b0b4a0b690b49084909460a1b5a5b3a0b384939083815343b0b4909460a3b898b380b390838053a8b2a0b2b351b251b05121505310) = box21995_10_gram151_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa164815385b140b18491a6b091b061b0b4a0b690b49084909460a1b5a5b3a0b384939083815343b0b4909460a3b898b380b390838053a8b2a0b2b351b251b05121505310 box21995_10_gram151_run0_eq (box21995_10_gram151_run32_eq)

def box21995_10_gram151 : Tree 12 := .close 49 0x803181baa1b8a194a8548153a5b185b184b154b194b0b4a0b490946084baa164815385b140b18491a6b091b061b0b4a0b690b49084909460a1b5a5b3a0b384939083815343b0b4909460a3b898b380b390838053a8b2a0b2b351b251b05121505310
private theorem box21995_10_gram151_checked : box21995_10_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram149_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram151_run (by decide +kernel)

def box21995_10_gram149 : Tree 12 := .split 2 0x98b3b351 0 5 (202479848235281) box21995_10_gram150 box21995_10_gram151
private theorem box21995_10_gram149_checked : box21995_10_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram149_run box21995_10_gram149_left_eq box21995_10_gram149_right_eq box21995_10_gram150_checked box21995_10_gram151_checked

private def box21995_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram148_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_10_gram152_run0 : Option (Grid 12) := box21995_10_gram152_run0Rows.map Grid.ofRows
private theorem box21995_10_gram152_run0_eq : (box21995_10_gram148_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_10_gram152_run0 := by decide +kernel

private theorem box21995_10_gram152_run : box21995_10_gram148_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_10_gram152_run0 :=
  box21995_10_gram152_run0_eq

private def box21995_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram152_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram152_left : Option (Grid 12) := box21995_10_gram152_leftRows.map Grid.ofRows
private theorem box21995_10_gram152_left_eq : splitChild? row21995Orientation.signs box21995_10_gram152_run0 0 0 0 5 (202479848235281) false = box21995_10_gram152_left := by decide +kernel

private def box21995_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram152_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram152_right : Option (Grid 12) := box21995_10_gram152_rightRows.map Grid.ofRows
private theorem box21995_10_gram152_right_eq : splitChild? row21995Orientation.signs box21995_10_gram152_run0 0 0 0 5 (202479848235281) true = box21995_10_gram152_right := by decide +kernel

private def box21995_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram152_left.bind (run row21995Orientation.signs 29 0x40b1b46040b1b460815385b140b1b460815385b1b69090838153753285b171203210a3b8738598b38053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram153_run0 : Option (Grid 12) := box21995_10_gram153_run0Rows.map Grid.ofRows
private theorem box21995_10_gram153_run0_eq : (box21995_10_gram152_left.bind (run row21995Orientation.signs 29 0x40b1b46040b1b460815385b140b1b460815385b1b69090838153753285b171203210a3b8738598b38053a8b27032b351b251b051325021505310)) = box21995_10_gram153_run0 := by decide +kernel

private theorem box21995_10_gram153_run : box21995_10_gram152_left.bind (run row21995Orientation.signs 29 0x40b1b46040b1b460815385b140b1b460815385b1b69090838153753285b171203210a3b8738598b38053a8b27032b351b251b051325021505310) = box21995_10_gram153_run0 :=
  box21995_10_gram153_run0_eq

private def box21995_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram153_run0 0 0 1 11 (100815266679861) false).map Grid.toRows)
private def box21995_10_gram153_left : Option (Grid 12) := box21995_10_gram153_leftRows.map Grid.ofRows
private theorem box21995_10_gram153_left_eq : splitChild? row21995Orientation.signs box21995_10_gram153_run0 0 0 1 11 (100815266679861) false = box21995_10_gram153_left := by decide +kernel

private def box21995_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram153_run0 0 0 1 11 (100815266679861) true).map Grid.toRows)
private def box21995_10_gram153_right : Option (Grid 12) := box21995_10_gram153_rightRows.map Grid.ofRows
private theorem box21995_10_gram153_right_eq : splitChild? row21995Orientation.signs box21995_10_gram153_run0 0 0 1 11 (100815266679861) true = box21995_10_gram153_right := by decide +kernel

private def box21995_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram153_left.bind (run row21995Orientation.signs 32 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460a3b8a1b5a16498b3a5b3a0b390838153a8b2b762765285b140b1a6b0b690b460b310a3b898b3a0b382538153a8b265b261b2a0b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram154_run0 : Option (Grid 12) := box21995_10_gram154_run0Rows.map Grid.ofRows
private theorem box21995_10_gram154_run0_eq : (box21995_10_gram153_left.bind (run row21995Orientation.signs 32 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460a3b8a1b5a16498b3a5b3a0b390838153a8b2b762765285b140b1a6b0b690b460b310a3b898b3a0b382538153a8b265b261b2a0b285b140b1b351b251b051b460)) = box21995_10_gram154_run0 := by decide +kernel

private def box21995_10_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram154_run0.bind (run row21995Orientation.signs 30 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460))).map Grid.toRows)
private def box21995_10_gram154_run32 : Option (Grid 12) := box21995_10_gram154_run32Rows.map Grid.ofRows
private theorem box21995_10_gram154_run32_eq : (box21995_10_gram154_run0.bind (run row21995Orientation.signs 30 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460)) = box21995_10_gram154_run32 := by decide +kernel

private theorem box21995_10_gram154_run : box21995_10_gram153_left.bind (run row21995Orientation.signs 62 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460a3b8a1b5a16498b3a5b3a0b390838153a8b2b762765285b140b1a6b0b690b460b310a3b898b3a0b382538153a8b265b261b2a0b285b140b1b351b251b051b460) = box21995_10_gram154_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460a3b8a1b5a16498b3a5b3a0b390838153a8b2b762765285b140b1a6b0b690b460b310a3b898b3a0b382538153a8b265b261b2a0b285b140b1b351b251b051b460 box21995_10_gram154_run0_eq (box21995_10_gram154_run32_eq)

def box21995_10_gram154 : Tree 12 := .close 62 0xa352a271a531a231a32171baa3b8a1b8a16461b2a832b732a3b0b690a6907385a094a2b3a0b390838153a5b185b1a0b140b1a09191b0b4a0b4909460a3b8a1b5a16498b3a5b3a0b390838153a8b2b762765285b140b1a6b0b690b460b310a3b898b3a0b382538153a8b265b261b2a0b285b140b1b351b251b051b460
private theorem box21995_10_gram154_checked : box21995_10_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram153_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram154_run (by decide +kernel)

private def box21995_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram153_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153b732a0b140b1a091a3b8a1b57385a16498b3a5b3a8b261b260b285b1a6b091b0b690b4609460b720b310a3b8a0b382538153a0b260b285b140b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram155_run0 : Option (Grid 12) := box21995_10_gram155_run0Rows.map Grid.ofRows
private theorem box21995_10_gram155_run0_eq : (box21995_10_gram153_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153b732a0b140b1a091a3b8a1b57385a16498b3a5b3a8b261b260b285b1a6b091b0b690b4609460b720b310a3b8a0b382538153a0b260b285b140b1b351b251b051)) = box21995_10_gram155_run0 := by decide +kernel

private def box21995_10_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram155_run0.bind (run row21995Orientation.signs 25 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153))).map Grid.toRows)
private def box21995_10_gram155_run32 : Option (Grid 12) := box21995_10_gram155_run32Rows.map Grid.ofRows
private theorem box21995_10_gram155_run32_eq : (box21995_10_gram155_run0.bind (run row21995Orientation.signs 25 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153)) = box21995_10_gram155_run32 := by decide +kernel

private theorem box21995_10_gram155_run : box21995_10_gram153_right.bind (run row21995Orientation.signs 57 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153b732a0b140b1a091a3b8a1b57385a16498b3a5b3a8b261b260b285b1a6b091b0b690b4609460b720b310a3b8a0b382538153a0b260b285b140b1b351b251b051) = box21995_10_gram155_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153b732a0b140b1a091a3b8a1b57385a16498b3a5b3a8b261b260b285b1a6b091b0b690b4609460b720b310a3b8a0b382538153a0b260b285b140b1b351b251b051 box21995_10_gram155_run0_eq (box21995_10_gram155_run32_eq)

def box21995_10_gram155 : Tree 12 := .close 57 0xa072a0b1a271a23171baa3b8a1b8a18771a4a164a89361b274b1a3b0a1b0b4a0b690a690b46074baa094a2b3a0b390838153b732a0b140b1a091a3b8a1b57385a16498b3a5b3a8b261b260b285b1a6b091b0b690b4609460b720b310a3b8a0b382538153a0b260b285b140b1b351b251b051
private theorem box21995_10_gram155_checked : box21995_10_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram153_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram155_run (by decide +kernel)

def box21995_10_gram153 : Tree 12 := .split 29 0x40b1b46040b1b460815385b140b1b460815385b1b69090838153753285b171203210a3b8738598b38053a8b27032b351b251b051325021505310 1 11 (100815266679861) box21995_10_gram154 box21995_10_gram155
private theorem box21995_10_gram153_checked : box21995_10_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram152_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram153_run box21995_10_gram153_left_eq box21995_10_gram153_right_eq box21995_10_gram154_checked box21995_10_gram155_checked

private def box21995_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram152_right.bind (run row21995Orientation.signs 32 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0b4609460a164409191b061b0b690a6909460a1b5a5b3a2b3a0b3908382538153b7207120a3b898b385b380b38053a8b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram156_run0 : Option (Grid 12) := box21995_10_gram156_run0Rows.map Grid.ofRows
private theorem box21995_10_gram156_run0_eq : (box21995_10_gram152_right.bind (run row21995Orientation.signs 32 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0b4609460a164409191b061b0b690a6909460a1b5a5b3a2b3a0b3908382538153b7207120a3b898b385b380b38053a8b2a0b27032b351b251b051325021505310)) = box21995_10_gram156_run0 := by decide +kernel

private def box21995_10_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram156_run0.bind (run row21995Orientation.signs 26 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0))).map Grid.toRows)
private def box21995_10_gram156_run32 : Option (Grid 12) := box21995_10_gram156_run32Rows.map Grid.ofRows
private theorem box21995_10_gram156_run32_eq : (box21995_10_gram156_run0.bind (run row21995Orientation.signs 26 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0)) = box21995_10_gram156_run32 := by decide +kernel

private theorem box21995_10_gram156_run : box21995_10_gram152_right.bind (run row21995Orientation.signs 58 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0b4609460a164409191b061b0b690a6909460a1b5a5b3a2b3a0b3908382538153b7207120a3b898b385b380b38053a8b2a0b27032b351b251b051325021505310) = box21995_10_gram156_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0b4609460a164409191b061b0b690a6909460a1b5a5b3a2b3a0b3908382538153b7207120a3b898b385b380b38053a8b2a0b27032b351b251b051325021505310 box21995_10_gram156_run0_eq (box21995_10_gram156_run32_eq)

def box21995_10_gram156 : Tree 12 := .close 58 0xa53232a1a271a531a23171baa3b8a1b8a194a1648153a83285b1b781a3b094a0a6909460a0948153a5b185b1a0b140b1a091b4a0b4609460a164409191b061b0b690a6909460a1b5a5b3a2b3a0b3908382538153b7207120a3b898b385b380b38053a8b2a0b27032b351b251b051325021505310
private theorem box21995_10_gram156_checked : box21995_10_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram152_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram156_run (by decide +kernel)

def box21995_10_gram152 : Tree 12 := .split 1 0x7385 0 5 (202479848235281) box21995_10_gram153 box21995_10_gram156
private theorem box21995_10_gram152_checked : box21995_10_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram148_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram152_run box21995_10_gram152_left_eq box21995_10_gram152_right_eq box21995_10_gram153_checked box21995_10_gram156_checked

def box21995_10_gram148 : Tree 12 := .split 1 0x5310 1 11 (97985283427431) box21995_10_gram149 box21995_10_gram152
theorem box21995_10_gram148_checked : box21995_10_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram132_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram148_run box21995_10_gram148_left_eq box21995_10_gram148_right_eq box21995_10_gram149_checked box21995_10_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
