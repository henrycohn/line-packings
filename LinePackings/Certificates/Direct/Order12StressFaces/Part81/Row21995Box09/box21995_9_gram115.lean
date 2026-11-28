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
private theorem box21995_9_gram115_run : box21995_9_gram114_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram114_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram114_left

private def box21995_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram114_left 0 0 1 11 (97705804151320) false).map Grid.toRows)
private def box21995_9_gram115_left : Option (Grid 12) := box21995_9_gram115_leftRows.map Grid.ofRows
private theorem box21995_9_gram115_left_eq : splitChild? row21995Orientation.signs box21995_9_gram114_left 0 0 1 11 (97705804151320) false = box21995_9_gram115_left := by decide +kernel

private def box21995_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram114_left 0 0 1 11 (97705804151320) true).map Grid.toRows)
private def box21995_9_gram115_right : Option (Grid 12) := box21995_9_gram115_rightRows.map Grid.ofRows
private theorem box21995_9_gram115_right_eq : splitChild? row21995Orientation.signs box21995_9_gram114_left 0 0 1 11 (97705804151320) true = box21995_9_gram115_right := by decide +kernel

private def box21995_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram115_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_9_gram116_run0 : Option (Grid 12) := box21995_9_gram116_run0Rows.map Grid.ofRows
private theorem box21995_9_gram116_run0_eq : (box21995_9_gram115_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_9_gram116_run0 := by decide +kernel

private theorem box21995_9_gram116_run : box21995_9_gram115_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_9_gram116_run0 :=
  box21995_9_gram116_run0_eq

private def box21995_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram116_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram116_left : Option (Grid 12) := box21995_9_gram116_leftRows.map Grid.ofRows
private theorem box21995_9_gram116_left_eq : splitChild? row21995Orientation.signs box21995_9_gram116_run0 0 0 0 5 (191362525401392) false = box21995_9_gram116_left := by decide +kernel

private def box21995_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram116_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram116_right : Option (Grid 12) := box21995_9_gram116_rightRows.map Grid.ofRows
private theorem box21995_9_gram116_right_eq : splitChild? row21995Orientation.signs box21995_9_gram116_run0 0 0 0 5 (191362525401392) true = box21995_9_gram116_right := by decide +kernel

private def box21995_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram116_left.bind (run row21995Orientation.signs 32 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164908361b2a6b091b0b690a187a087738598b380b390838253a8b270527532713270327120b3103210738598b382538053a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram117_run0 : Option (Grid 12) := box21995_9_gram117_run0Rows.map Grid.ofRows
private theorem box21995_9_gram117_run0_eq : (box21995_9_gram116_left.bind (run row21995Orientation.signs 32 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164908361b2a6b091b0b690a187a087738598b380b390838253a8b270527532713270327120b3103210738598b382538053a0b27032b351b251b051325021505310)) = box21995_9_gram117_run0 := by decide +kernel

private def box21995_9_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram117_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164))).map Grid.toRows)
private def box21995_9_gram117_run32 : Option (Grid 12) := box21995_9_gram117_run32Rows.map Grid.ofRows
private theorem box21995_9_gram117_run32_eq : (box21995_9_gram117_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164)) = box21995_9_gram117_run32 := by decide +kernel

private def box21995_9_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram117_run32.bind (run row21995Orientation.signs 30 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164))).map Grid.toRows)
private def box21995_9_gram117_run64 : Option (Grid 12) := box21995_9_gram117_run64Rows.map Grid.ofRows
private theorem box21995_9_gram117_run64_eq : (box21995_9_gram117_run32.bind (run row21995Orientation.signs 30 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164)) = box21995_9_gram117_run64 := by decide +kernel

private theorem box21995_9_gram117_run : box21995_9_gram116_left.bind (run row21995Orientation.signs 94 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164908361b2a6b091b0b690a187a087738598b380b390838253a8b270527532713270327120b3103210738598b382538053a0b27032b351b251b051325021505310) = box21995_9_gram117_run64 :=
  run_from_eq row21995Orientation.signs 32 62 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164908361b2a6b091b0b690a187a087738598b380b390838253a8b270527532713270327120b3103210738598b382538053a0b27032b351b251b051325021505310 box21995_9_gram117_run0_eq (run_from_eq row21995Orientation.signs 32 30 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164 box21995_9_gram117_run32_eq (box21995_9_gram117_run64_eq))

def box21995_9_gram117 : Tree 12 := .close 94 0x7462764276b142b1b781b471b4a074ba81ba71ba61a4a164a072a1328132a8b1a2b1a891b781a2718271b751a321a6b0b46071baa3b8a187a087a164a273a832b732753240b1a3b0a690b460a0877385a2b370527532a0b140b1a891a091b781b460a3b87385a164b7327532a6b0a087738570527532a891a091a164908361b2a6b091b0b690a187a087738598b380b390838253a8b270527532713270327120b3103210738598b382538053a0b27032b351b251b051325021505310
private theorem box21995_9_gram117_checked : box21995_9_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram117_run (by decide +kernel)

private def box21995_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram116_right.bind (run row21995Orientation.signs 32 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164908361b27532a1324091a6b091b0b6909460a3b898b3a2b3a0b39083a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram118_run0 : Option (Grid 12) := box21995_9_gram118_run0Rows.map Grid.ofRows
private theorem box21995_9_gram118_run0_eq : (box21995_9_gram116_right.bind (run row21995Orientation.signs 32 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164908361b27532a1324091a6b091b0b6909460a3b898b3a2b3a0b39083a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_9_gram118_run0 := by decide +kernel

private def box21995_9_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram118_run0.bind (run row21995Orientation.signs 30 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164))).map Grid.toRows)
private def box21995_9_gram118_run32 : Option (Grid 12) := box21995_9_gram118_run32Rows.map Grid.ofRows
private theorem box21995_9_gram118_run32_eq : (box21995_9_gram118_run0.bind (run row21995Orientation.signs 30 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164)) = box21995_9_gram118_run32 := by decide +kernel

private theorem box21995_9_gram118_run : box21995_9_gram116_right.bind (run row21995Orientation.signs 62 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164908361b27532a1324091a6b091b0b6909460a3b898b3a2b3a0b39083a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_9_gram118_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164908361b27532a1324091a6b091b0b6909460a3b898b3a2b3a0b39083a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_9_gram118_run0_eq (box21995_9_gram118_run32_eq)

def box21995_9_gram118 : Tree 12 := .close 62 0x219661a492a39283a253a132a5b1a2b1a271a3b0a69071baa3b8a1b882a7a287a8b1a2b1a0b1a891a164a690a094b732a0b1a091409194607385a164908361b27532a1324091a6b091b0b6909460a3b898b3a2b3a0b39083a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_9_gram118_checked : box21995_9_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram116_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram118_run (by decide +kernel)

def box21995_9_gram116 : Tree 12 := .split 1 0x85b1 0 5 (191362525401392) box21995_9_gram117 box21995_9_gram118
private theorem box21995_9_gram116_checked : box21995_9_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram115_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram116_run box21995_9_gram116_left_eq box21995_9_gram116_right_eq box21995_9_gram117_checked box21995_9_gram118_checked

private def box21995_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram115_right.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_9_gram119_run0 : Option (Grid 12) := box21995_9_gram119_run0Rows.map Grid.ofRows
private theorem box21995_9_gram119_run0_eq : (box21995_9_gram115_right.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_9_gram119_run0 := by decide +kernel

private theorem box21995_9_gram119_run : box21995_9_gram115_right.bind (run row21995Orientation.signs 1 0x85b1) = box21995_9_gram119_run0 :=
  box21995_9_gram119_run0_eq

private def box21995_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram119_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram119_left : Option (Grid 12) := box21995_9_gram119_leftRows.map Grid.ofRows
private theorem box21995_9_gram119_left_eq : splitChild? row21995Orientation.signs box21995_9_gram119_run0 0 0 0 5 (191362525401392) false = box21995_9_gram119_left := by decide +kernel

private def box21995_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram119_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram119_right : Option (Grid 12) := box21995_9_gram119_rightRows.map Grid.ofRows
private theorem box21995_9_gram119_right_eq : splitChild? row21995Orientation.signs box21995_9_gram119_run0 0 0 0 5 (191362525401392) true = box21995_9_gram119_right := by decide +kernel

private def box21995_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram119_left.bind (run row21995Orientation.signs 19 0x7385705275327132b69073859083753270323210738598b382538053b351b051325021505310))).map Grid.toRows)
private def box21995_9_gram120_run0 : Option (Grid 12) := box21995_9_gram120_run0Rows.map Grid.ofRows
private theorem box21995_9_gram120_run0_eq : (box21995_9_gram119_left.bind (run row21995Orientation.signs 19 0x7385705275327132b69073859083753270323210738598b382538053b351b051325021505310)) = box21995_9_gram120_run0 := by decide +kernel

private theorem box21995_9_gram120_run : box21995_9_gram119_left.bind (run row21995Orientation.signs 19 0x7385705275327132b69073859083753270323210738598b382538053b351b051325021505310) = box21995_9_gram120_run0 :=
  box21995_9_gram120_run0_eq

private def box21995_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram120_run0 0 0 1 11 (100566896354759) false).map Grid.toRows)
private def box21995_9_gram120_left : Option (Grid 12) := box21995_9_gram120_leftRows.map Grid.ofRows
private theorem box21995_9_gram120_left_eq : splitChild? row21995Orientation.signs box21995_9_gram120_run0 0 0 1 11 (100566896354759) false = box21995_9_gram120_left := by decide +kernel

private def box21995_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram120_run0 0 0 1 11 (100566896354759) true).map Grid.toRows)
private def box21995_9_gram120_right : Option (Grid 12) := box21995_9_gram120_rightRows.map Grid.ofRows
private theorem box21995_9_gram120_right_eq : splitChild? row21995Orientation.signs box21995_9_gram120_run0 0 0 1 11 (100566896354759) true = box21995_9_gram120_right := by decide +kernel

private def box21995_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram120_left.bind (run row21995Orientation.signs 32 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b4609460813071baa087a1b57385a16498b3a5b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a3b8a087738598b380b38253a8b2a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram121_run0 : Option (Grid 12) := box21995_9_gram121_run0Rows.map Grid.ofRows
private theorem box21995_9_gram121_run0_eq : (box21995_9_gram120_left.bind (run row21995Orientation.signs 32 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b4609460813071baa087a1b57385a16498b3a5b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a3b8a087738598b380b38253a8b2a0b260b285b1b351b251b051)) = box21995_9_gram121_run0 := by decide +kernel

private def box21995_9_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram121_run0.bind (run row21995Orientation.signs 32 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b46094608130))).map Grid.toRows)
private def box21995_9_gram121_run32 : Option (Grid 12) := box21995_9_gram121_run32Rows.map Grid.ofRows
private theorem box21995_9_gram121_run32_eq : (box21995_9_gram121_run0.bind (run row21995Orientation.signs 32 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b46094608130)) = box21995_9_gram121_run32 := by decide +kernel

private def box21995_9_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram121_run32.bind (run row21995Orientation.signs 4 0xa18771a4a16461b2))).map Grid.toRows)
private def box21995_9_gram121_run64 : Option (Grid 12) := box21995_9_gram121_run64Rows.map Grid.ofRows
private theorem box21995_9_gram121_run64_eq : (box21995_9_gram121_run32.bind (run row21995Orientation.signs 4 0xa18771a4a16461b2)) = box21995_9_gram121_run64 := by decide +kernel

private theorem box21995_9_gram121_run : box21995_9_gram120_left.bind (run row21995Orientation.signs 68 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b4609460813071baa087a1b57385a16498b3a5b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a3b8a087738598b380b38253a8b2a0b260b285b1b351b251b051) = box21995_9_gram121_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b4609460813071baa087a1b57385a16498b3a5b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a3b8a087738598b380b38253a8b2a0b260b285b1b351b251b051 box21995_9_gram121_run0_eq (run_from_eq row21995Orientation.signs 32 4 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b46094608130 box21995_9_gram121_run32_eq (box21995_9_gram121_run64_eq))

def box21995_9_gram121 : Tree 12 := .close 68 0xa18771a4a16461b28132713274b1a891b7818271a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b1a0b1a891a0914091a6b091b0b690b4609460813071baa087a1b57385a16498b3a5b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a3b8a087738598b380b38253a8b2a0b260b285b1b351b251b051
private theorem box21995_9_gram121_checked : box21995_9_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram120_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram121_run (by decide +kernel)

private def box21995_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram120_right.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051b690b46071baa1b57385a16498b3a5b385b380b361b260b2b732753240b1a6b0b690b460b310a3b8a087738580b3a8b2a0b260b2753285b1b351b251b05191b0))).map Grid.toRows)
private def box21995_9_gram122_run0 : Option (Grid 12) := box21995_9_gram122_run0Rows.map Grid.ofRows
private theorem box21995_9_gram122_run0_eq : (box21995_9_gram120_right.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051b690b46071baa1b57385a16498b3a5b385b380b361b260b2b732753240b1a6b0b690b460b310a3b8a087738580b3a8b2a0b260b2753285b1b351b251b05191b0)) = box21995_9_gram122_run0 := by decide +kernel

private def box21995_9_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram122_run0.bind (run row21995Orientation.signs 25 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051))).map Grid.toRows)
private def box21995_9_gram122_run32 : Option (Grid 12) := box21995_9_gram122_run32Rows.map Grid.ofRows
private theorem box21995_9_gram122_run32_eq : (box21995_9_gram122_run0.bind (run row21995Orientation.signs 25 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051)) = box21995_9_gram122_run32 := by decide +kernel

private theorem box21995_9_gram122_run : box21995_9_gram120_right.bind (run row21995Orientation.signs 57 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051b690b46071baa1b57385a16498b3a5b385b380b361b260b2b732753240b1a6b0b690b460b310a3b8a087738580b3a8b2a0b260b2753285b1b351b251b05191b0) = box21995_9_gram122_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051b690b46071baa1b57385a16498b3a5b385b380b361b260b2b732753240b1a6b0b690b460b310a3b8a087738580b3a8b2a0b260b2753285b1b351b251b05191b0 box21995_9_gram122_run0_eq (box21995_9_gram122_run32_eq)

def box21995_9_gram122 : Tree 12 := .close 57 0xb06460727642704242b140b1b4717451b74176b0b4a0b690b46074ba71baa087908360b2b732713254b140b1a891b7817051b690b46071baa1b57385a16498b3a5b385b380b361b260b2b732753240b1a6b0b690b460b310a3b8a087738580b3a8b2a0b260b2753285b1b351b251b05191b0
private theorem box21995_9_gram122_checked : box21995_9_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram120_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram122_run (by decide +kernel)

def box21995_9_gram120 : Tree 12 := .split 19 0x7385705275327132b69073859083753270323210738598b382538053b351b051325021505310 1 11 (100566896354759) box21995_9_gram121 box21995_9_gram122
private theorem box21995_9_gram120_checked : box21995_9_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram120_run box21995_9_gram120_left_eq box21995_9_gram120_right_eq box21995_9_gram121_checked box21995_9_gram122_checked

private def box21995_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram119_right.bind (run row21995Orientation.signs 18 0xb690a3b89083a8b2703271203210738598b3825380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram123_run0 : Option (Grid 12) := box21995_9_gram123_run0Rows.map Grid.ofRows
private theorem box21995_9_gram123_run0_eq : (box21995_9_gram119_right.bind (run row21995Orientation.signs 18 0xb690a3b89083a8b2703271203210738598b3825380537032b351b251b051325021505310)) = box21995_9_gram123_run0 := by decide +kernel

private theorem box21995_9_gram123_run : box21995_9_gram119_right.bind (run row21995Orientation.signs 18 0xb690a3b89083a8b2703271203210738598b3825380537032b351b251b051325021505310) = box21995_9_gram123_run0 :=
  box21995_9_gram123_run0_eq

private def box21995_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram123_run0 0 0 1 11 (100566896354759) false).map Grid.toRows)
private def box21995_9_gram123_left : Option (Grid 12) := box21995_9_gram123_leftRows.map Grid.ofRows
private theorem box21995_9_gram123_left_eq : splitChild? row21995Orientation.signs box21995_9_gram123_run0 0 0 1 11 (100566896354759) false = box21995_9_gram123_left := by decide +kernel

private def box21995_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram123_run0 0 0 1 11 (100566896354759) true).map Grid.toRows)
private def box21995_9_gram123_right : Option (Grid 12) := box21995_9_gram123_rightRows.map Grid.ofRows
private theorem box21995_9_gram123_right_eq : splitChild? row21995Orientation.signs box21995_9_gram123_run0 0 0 1 11 (100566896354759) true = box21995_9_gram123_right := by decide +kernel

private def box21995_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram123_left.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a0914091a6b091b0b6909460a3b8a16498b3a0b39083a8b240b1a6b0b460b720b310a3b8a1b598b3a5b382b3a0b3a8b261b2a0b260b2b73240b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram124_run0 : Option (Grid 12) := box21995_9_gram124_run0Rows.map Grid.ofRows
private theorem box21995_9_gram124_run0_eq : (box21995_9_gram123_left.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a0914091a6b091b0b6909460a3b8a16498b3a0b39083a8b240b1a6b0b460b720b310a3b8a1b598b3a5b382b3a0b3a8b261b2a0b260b2b73240b1b351b251b051b460)) = box21995_9_gram124_run0 := by decide +kernel

private def box21995_9_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram124_run0.bind (run row21995Orientation.signs 20 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a091))).map Grid.toRows)
private def box21995_9_gram124_run32 : Option (Grid 12) := box21995_9_gram124_run32Rows.map Grid.ofRows
private theorem box21995_9_gram124_run32_eq : (box21995_9_gram124_run0.bind (run row21995Orientation.signs 20 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a091)) = box21995_9_gram124_run32 := by decide +kernel

private theorem box21995_9_gram124_run : box21995_9_gram123_left.bind (run row21995Orientation.signs 52 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a0914091a6b091b0b6909460a3b8a16498b3a0b39083a8b240b1a6b0b460b720b310a3b8a1b598b3a5b382b3a0b3a8b261b2a0b260b2b73240b1b351b251b051b460) = box21995_9_gram124_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a0914091a6b091b0b6909460a3b8a16498b3a0b39083a8b240b1a6b0b460b720b310a3b8a1b598b3a5b382b3a0b3a8b261b2a0b260b2b73240b1b351b251b051b460 box21995_9_gram124_run0_eq (box21995_9_gram124_run32_eq)

def box21995_9_gram124 : Tree 12 := .close 52 0x219661a492a39283a132a2b1a2718271a6b0a3b0a1b071baa3b8a194a094a164a2b3a0b3a891a0914091a6b091b0b6909460a3b8a16498b3a0b39083a8b240b1a6b0b460b720b310a3b8a1b598b3a5b382b3a0b3a8b261b2a0b260b2b73240b1b351b251b051b460
private theorem box21995_9_gram124_checked : box21995_9_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram123_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram124_run (by decide +kernel)

private def box21995_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram123_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781a6b091b0b690946071baa16498b3a2b3a0b380b3908361b260b2b73240b1a6b0b690b460b310a1b5738598b3a5b3a0b3a0b260b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram125_run0 : Option (Grid 12) := box21995_9_gram125_run0Rows.map Grid.ofRows
private theorem box21995_9_gram125_run0_eq : (box21995_9_gram123_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781a6b091b0b690946071baa16498b3a2b3a0b380b3908361b260b2b73240b1a6b0b690b460b310a1b5738598b3a5b3a0b3a0b260b285b140b1b351b251b051b460)) = box21995_9_gram125_run0 := by decide +kernel

private def box21995_9_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram125_run0.bind (run row21995Orientation.signs 17 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781))).map Grid.toRows)
private def box21995_9_gram125_run32 : Option (Grid 12) := box21995_9_gram125_run32Rows.map Grid.ofRows
private theorem box21995_9_gram125_run32_eq : (box21995_9_gram125_run0.bind (run row21995Orientation.signs 17 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781)) = box21995_9_gram125_run32 := by decide +kernel

private theorem box21995_9_gram125_run : box21995_9_gram123_right.bind (run row21995Orientation.signs 49 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781a6b091b0b690946071baa16498b3a2b3a0b380b3908361b260b2b73240b1a6b0b690b460b310a1b5738598b3a5b3a0b3a0b260b285b140b1b351b251b051b460) = box21995_9_gram125_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781a6b091b0b690946071baa16498b3a2b3a0b380b3908361b260b2b73240b1a6b0b690b460b310a1b5738598b3a5b3a0b3a0b260b285b140b1b351b251b051b460 box21995_9_gram125_run0_eq (box21995_9_gram125_run32_eq)

def box21995_9_gram125 : Tree 12 := .close 49 0xb0a4a072a2b140b1a271a1b0b4a0b46071baa187a087a194a164a891a0914091b781a6b091b0b690946071baa16498b3a2b3a0b380b3908361b260b2b73240b1a6b0b690b460b310a1b5738598b3a5b3a0b3a0b260b285b140b1b351b251b051b460
private theorem box21995_9_gram125_checked : box21995_9_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram123_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram125_run (by decide +kernel)

def box21995_9_gram123 : Tree 12 := .split 18 0xb690a3b89083a8b2703271203210738598b3825380537032b351b251b051325021505310 1 11 (100566896354759) box21995_9_gram124 box21995_9_gram125
private theorem box21995_9_gram123_checked : box21995_9_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram123_run box21995_9_gram123_left_eq box21995_9_gram123_right_eq box21995_9_gram124_checked box21995_9_gram125_checked

def box21995_9_gram119 : Tree 12 := .split 1 0x85b1 0 5 (191362525401392) box21995_9_gram120 box21995_9_gram123
private theorem box21995_9_gram119_checked : box21995_9_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram119_run box21995_9_gram119_left_eq box21995_9_gram119_right_eq box21995_9_gram120_checked box21995_9_gram123_checked

def box21995_9_gram115 : Tree 12 := .split 0 0x0 1 11 (97705804151320) box21995_9_gram116 box21995_9_gram119
theorem box21995_9_gram115_checked : box21995_9_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram115_run box21995_9_gram115_left_eq box21995_9_gram115_right_eq box21995_9_gram116_checked box21995_9_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
