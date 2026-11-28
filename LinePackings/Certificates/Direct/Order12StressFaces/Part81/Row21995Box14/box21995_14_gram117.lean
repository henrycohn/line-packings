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
private theorem box21995_14_gram117_run : box21995_14_gram103_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram103_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram103_right

private def box21995_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_right 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram117_left : Option (Grid 12) := box21995_14_gram117_leftRows.map Grid.ofRows
private theorem box21995_14_gram117_left_eq : splitChild? row21995Orientation.signs box21995_14_gram103_right 0 0 0 5 (182474960625252) false = box21995_14_gram117_left := by decide +kernel

private def box21995_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_right 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram117_right : Option (Grid 12) := box21995_14_gram117_rightRows.map Grid.ofRows
private theorem box21995_14_gram117_right_eq : splitChild? row21995Orientation.signs box21995_14_gram103_right 0 0 0 5 (182474960625252) true = box21995_14_gram117_right := by decide +kernel

private def box21995_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram117_left.bind (run row21995Orientation.signs 13 0x7052753271327032b7207120321073857032b051325021505310))).map Grid.toRows)
private def box21995_14_gram118_run0 : Option (Grid 12) := box21995_14_gram118_run0Rows.map Grid.ofRows
private theorem box21995_14_gram118_run0_eq : (box21995_14_gram117_left.bind (run row21995Orientation.signs 13 0x7052753271327032b7207120321073857032b051325021505310)) = box21995_14_gram118_run0 := by decide +kernel

private theorem box21995_14_gram118_run : box21995_14_gram117_left.bind (run row21995Orientation.signs 13 0x7052753271327032b7207120321073857032b051325021505310) = box21995_14_gram118_run0 :=
  box21995_14_gram118_run0_eq

private def box21995_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram118_run0 0 0 1 11 (90951561268147) false).map Grid.toRows)
private def box21995_14_gram118_left : Option (Grid 12) := box21995_14_gram118_leftRows.map Grid.ofRows
private theorem box21995_14_gram118_left_eq : splitChild? row21995Orientation.signs box21995_14_gram118_run0 0 0 1 11 (90951561268147) false = box21995_14_gram118_left := by decide +kernel

private def box21995_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram118_run0 0 0 1 11 (90951561268147) true).map Grid.toRows)
private def box21995_14_gram118_right : Option (Grid 12) := box21995_14_gram118_rightRows.map Grid.ofRows
private theorem box21995_14_gram118_right_eq : splitChild? row21995Orientation.signs box21995_14_gram118_run0 0 0 1 11 (90951561268147) true = box21995_14_gram118_right := by decide +kernel

private def box21995_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram118_left.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a0877385a164908361b27052753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b7327532b310a8b7738598b382538053a0b285b1b781b351b251b051))).map Grid.toRows)
private def box21995_14_gram119_run0 : Option (Grid 12) := box21995_14_gram119_run0Rows.map Grid.ofRows
private theorem box21995_14_gram119_run0_eq : (box21995_14_gram118_left.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a0877385a164908361b27052753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b7327532b310a8b7738598b382538053a0b285b1b781b351b251b051)) = box21995_14_gram119_run0 := by decide +kernel

private def box21995_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram119_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a087))).map Grid.toRows)
private def box21995_14_gram119_run32 : Option (Grid 12) := box21995_14_gram119_run32Rows.map Grid.ofRows
private theorem box21995_14_gram119_run32_eq : (box21995_14_gram119_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a087)) = box21995_14_gram119_run32 := by decide +kernel

private def box21995_14_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram119_run32.bind (run row21995Orientation.signs 21 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1))).map Grid.toRows)
private def box21995_14_gram119_run64 : Option (Grid 12) := box21995_14_gram119_run64Rows.map Grid.ofRows
private theorem box21995_14_gram119_run64_eq : (box21995_14_gram119_run32.bind (run row21995Orientation.signs 21 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1)) = box21995_14_gram119_run64 := by decide +kernel

private theorem box21995_14_gram119_run : box21995_14_gram118_left.bind (run row21995Orientation.signs 85 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a0877385a164908361b27052753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b7327532b310a8b7738598b382538053a0b285b1b781b351b251b051) = box21995_14_gram119_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a0877385a164908361b27052753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b7327532b310a8b7738598b382538053a0b285b1b781b351b251b051 box21995_14_gram119_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a087 box21995_14_gram119_run32_eq (box21995_14_gram119_run64_eq))

private def box21995_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram119_run64 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram119_left : Option (Grid 12) := box21995_14_gram119_leftRows.map Grid.ofRows
private theorem box21995_14_gram119_left_eq : splitChild? row21995Orientation.signs box21995_14_gram119_run64 0 0 0 5 (179789514513526) false = box21995_14_gram119_left := by decide +kernel

private def box21995_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram119_run64 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram119_right : Option (Grid 12) := box21995_14_gram119_rightRows.map Grid.ofRows
private theorem box21995_14_gram119_right_eq : splitChild? row21995Orientation.signs box21995_14_gram119_run64 0 0 0 5 (179789514513526) true = box21995_14_gram119_right := by decide +kernel

private def box21995_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram119_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa16461b2b721a6b0b690712071baa1b8a087a16480b390838153805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram120_run0 : Option (Grid 12) := box21995_14_gram120_run0Rows.map Grid.ofRows
private theorem box21995_14_gram120_run0_eq : (box21995_14_gram119_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa16461b2b721a6b0b690712071baa1b8a087a16480b390838153805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310)) = box21995_14_gram120_run0 := by decide +kernel

private theorem box21995_14_gram120_run : box21995_14_gram119_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa16461b2b721a6b0b690712071baa1b8a087a16480b390838153805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310) = box21995_14_gram120_run0 :=
  box21995_14_gram120_run0_eq

def box21995_14_gram120 : Tree 12 := .close 32 0x705275b1b7a171baa16461b2b721a6b0b690712071baa1b8a087a16480b390838153805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310
private theorem box21995_14_gram120_checked : box21995_14_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram120_run (by decide +kernel)

private def box21995_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram119_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b72171baa16461b2a132a2b1b721a321a6b0b6907120321071baa3b8a287a087a16482b380b39083805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram121_run0 : Option (Grid 12) := box21995_14_gram121_run0Rows.map Grid.ofRows
private theorem box21995_14_gram121_run0_eq : (box21995_14_gram119_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b72171baa16461b2a132a2b1b721a321a6b0b6907120321071baa3b8a287a087a16482b380b39083805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310)) = box21995_14_gram121_run0 := by decide +kernel

private def box21995_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram121_run0.bind (run row21995Orientation.signs 5 0xa7b1b7a1b72171baa164))).map Grid.toRows)
private def box21995_14_gram121_run32 : Option (Grid 12) := box21995_14_gram121_run32Rows.map Grid.ofRows
private theorem box21995_14_gram121_run32_eq : (box21995_14_gram121_run0.bind (run row21995Orientation.signs 5 0xa7b1b7a1b72171baa164)) = box21995_14_gram121_run32 := by decide +kernel

private theorem box21995_14_gram121_run : box21995_14_gram119_right.bind (run row21995Orientation.signs 37 0xa7b1b7a1b72171baa16461b2a132a2b1b721a321a6b0b6907120321071baa3b8a287a087a16482b380b39083805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310) = box21995_14_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa7b1b7a1b72171baa16461b2a132a2b1b721a321a6b0b6907120321071baa3b8a287a087a16482b380b39083805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310 box21995_14_gram121_run0_eq (box21995_14_gram121_run32_eq)

def box21995_14_gram121 : Tree 12 := .close 37 0xa7b1b7a1b72171baa16461b2a132a2b1b721a321a6b0b6907120321071baa3b8a287a087a16482b380b39083805361b260b27052b7327532a8b1a0b1b351b251b051a6b0325021505310
private theorem box21995_14_gram121_checked : box21995_14_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram121_run (by decide +kernel)

def box21995_14_gram119 : Tree 12 := .split 85 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b0a0877385a164a8327532a2b1a0b1a6b0a3b0a1b8a187a0877385a164a8327532a0b1a6b0a3b07385a164a2b3a0b1a6b0a087a1647532a0b1a6b0a3b8a8b7a16461b2b732a0b1a6b0b690a0877385a164908361b27052753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b7327532b310a8b7738598b382538053a0b285b1b781b351b251b051 0 5 (179789514513526) box21995_14_gram120 box21995_14_gram121
private theorem box21995_14_gram119_checked : box21995_14_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram119_run box21995_14_gram119_left_eq box21995_14_gram119_right_eq box21995_14_gram120_checked box21995_14_gram121_checked

private def box21995_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram118_right.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b073857532a0b17385a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b27052753285b18130a187738598b382b380b3b310a8b782538053a0b2b781b251b051))).map Grid.toRows)
private def box21995_14_gram122_run0 : Option (Grid 12) := box21995_14_gram122_run0Rows.map Grid.ofRows
private theorem box21995_14_gram122_run0_eq : (box21995_14_gram118_right.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b073857532a0b17385a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b27052753285b18130a187738598b382b380b3b310a8b782538053a0b2b781b251b051)) = box21995_14_gram122_run0 := by decide +kernel

private def box21995_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram122_run0.bind (run row21995Orientation.signs 29 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b07385))).map Grid.toRows)
private def box21995_14_gram122_run32 : Option (Grid 12) := box21995_14_gram122_run32Rows.map Grid.ofRows
private theorem box21995_14_gram122_run32_eq : (box21995_14_gram122_run0.bind (run row21995Orientation.signs 29 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b07385)) = box21995_14_gram122_run32 := by decide +kernel

private theorem box21995_14_gram122_run : box21995_14_gram118_right.bind (run row21995Orientation.signs 61 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b073857532a0b17385a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b27052753285b18130a187738598b382b380b3b310a8b782538053a0b2b781b251b051) = box21995_14_gram122_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b073857532a0b17385a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b27052753285b18130a187738598b382b380b3b310a8b782538053a0b2b781b251b051 box21995_14_gram122_run0_eq (box21995_14_gram122_run32_eq)

private def box21995_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram122_run32 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram122_left : Option (Grid 12) := box21995_14_gram122_leftRows.map Grid.ofRows
private theorem box21995_14_gram122_left_eq : splitChild? row21995Orientation.signs box21995_14_gram122_run32 0 0 0 5 (179789514513526) false = box21995_14_gram122_left := by decide +kernel

private def box21995_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram122_run32 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram122_right : Option (Grid 12) := box21995_14_gram122_rightRows.map Grid.ofRows
private theorem box21995_14_gram122_right_eq : splitChild? row21995Orientation.signs box21995_14_gram122_run32 0 0 0 5 (179789514513526) true = box21995_14_gram122_right := by decide +kernel

private def box21995_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram122_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa1b8a16461b28132b721a6b0b6907120321071baa087a16482b380b390838253805361b260b27052a832b7327532a2b182b1a0b1b351b251b051a6b0a3b0325021505310))).map Grid.toRows)
private def box21995_14_gram123_run0 : Option (Grid 12) := box21995_14_gram123_run0Rows.map Grid.ofRows
private theorem box21995_14_gram123_run0_eq : (box21995_14_gram122_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa1b8a16461b28132b721a6b0b6907120321071baa087a16482b380b390838253805361b260b27052a832b7327532a2b182b1a0b1b351b251b051a6b0a3b0325021505310)) = box21995_14_gram123_run0 := by decide +kernel

private def box21995_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram123_run0.bind (run row21995Orientation.signs 6 0x705275b1b7a171baa1b8a164))).map Grid.toRows)
private def box21995_14_gram123_run32 : Option (Grid 12) := box21995_14_gram123_run32Rows.map Grid.ofRows
private theorem box21995_14_gram123_run32_eq : (box21995_14_gram123_run0.bind (run row21995Orientation.signs 6 0x705275b1b7a171baa1b8a164)) = box21995_14_gram123_run32 := by decide +kernel

private theorem box21995_14_gram123_run : box21995_14_gram122_left.bind (run row21995Orientation.signs 38 0x705275b1b7a171baa1b8a16461b28132b721a6b0b6907120321071baa087a16482b380b390838253805361b260b27052a832b7327532a2b182b1a0b1b351b251b051a6b0a3b0325021505310) = box21995_14_gram123_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x705275b1b7a171baa1b8a16461b28132b721a6b0b6907120321071baa087a16482b380b390838253805361b260b27052a832b7327532a2b182b1a0b1b351b251b051a6b0a3b0325021505310 box21995_14_gram123_run0_eq (box21995_14_gram123_run32_eq)

def box21995_14_gram123 : Tree 12 := .close 38 0x705275b1b7a171baa1b8a16461b28132b721a6b0b6907120321071baa087a16482b380b390838253805361b260b27052a832b7327532a2b182b1a0b1b351b251b051a6b0a3b0325021505310
private theorem box21995_14_gram123_checked : box21995_14_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram123_run (by decide +kernel)

private def box21995_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram122_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b72171baa1b8a16461b2b721a6b0b690712071baa087a16480b39083805361b260b27052a832b7327532a2b1a0b1b351b251b051a6b0a3b0325021505310))).map Grid.toRows)
private def box21995_14_gram124_run0 : Option (Grid 12) := box21995_14_gram124_run0Rows.map Grid.ofRows
private theorem box21995_14_gram124_run0_eq : (box21995_14_gram122_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b72171baa1b8a16461b2b721a6b0b690712071baa087a16480b39083805361b260b27052a832b7327532a2b1a0b1b351b251b051a6b0a3b0325021505310)) = box21995_14_gram124_run0 := by decide +kernel

private def box21995_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram124_run0.bind (run row21995Orientation.signs 1 0xa7b1))).map Grid.toRows)
private def box21995_14_gram124_run32 : Option (Grid 12) := box21995_14_gram124_run32Rows.map Grid.ofRows
private theorem box21995_14_gram124_run32_eq : (box21995_14_gram124_run0.bind (run row21995Orientation.signs 1 0xa7b1)) = box21995_14_gram124_run32 := by decide +kernel

private theorem box21995_14_gram124_run : box21995_14_gram122_right.bind (run row21995Orientation.signs 33 0xa7b1b7a1b72171baa1b8a16461b2b721a6b0b690712071baa087a16480b39083805361b260b27052a832b7327532a2b1a0b1b351b251b051a6b0a3b0325021505310) = box21995_14_gram124_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa7b1b7a1b72171baa1b8a16461b2b721a6b0b690712071baa087a16480b39083805361b260b27052a832b7327532a2b1a0b1b351b251b051a6b0a3b0325021505310 box21995_14_gram124_run0_eq (box21995_14_gram124_run32_eq)

def box21995_14_gram124 : Tree 12 := .close 33 0xa7b1b7a1b72171baa1b8a16461b2b721a6b0b690712071baa087a16480b39083805361b260b27052a832b7327532a2b1a0b1b351b251b051a6b0a3b0325021505310
private theorem box21995_14_gram124_checked : box21995_14_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram124_run (by decide +kernel)

def box21995_14_gram122 : Tree 12 := .split 61 0xa187a0877385a164a8327532a0b1a6b0a3b07385a164a2b37532a0b1a6b0a3b8a0877385a164a832a6b0a3b07532a0b17385a1647532a6b073857532a0b17385a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b27052753285b18130a187738598b382b380b3b310a8b782538053a0b2b781b251b051 0 5 (179789514513526) box21995_14_gram123 box21995_14_gram124
private theorem box21995_14_gram122_checked : box21995_14_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram122_run box21995_14_gram122_left_eq box21995_14_gram122_right_eq box21995_14_gram123_checked box21995_14_gram124_checked

def box21995_14_gram118 : Tree 12 := .split 13 0x7052753271327032b7207120321073857032b051325021505310 1 11 (90951561268147) box21995_14_gram119 box21995_14_gram122
private theorem box21995_14_gram118_checked : box21995_14_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram118_run box21995_14_gram118_left_eq box21995_14_gram118_right_eq box21995_14_gram119_checked box21995_14_gram122_checked

private def box21995_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram117_right.bind (run row21995Orientation.signs 10 0x7052753270327120321073857032325021505310))).map Grid.toRows)
private def box21995_14_gram125_run0 : Option (Grid 12) := box21995_14_gram125_run0Rows.map Grid.ofRows
private theorem box21995_14_gram125_run0_eq : (box21995_14_gram117_right.bind (run row21995Orientation.signs 10 0x7052753270327120321073857032325021505310)) = box21995_14_gram125_run0 := by decide +kernel

private theorem box21995_14_gram125_run : box21995_14_gram117_right.bind (run row21995Orientation.signs 10 0x7052753270327120321073857032325021505310) = box21995_14_gram125_run0 :=
  box21995_14_gram125_run0_eq

private def box21995_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram125_run0 0 0 1 11 (90951561268147) false).map Grid.toRows)
private def box21995_14_gram125_left : Option (Grid 12) := box21995_14_gram125_leftRows.map Grid.ofRows
private theorem box21995_14_gram125_left_eq : splitChild? row21995Orientation.signs box21995_14_gram125_run0 0 0 1 11 (90951561268147) false = box21995_14_gram125_left := by decide +kernel

private def box21995_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram125_run0 0 0 1 11 (90951561268147) true).map Grid.toRows)
private def box21995_14_gram125_right : Option (Grid 12) := box21995_14_gram125_rightRows.map Grid.ofRows
private theorem box21995_14_gram125_right_eq : splitChild? row21995Orientation.signs box21995_14_gram125_run0 0 0 1 11 (90951561268147) true = box21995_14_gram125_right := by decide +kernel

private def box21995_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram125_left.bind (run row21995Orientation.signs 31 0xa0b3a0b140b1b460a3b8a1b8a164a832a132a6b0a3b0a0b1a16461b2a6b0b690a2b3a0b39083a3b898b382b3a8b2b310738582538053a0b285b1b251b051))).map Grid.toRows)
private def box21995_14_gram126_run0 : Option (Grid 12) := box21995_14_gram126_run0Rows.map Grid.ofRows
private theorem box21995_14_gram126_run0_eq : (box21995_14_gram125_left.bind (run row21995Orientation.signs 31 0xa0b3a0b140b1b460a3b8a1b8a164a832a132a6b0a3b0a0b1a16461b2a6b0b690a2b3a0b39083a3b898b382b3a8b2b310738582538053a0b285b1b251b051)) = box21995_14_gram126_run0 := by decide +kernel

private theorem box21995_14_gram126_run : box21995_14_gram125_left.bind (run row21995Orientation.signs 31 0xa0b3a0b140b1b460a3b8a1b8a164a832a132a6b0a3b0a0b1a16461b2a6b0b690a2b3a0b39083a3b898b382b3a8b2b310738582538053a0b285b1b251b051) = box21995_14_gram126_run0 :=
  box21995_14_gram126_run0_eq

private def box21995_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram126_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram126_left : Option (Grid 12) := box21995_14_gram126_leftRows.map Grid.ofRows
private theorem box21995_14_gram126_left_eq : splitChild? row21995Orientation.signs box21995_14_gram126_run0 0 0 0 5 (185160406736977) false = box21995_14_gram126_left := by decide +kernel

private def box21995_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram126_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram126_right : Option (Grid 12) := box21995_14_gram126_rightRows.map Grid.ofRows
private theorem box21995_14_gram126_right_eq : splitChild? row21995Orientation.signs box21995_14_gram126_run0 0 0 0 5 (185160406736977) true = box21995_14_gram126_right := by decide +kernel

private def box21995_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram126_left.bind (run row21995Orientation.signs 32 0x21a7a287a16482b3825361b2a132a8b1a2b1a271a321a6b0b6907120b310321071baa3b8a1b8a287a087a16480b39083805361b260b27052b7327532a8b1b351b251b0517321a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram127_run0 : Option (Grid 12) := box21995_14_gram127_run0Rows.map Grid.ofRows
private theorem box21995_14_gram127_run0_eq : (box21995_14_gram126_left.bind (run row21995Orientation.signs 32 0x21a7a287a16482b3825361b2a132a8b1a2b1a271a321a6b0b6907120b310321071baa3b8a1b8a287a087a16480b39083805361b260b27052b7327532a8b1b351b251b0517321a6b0325021505310)) = box21995_14_gram127_run0 := by decide +kernel

private def box21995_14_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram127_run0.bind (run row21995Orientation.signs 7 0x21a7a287a16482b3825361b2a132))).map Grid.toRows)
private def box21995_14_gram127_run32 : Option (Grid 12) := box21995_14_gram127_run32Rows.map Grid.ofRows
private theorem box21995_14_gram127_run32_eq : (box21995_14_gram127_run0.bind (run row21995Orientation.signs 7 0x21a7a287a16482b3825361b2a132)) = box21995_14_gram127_run32 := by decide +kernel

private theorem box21995_14_gram127_run : box21995_14_gram126_left.bind (run row21995Orientation.signs 39 0x21a7a287a16482b3825361b2a132a8b1a2b1a271a321a6b0b6907120b310321071baa3b8a1b8a287a087a16480b39083805361b260b27052b7327532a8b1b351b251b0517321a6b0325021505310) = box21995_14_gram127_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x21a7a287a16482b3825361b2a132a8b1a2b1a271a321a6b0b6907120b310321071baa3b8a1b8a287a087a16480b39083805361b260b27052b7327532a8b1b351b251b0517321a6b0325021505310 box21995_14_gram127_run0_eq (box21995_14_gram127_run32_eq)

def box21995_14_gram127 : Tree 12 := .close 39 0x21a7a287a16482b3825361b2a132a8b1a2b1a271a321a6b0b6907120b310321071baa3b8a1b8a287a087a16480b39083805361b260b27052b7327532a8b1b351b251b0517321a6b0325021505310
private theorem box21995_14_gram127_checked : box21995_14_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram126_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram127_run (by decide +kernel)

private def box21995_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram126_right.bind (run row21995Orientation.signs 32 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a321a6b0b4a0b690b4607120b310321071baa3b8a1b8a164a0b390838153805361b260b2b73240b1b351b251b0517321a6b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_14_gram128_run0 : Option (Grid 12) := box21995_14_gram128_run0Rows.map Grid.ofRows
private theorem box21995_14_gram128_run0_eq : (box21995_14_gram126_right.bind (run row21995Orientation.signs 32 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a321a6b0b4a0b690b4607120b310321071baa3b8a1b8a164a0b390838153805361b260b2b73240b1b351b251b0517321a6b0b4a0b460325021505310)) = box21995_14_gram128_run0 := by decide +kernel

private def box21995_14_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram128_run0.bind (run row21995Orientation.signs 13 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1))).map Grid.toRows)
private def box21995_14_gram128_run32 : Option (Grid 12) := box21995_14_gram128_run32Rows.map Grid.ofRows
private theorem box21995_14_gram128_run32_eq : (box21995_14_gram128_run0.bind (run row21995Orientation.signs 13 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1)) = box21995_14_gram128_run32 := by decide +kernel

private theorem box21995_14_gram128_run : box21995_14_gram126_right.bind (run row21995Orientation.signs 45 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a321a6b0b4a0b690b4607120b310321071baa3b8a1b8a164a0b390838153805361b260b2b73240b1b351b251b0517321a6b0b4a0b460325021505310) = box21995_14_gram128_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a321a6b0b4a0b690b4607120b310321071baa3b8a1b8a164a0b390838153805361b260b2b73240b1b351b251b0517321a6b0b4a0b460325021505310 box21995_14_gram128_run0_eq (box21995_14_gram128_run32_eq)

def box21995_14_gram128 : Tree 12 := .close 45 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a321a6b0b4a0b690b4607120b310321071baa3b8a1b8a164a0b390838153805361b260b2b73240b1b351b251b0517321a6b0b4a0b460325021505310
private theorem box21995_14_gram128_checked : box21995_14_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram128_run (by decide +kernel)

def box21995_14_gram126 : Tree 12 := .split 31 0xa0b3a0b140b1b460a3b8a1b8a164a832a132a6b0a3b0a0b1a16461b2a6b0b690a2b3a0b39083a3b898b382b3a8b2b310738582538053a0b285b1b251b051 0 5 (185160406736977) box21995_14_gram127 box21995_14_gram128
private theorem box21995_14_gram126_checked : box21995_14_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram126_run box21995_14_gram126_left_eq box21995_14_gram126_right_eq box21995_14_gram127_checked box21995_14_gram128_checked

private def box21995_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram125_right.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a164a0b39083a8b261b2a6b0b690a3b8a087a1b598b3a5b382b380b39083a8b2b310a3b8738598b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram129_run0 : Option (Grid 12) := box21995_14_gram129_run0Rows.map Grid.ofRows
private theorem box21995_14_gram129_run0_eq : (box21995_14_gram125_right.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a164a0b39083a8b261b2a6b0b690a3b8a087a1b598b3a5b382b380b39083a8b2b310a3b8738598b382538053a8b2a0b285b1b351b251b051)) = box21995_14_gram129_run0 := by decide +kernel

private def box21995_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram129_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1))).map Grid.toRows)
private def box21995_14_gram129_run32 : Option (Grid 12) := box21995_14_gram129_run32Rows.map Grid.ofRows
private theorem box21995_14_gram129_run32_eq : (box21995_14_gram129_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1)) = box21995_14_gram129_run32 := by decide +kernel

private def box21995_14_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram129_run32.bind (run row21995Orientation.signs 26 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8))).map Grid.toRows)
private def box21995_14_gram129_run64 : Option (Grid 12) := box21995_14_gram129_run64Rows.map Grid.ofRows
private theorem box21995_14_gram129_run64_eq : (box21995_14_gram129_run32.bind (run row21995Orientation.signs 26 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8)) = box21995_14_gram129_run64 := by decide +kernel

private theorem box21995_14_gram129_run : box21995_14_gram125_right.bind (run row21995Orientation.signs 90 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a164a0b39083a8b261b2a6b0b690a3b8a087a1b598b3a5b382b380b39083a8b2b310a3b8738598b382538053a8b2a0b285b1b351b251b051) = box21995_14_gram129_run64 :=
  run_from_eq row21995Orientation.signs 32 58 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a164a0b39083a8b261b2a6b0b690a3b8a087a1b598b3a5b382b380b39083a8b2b310a3b8738598b382538053a8b2a0b285b1b351b251b051 box21995_14_gram129_run0_eq (run_from_eq row21995Orientation.signs 32 26 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1 box21995_14_gram129_run32_eq (box21995_14_gram129_run64_eq))

private def box21995_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram129_run64 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram129_left : Option (Grid 12) := box21995_14_gram129_leftRows.map Grid.ofRows
private theorem box21995_14_gram129_left_eq : splitChild? row21995Orientation.signs box21995_14_gram129_run64 0 0 0 5 (185160406736977) false = box21995_14_gram129_left := by decide +kernel

private def box21995_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram129_run64 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram129_right : Option (Grid 12) := box21995_14_gram129_rightRows.map Grid.ofRows
private theorem box21995_14_gram129_right_eq : splitChild? row21995Orientation.signs box21995_14_gram129_run64 0 0 0 5 (185160406736977) true = box21995_14_gram129_right := by decide +kernel

private def box21995_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram129_left.bind (run row21995Orientation.signs 32 0x21a7a287a16482b3825361b2a132a8b1a2b1a321a6b0b69081307120b310321071baa3b8a287a087a16482b380b39083805361b260b2b732a8b1b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram130_run0 : Option (Grid 12) := box21995_14_gram130_run0Rows.map Grid.ofRows
private theorem box21995_14_gram130_run0_eq : (box21995_14_gram129_left.bind (run row21995Orientation.signs 32 0x21a7a287a16482b3825361b2a132a8b1a2b1a321a6b0b69081307120b310321071baa3b8a287a087a16482b380b39083805361b260b2b732a8b1b351b251b0517321325021505310)) = box21995_14_gram130_run0 := by decide +kernel

private def box21995_14_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram130_run0.bind (run row21995Orientation.signs 4 0x21a7a287a16482b3))).map Grid.toRows)
private def box21995_14_gram130_run32 : Option (Grid 12) := box21995_14_gram130_run32Rows.map Grid.ofRows
private theorem box21995_14_gram130_run32_eq : (box21995_14_gram130_run0.bind (run row21995Orientation.signs 4 0x21a7a287a16482b3)) = box21995_14_gram130_run32 := by decide +kernel

private theorem box21995_14_gram130_run : box21995_14_gram129_left.bind (run row21995Orientation.signs 36 0x21a7a287a16482b3825361b2a132a8b1a2b1a321a6b0b69081307120b310321071baa3b8a287a087a16482b380b39083805361b260b2b732a8b1b351b251b0517321325021505310) = box21995_14_gram130_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x21a7a287a16482b3825361b2a132a8b1a2b1a321a6b0b69081307120b310321071baa3b8a287a087a16482b380b39083805361b260b2b732a8b1b351b251b0517321325021505310 box21995_14_gram130_run0_eq (box21995_14_gram130_run32_eq)

def box21995_14_gram130 : Tree 12 := .close 36 0x21a7a287a16482b3825361b2a132a8b1a2b1a321a6b0b69081307120b310321071baa3b8a287a087a16482b380b39083805361b260b2b732a8b1b351b251b0517321325021505310
private theorem box21995_14_gram130_checked : box21995_14_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram130_run (by decide +kernel)

private def box21995_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram129_right.bind (run row21995Orientation.signs 32 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b260b27052b7327532a8b1a0b140b1b351b251b0517321a6b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_14_gram131_run0 : Option (Grid 12) := box21995_14_gram131_run0Rows.map Grid.ofRows
private theorem box21995_14_gram131_run0_eq : (box21995_14_gram129_right.bind (run row21995Orientation.signs 32 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b260b27052b7327532a8b1a0b140b1b351b251b0517321a6b0b4a0b460325021505310)) = box21995_14_gram131_run0 := by decide +kernel

private def box21995_14_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram131_run0.bind (run row21995Orientation.signs 23 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120))).map Grid.toRows)
private def box21995_14_gram131_run32 : Option (Grid 12) := box21995_14_gram131_run32Rows.map Grid.ofRows
private theorem box21995_14_gram131_run32_eq : (box21995_14_gram131_run0.bind (run row21995Orientation.signs 23 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120)) = box21995_14_gram131_run32 := by decide +kernel

private theorem box21995_14_gram131_run : box21995_14_gram129_right.bind (run row21995Orientation.signs 55 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b260b27052b7327532a8b1a0b140b1b351b251b0517321a6b0b4a0b460325021505310) = box21995_14_gram131_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b260b27052b7327532a8b1a0b140b1b351b251b0517321a6b0b4a0b460325021505310 box21995_14_gram131_run0_eq (box21995_14_gram131_run32_eq)

def box21995_14_gram131 : Tree 12 := .close 55 0x521021a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b260b27052b7327532a8b1a0b140b1b351b251b0517321a6b0b4a0b460325021505310
private theorem box21995_14_gram131_checked : box21995_14_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram131_run (by decide +kernel)

def box21995_14_gram129 : Tree 12 := .split 90 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a0b140b1a6b0b4a0a3b8a1b8a164a0b3a832a0b140b1a6b0a3b0b460a3b8a087a164a832a0b140b1a6b0a3b0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a164a0b39083a8b261b2a6b0b690a3b8a087a1b598b3a5b382b380b39083a8b2b310a3b8738598b382538053a8b2a0b285b1b351b251b051 0 5 (185160406736977) box21995_14_gram130 box21995_14_gram131
private theorem box21995_14_gram129_checked : box21995_14_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram129_run box21995_14_gram129_left_eq box21995_14_gram129_right_eq box21995_14_gram130_checked box21995_14_gram131_checked

def box21995_14_gram125 : Tree 12 := .split 10 0x7052753270327120321073857032325021505310 1 11 (90951561268147) box21995_14_gram126 box21995_14_gram129
private theorem box21995_14_gram125_checked : box21995_14_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram125_run box21995_14_gram125_left_eq box21995_14_gram125_right_eq box21995_14_gram126_checked box21995_14_gram129_checked

def box21995_14_gram117 : Tree 12 := .split 0 0x0 0 5 (182474960625252) box21995_14_gram118 box21995_14_gram125
theorem box21995_14_gram117_checked : box21995_14_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram117_run box21995_14_gram117_left_eq box21995_14_gram117_right_eq box21995_14_gram118_checked box21995_14_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
