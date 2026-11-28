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
private theorem box21995_14_gram104_run : box21995_14_gram103_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram103_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram103_left

private def box21995_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_left 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram104_left : Option (Grid 12) := box21995_14_gram104_leftRows.map Grid.ofRows
private theorem box21995_14_gram104_left_eq : splitChild? row21995Orientation.signs box21995_14_gram103_left 0 0 0 5 (182474960625252) false = box21995_14_gram104_left := by decide +kernel

private def box21995_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_left 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram104_right : Option (Grid 12) := box21995_14_gram104_rightRows.map Grid.ofRows
private theorem box21995_14_gram104_right_eq : splitChild? row21995Orientation.signs box21995_14_gram103_left 0 0 0 5 (182474960625252) true = box21995_14_gram104_right := by decide +kernel

private def box21995_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram104_left.bind (run row21995Orientation.signs 25 0xa1b8a8b7b781a18790837132738598b3753270327120b310321073858053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram105_run0 : Option (Grid 12) := box21995_14_gram105_run0Rows.map Grid.ofRows
private theorem box21995_14_gram105_run0_eq : (box21995_14_gram104_left.bind (run row21995Orientation.signs 25 0xa1b8a8b7b781a18790837132738598b3753270327120b310321073858053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_14_gram105_run0 := by decide +kernel

private theorem box21995_14_gram105_run : box21995_14_gram104_left.bind (run row21995Orientation.signs 25 0xa1b8a8b7b781a18790837132738598b3753270327120b310321073858053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_14_gram105_run0 :=
  box21995_14_gram105_run0_eq

private def box21995_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram105_run0 0 0 1 11 (85545196136891) false).map Grid.toRows)
private def box21995_14_gram105_left : Option (Grid 12) := box21995_14_gram105_leftRows.map Grid.ofRows
private theorem box21995_14_gram105_left_eq : splitChild? row21995Orientation.signs box21995_14_gram105_run0 0 0 1 11 (85545196136891) false = box21995_14_gram105_left := by decide +kernel

private def box21995_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram105_run0 0 0 1 11 (85545196136891) true).map Grid.toRows)
private def box21995_14_gram105_right : Option (Grid 12) := box21995_14_gram105_rightRows.map Grid.ofRows
private theorem box21995_14_gram105_right_eq : splitChild? row21995Orientation.signs box21995_14_gram105_run0 0 0 1 11 (85545196136891) true = box21995_14_gram105_right := by decide +kernel

private def box21995_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram105_left.bind (run row21995Orientation.signs 32 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0b4a0b690b460a164a0b3908361b27052a0b1a6b0b6908130a3b8a16498b380b3908361b27532a0b1a6b0b690b310a1b8a8b798b3a0b2a0b1b781b351b251b051))).map Grid.toRows)
private def box21995_14_gram106_run0 : Option (Grid 12) := box21995_14_gram106_run0Rows.map Grid.ofRows
private theorem box21995_14_gram106_run0_eq : (box21995_14_gram105_left.bind (run row21995Orientation.signs 32 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0b4a0b690b460a164a0b3908361b27052a0b1a6b0b6908130a3b8a16498b380b3908361b27532a0b1a6b0b690b310a1b8a8b798b3a0b2a0b1b781b351b251b051)) = box21995_14_gram106_run0 := by decide +kernel

private def box21995_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram106_run0.bind (run row21995Orientation.signs 32 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0))).map Grid.toRows)
private def box21995_14_gram106_run32 : Option (Grid 12) := box21995_14_gram106_run32Rows.map Grid.ofRows
private theorem box21995_14_gram106_run32_eq : (box21995_14_gram106_run0.bind (run row21995Orientation.signs 32 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0)) = box21995_14_gram106_run32 := by decide +kernel

private def box21995_14_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram106_run32.bind (run row21995Orientation.signs 24 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b460))).map Grid.toRows)
private def box21995_14_gram106_run64 : Option (Grid 12) := box21995_14_gram106_run64Rows.map Grid.ofRows
private theorem box21995_14_gram106_run64_eq : (box21995_14_gram106_run32.bind (run row21995Orientation.signs 24 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b460)) = box21995_14_gram106_run64 := by decide +kernel

private theorem box21995_14_gram106_run : box21995_14_gram105_left.bind (run row21995Orientation.signs 88 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0b4a0b690b460a164a0b3908361b27052a0b1a6b0b6908130a3b8a16498b380b3908361b27532a0b1a6b0b690b310a1b8a8b798b3a0b2a0b1b781b351b251b051) = box21995_14_gram106_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0b4a0b690b460a164a0b3908361b27052a0b1a6b0b6908130a3b8a16498b380b3908361b27532a0b1a6b0b690b310a1b8a8b798b3a0b2a0b1b781b351b251b051 box21995_14_gram106_run0_eq (run_from_eq row21995Orientation.signs 32 24 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0 box21995_14_gram106_run32_eq (box21995_14_gram106_run64_eq))

private def box21995_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram106_run64 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram106_left : Option (Grid 12) := box21995_14_gram106_leftRows.map Grid.ofRows
private theorem box21995_14_gram106_left_eq : splitChild? row21995Orientation.signs box21995_14_gram106_run64 0 0 0 5 (179789514513526) false = box21995_14_gram106_left := by decide +kernel

private def box21995_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram106_run64 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram106_right : Option (Grid 12) := box21995_14_gram106_rightRows.map Grid.ofRows
private theorem box21995_14_gram106_right_eq : splitChild? row21995Orientation.signs box21995_14_gram106_run64 0 0 0 5 (179789514513526) true = box21995_14_gram106_right := by decide +kernel

private def box21995_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram106_left.bind (run row21995Orientation.signs 20 0xa24343a2a2b142b143213210a3b84296a1649283825361b2b351b251a6b094b032502150b6405310))).map Grid.toRows)
private def box21995_14_gram107_run0 : Option (Grid 12) := box21995_14_gram107_run0Rows.map Grid.ofRows
private theorem box21995_14_gram107_run0_eq : (box21995_14_gram106_left.bind (run row21995Orientation.signs 20 0xa24343a2a2b142b143213210a3b84296a1649283825361b2b351b251a6b094b032502150b6405310)) = box21995_14_gram107_run0 := by decide +kernel

private theorem box21995_14_gram107_run : box21995_14_gram106_left.bind (run row21995Orientation.signs 20 0xa24343a2a2b142b143213210a3b84296a1649283825361b2b351b251a6b094b032502150b6405310) = box21995_14_gram107_run0 :=
  box21995_14_gram107_run0_eq

def box21995_14_gram107 : Tree 12 := .close 20 0xa24343a2a2b142b143213210a3b84296a1649283825361b2b351b251a6b094b032502150b6405310
private theorem box21995_14_gram107_checked : box21995_14_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram107_run (by decide +kernel)

private def box21995_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram106_right.bind (run row21995Orientation.signs 29 0xa342a2b142b1b481a27143217120321084ba71baa3b8a2874296a16482b39283825361b2b762b351b251a6b094b0b490946032502150b6405310))).map Grid.toRows)
private def box21995_14_gram108_run0 : Option (Grid 12) := box21995_14_gram108_run0Rows.map Grid.ofRows
private theorem box21995_14_gram108_run0_eq : (box21995_14_gram106_right.bind (run row21995Orientation.signs 29 0xa342a2b142b1b481a27143217120321084ba71baa3b8a2874296a16482b39283825361b2b762b351b251a6b094b0b490946032502150b6405310)) = box21995_14_gram108_run0 := by decide +kernel

private theorem box21995_14_gram108_run : box21995_14_gram106_right.bind (run row21995Orientation.signs 29 0xa342a2b142b1b481a27143217120321084ba71baa3b8a2874296a16482b39283825361b2b762b351b251a6b094b0b490946032502150b6405310) = box21995_14_gram108_run0 :=
  box21995_14_gram108_run0_eq

def box21995_14_gram108 : Tree 12 := .close 29 0xa342a2b142b1b481a27143217120321084ba71baa3b8a2874296a16482b39283825361b2b762b351b251a6b094b0b490946032502150b6405310
private theorem box21995_14_gram108_checked : box21995_14_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram108_run (by decide +kernel)

def box21995_14_gram106 : Tree 12 := .split 88 0x40b1b48194b0b46084ba40b1b481b46084baa0b140b1b481b46084baa16440b1b481b46084ba40b1b481a6b0b4a0b46084ba84b140b1b4a1b460a164a0b140b1b4a18491a6b0b4609460a164a0b3a0b140b1b4a1a6b0b460a3b8a1b884a7a16461b2a8b174b1a0b140b1a6b076b091b0b4a0b690b460a164a0b3908361b27052a0b1a6b0b6908130a3b8a16498b380b3908361b27532a0b1a6b0b690b310a1b8a8b798b3a0b2a0b1b781b351b251b051 0 5 (179789514513526) box21995_14_gram107 box21995_14_gram108
private theorem box21995_14_gram106_checked : box21995_14_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram106_run box21995_14_gram106_left_eq box21995_14_gram106_right_eq box21995_14_gram107_checked box21995_14_gram108_checked

private def box21995_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram105_right.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b361b2a0b1b690a3b8a8b77385a164908361b2b732753285b1a6b0b6908130738598b380b390837532a0b1b310a1b8a1b5738598b3a53285b1a2b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram109_run0 : Option (Grid 12) := box21995_14_gram109_run0Rows.map Grid.ofRows
private theorem box21995_14_gram109_run0_eq : (box21995_14_gram105_right.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b361b2a0b1b690a3b8a8b77385a164908361b2b732753285b1a6b0b6908130738598b380b390837532a0b1b310a1b8a1b5738598b3a53285b1a2b1b351b251b051)) = box21995_14_gram109_run0 := by decide +kernel

private def box21995_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram109_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b3))).map Grid.toRows)
private def box21995_14_gram109_run32 : Option (Grid 12) := box21995_14_gram109_run32Rows.map Grid.ofRows
private theorem box21995_14_gram109_run32_eq : (box21995_14_gram109_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b3)) = box21995_14_gram109_run32 := by decide +kernel

private def box21995_14_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram109_run32.bind (run row21995Orientation.signs 4 0x7385a1647532a0b1))).map Grid.toRows)
private def box21995_14_gram109_run64 : Option (Grid 12) := box21995_14_gram109_run64Rows.map Grid.ofRows
private theorem box21995_14_gram109_run64_eq : (box21995_14_gram109_run32.bind (run row21995Orientation.signs 4 0x7385a1647532a0b1)) = box21995_14_gram109_run64 := by decide +kernel

private theorem box21995_14_gram109_run : box21995_14_gram105_right.bind (run row21995Orientation.signs 68 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b361b2a0b1b690a3b8a8b77385a164908361b2b732753285b1a6b0b6908130738598b380b390837532a0b1b310a1b8a1b5738598b3a53285b1a2b1b351b251b051) = box21995_14_gram109_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b361b2a0b1b690a3b8a8b77385a164908361b2b732753285b1a6b0b6908130738598b380b390837532a0b1b310a1b8a1b5738598b3a53285b1a2b1b351b251b051 box21995_14_gram109_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b3 box21995_14_gram109_run32_eq (box21995_14_gram109_run64_eq))

private def box21995_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram109_run64 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram109_left : Option (Grid 12) := box21995_14_gram109_leftRows.map Grid.ofRows
private theorem box21995_14_gram109_left_eq : splitChild? row21995Orientation.signs box21995_14_gram109_run64 0 0 0 5 (179789514513526) false = box21995_14_gram109_left := by decide +kernel

private def box21995_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram109_run64 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram109_right : Option (Grid 12) := box21995_14_gram109_rightRows.map Grid.ofRows
private theorem box21995_14_gram109_right_eq : splitChild? row21995Orientation.signs box21995_14_gram109_run64 0 0 0 5 (179789514513526) true = box21995_14_gram109_right := by decide +kernel

private def box21995_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram109_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa16461b2a132a2b1b721a321a6b0b690712071baa3b8a287a087a16482b380b390838253805361b27052b7327532a8b1a0b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram110_run0 : Option (Grid 12) := box21995_14_gram110_run0Rows.map Grid.ofRows
private theorem box21995_14_gram110_run0_eq : (box21995_14_gram109_left.bind (run row21995Orientation.signs 32 0x705275b1b7a171baa16461b2a132a2b1b721a321a6b0b690712071baa3b8a287a087a16482b380b390838253805361b27052b7327532a8b1a0b1b351b251b051325021505310)) = box21995_14_gram110_run0 := by decide +kernel

private def box21995_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram110_run0.bind (run row21995Orientation.signs 3 0x705275b1b7a1))).map Grid.toRows)
private def box21995_14_gram110_run32 : Option (Grid 12) := box21995_14_gram110_run32Rows.map Grid.ofRows
private theorem box21995_14_gram110_run32_eq : (box21995_14_gram110_run0.bind (run row21995Orientation.signs 3 0x705275b1b7a1)) = box21995_14_gram110_run32 := by decide +kernel

private theorem box21995_14_gram110_run : box21995_14_gram109_left.bind (run row21995Orientation.signs 35 0x705275b1b7a171baa16461b2a132a2b1b721a321a6b0b690712071baa3b8a287a087a16482b380b390838253805361b27052b7327532a8b1a0b1b351b251b051325021505310) = box21995_14_gram110_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x705275b1b7a171baa16461b2a132a2b1b721a321a6b0b690712071baa3b8a287a087a16482b380b390838253805361b27052b7327532a8b1a0b1b351b251b051325021505310 box21995_14_gram110_run0_eq (box21995_14_gram110_run32_eq)

def box21995_14_gram110 : Tree 12 := .close 35 0x705275b1b7a171baa16461b2a132a2b1b721a321a6b0b690712071baa3b8a287a087a16482b380b390838253805361b27052b7327532a8b1a0b1b351b251b051325021505310
private theorem box21995_14_gram110_checked : box21995_14_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram110_run (by decide +kernel)

private def box21995_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram109_right.bind (run row21995Orientation.signs 32 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721a6b0a3b0b69081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b27052b7327532a8b1a0b1b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram111_run0 : Option (Grid 12) := box21995_14_gram111_run0Rows.map Grid.ofRows
private theorem box21995_14_gram111_run0_eq : (box21995_14_gram109_right.bind (run row21995Orientation.signs 32 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721a6b0a3b0b69081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b27052b7327532a8b1a0b1b351b251b051a6b0325021505310)) = box21995_14_gram111_run0 := by decide +kernel

private def box21995_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram111_run0.bind (run row21995Orientation.signs 14 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721))).map Grid.toRows)
private def box21995_14_gram111_run32 : Option (Grid 12) := box21995_14_gram111_run32Rows.map Grid.ofRows
private theorem box21995_14_gram111_run32_eq : (box21995_14_gram111_run0.bind (run row21995Orientation.signs 14 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721)) = box21995_14_gram111_run32 := by decide +kernel

private theorem box21995_14_gram111_run : box21995_14_gram109_right.bind (run row21995Orientation.signs 46 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721a6b0a3b0b69081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b27052b7327532a8b1a0b1b351b251b051a6b0325021505310) = box21995_14_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721a6b0a3b0b69081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b27052b7327532a8b1a0b1b351b251b051a6b0325021505310 box21995_14_gram111_run0_eq (box21995_14_gram111_run32_eq)

def box21995_14_gram111 : Tree 12 := .close 46 0xb7a1b721712071ba21a7a287a16482b3825361b2a132a8b1a2b1b721a6b0a3b0b69081307120b310321071baa3b8a1b8a287a087a16482b380b3908382538153805361b27052b7327532a8b1a0b1b351b251b051a6b0325021505310
private theorem box21995_14_gram111_checked : box21995_14_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram111_run (by decide +kernel)

def box21995_14_gram109 : Tree 12 := .split 68 0x7385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a1647532a0b1a6b07385a164a0b37532a6b0a3b8a8b1a0b1a1b8a8b77385a164b7327532a6b0a0b361b2a0b1b690a3b8a8b77385a164908361b2b732753285b1a6b0b6908130738598b380b390837532a0b1b310a1b8a1b5738598b3a53285b1a2b1b351b251b051 0 5 (179789514513526) box21995_14_gram110 box21995_14_gram111
private theorem box21995_14_gram109_checked : box21995_14_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram109_run box21995_14_gram109_left_eq box21995_14_gram109_right_eq box21995_14_gram110_checked box21995_14_gram111_checked

def box21995_14_gram105 : Tree 12 := .split 25 0xa1b8a8b7b781a18790837132738598b3753270327120b310321073858053a8b2a3b2a0b27032b351b251b051325021505310 1 11 (85545196136891) box21995_14_gram106 box21995_14_gram109
private theorem box21995_14_gram105_checked : box21995_14_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram105_run box21995_14_gram105_left_eq box21995_14_gram105_right_eq box21995_14_gram106_checked box21995_14_gram109_checked

private def box21995_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram104_right.bind (run row21995Orientation.signs 27 0xb690b460a1b59083a5327132b690a18773857532713271203210a3b8738598b38053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram112_run0 : Option (Grid 12) := box21995_14_gram112_run0Rows.map Grid.ofRows
private theorem box21995_14_gram112_run0_eq : (box21995_14_gram104_right.bind (run row21995Orientation.signs 27 0xb690b460a1b59083a5327132b690a18773857532713271203210a3b8738598b38053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_14_gram112_run0 := by decide +kernel

private theorem box21995_14_gram112_run : box21995_14_gram104_right.bind (run row21995Orientation.signs 27 0xb690b460a1b59083a5327132b690a18773857532713271203210a3b8738598b38053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_14_gram112_run0 :=
  box21995_14_gram112_run0_eq

private def box21995_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram112_run0 0 0 1 11 (85545196136891) false).map Grid.toRows)
private def box21995_14_gram112_left : Option (Grid 12) := box21995_14_gram112_leftRows.map Grid.ofRows
private theorem box21995_14_gram112_left_eq : splitChild? row21995Orientation.signs box21995_14_gram112_run0 0 0 1 11 (85545196136891) false = box21995_14_gram112_left := by decide +kernel

private def box21995_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram112_run0 0 0 1 11 (85545196136891) true).map Grid.toRows)
private def box21995_14_gram112_right : Option (Grid 12) := box21995_14_gram112_rightRows.map Grid.ofRows
private theorem box21995_14_gram112_right_eq : splitChild? row21995Orientation.signs box21995_14_gram112_run0 0 0 1 11 (85545196136891) true = box21995_14_gram112_right := by decide +kernel

private def box21995_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram112_left.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1a6b043b0b4a0b690b4609460a3b8a16498b3a2b382b3a0b39083a3b261b240b1a6b0b690b460b310a3b8a1b8a8b798b3a0b38253a0b240b1b781b351b251b051))).map Grid.toRows)
private def box21995_14_gram113_run0 : Option (Grid 12) := box21995_14_gram113_run0Rows.map Grid.ofRows
private theorem box21995_14_gram113_run0_eq : (box21995_14_gram112_left.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1a6b043b0b4a0b690b4609460a3b8a16498b3a2b382b3a0b39083a3b261b240b1a6b0b690b460b310a3b8a1b8a8b798b3a0b38253a0b240b1b781b351b251b051)) = box21995_14_gram113_run0 := by decide +kernel

private def box21995_14_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram113_run0.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1))).map Grid.toRows)
private def box21995_14_gram113_run32 : Option (Grid 12) := box21995_14_gram113_run32Rows.map Grid.ofRows
private theorem box21995_14_gram113_run32_eq : (box21995_14_gram113_run0.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1)) = box21995_14_gram113_run32 := by decide +kernel

private def box21995_14_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram113_run32.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1))).map Grid.toRows)
private def box21995_14_gram113_run64 : Option (Grid 12) := box21995_14_gram113_run64Rows.map Grid.ofRows
private theorem box21995_14_gram113_run64_eq : (box21995_14_gram113_run32.bind (run row21995Orientation.signs 32 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1)) = box21995_14_gram113_run64 := by decide +kernel

private def box21995_14_gram113_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram113_run64.bind (run row21995Orientation.signs 6 0x5420429654a392a3a253a243))).map Grid.toRows)
private def box21995_14_gram113_run96 : Option (Grid 12) := box21995_14_gram113_run96Rows.map Grid.ofRows
private theorem box21995_14_gram113_run96_eq : (box21995_14_gram113_run64.bind (run row21995Orientation.signs 6 0x5420429654a392a3a253a243)) = box21995_14_gram113_run96 := by decide +kernel

private theorem box21995_14_gram113_run : box21995_14_gram112_left.bind (run row21995Orientation.signs 102 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1a6b043b0b4a0b690b4609460a3b8a16498b3a2b382b3a0b39083a3b261b240b1a6b0b690b460b310a3b8a1b8a8b798b3a0b38253a0b240b1b781b351b251b051) = box21995_14_gram113_run96 :=
  run_from_eq row21995Orientation.signs 32 70 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1a6b043b0b4a0b690b4609460a3b8a16498b3a2b382b3a0b39083a3b261b240b1a6b0b690b460b310a3b8a1b8a8b798b3a0b38253a0b240b1b781b351b251b051 box21995_14_gram113_run0_eq (run_from_eq row21995Orientation.signs 32 38 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1 box21995_14_gram113_run32_eq (run_from_eq row21995Orientation.signs 32 6 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1 box21995_14_gram113_run64_eq (box21995_14_gram113_run96_eq)))

def box21995_14_gram113 : Tree 12 := .close 102 0x5420429654a392a3a253a243a342a5b154b142b140b1b481a241432194b0b490946084baa1b84296a1b481b4a253a342a5b184b142b140b1b481432194b0b4a0b490946084ba4296a16440b1a6b094b0b4a0b460a0b3a0b140b143b0b4a0b460a3b8a1b8a164a0b3a8b140b18491a6b091b061b0b4a0b690b460a3b8a164a0b3849392839083a832a0b140b1a6b043b0b4a0b690b4609460a3b8a16498b3a2b382b3a0b39083a3b261b240b1a6b0b690b460b310a3b8a1b8a8b798b3a0b38253a0b240b1b781b351b251b051
private theorem box21995_14_gram113_checked : box21995_14_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram113_run (by decide +kernel)

private def box21995_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram112_right.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8a1b8a0b392839083a8b2a0b140b1b690b460a3b8a16498b382b39083a8b261b2a13240b1a6b0b690b460b310a3b898b3a2b3a0b3825385b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram114_run0 : Option (Grid 12) := box21995_14_gram114_run0Rows.map Grid.ofRows
private theorem box21995_14_gram114_run0_eq : (box21995_14_gram112_right.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8a1b8a0b392839083a8b2a0b140b1b690b460a3b8a16498b382b39083a8b261b2a13240b1a6b0b690b460b310a3b898b3a2b3a0b3825385b1a0b1b351b251b051)) = box21995_14_gram114_run0 := by decide +kernel

private def box21995_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram114_run0.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8))).map Grid.toRows)
private def box21995_14_gram114_run32 : Option (Grid 12) := box21995_14_gram114_run32Rows.map Grid.ofRows
private theorem box21995_14_gram114_run32_eq : (box21995_14_gram114_run0.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8)) = box21995_14_gram114_run32 := by decide +kernel

private def box21995_14_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram114_run32.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa164))).map Grid.toRows)
private def box21995_14_gram114_run64 : Option (Grid 12) := box21995_14_gram114_run64Rows.map Grid.ofRows
private theorem box21995_14_gram114_run64_eq : (box21995_14_gram114_run32.bind (run row21995Orientation.signs 32 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa164)) = box21995_14_gram114_run64 := by decide +kernel

private def box21995_14_gram114_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram114_run64.bind (run row21995Orientation.signs 29 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762))).map Grid.toRows)
private def box21995_14_gram114_run96 : Option (Grid 12) := box21995_14_gram114_run96Rows.map Grid.ofRows
private theorem box21995_14_gram114_run96_eq : (box21995_14_gram114_run64.bind (run row21995Orientation.signs 29 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762)) = box21995_14_gram114_run96 := by decide +kernel

private theorem box21995_14_gram114_run : box21995_14_gram112_right.bind (run row21995Orientation.signs 125 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8a1b8a0b392839083a8b2a0b140b1b690b460a3b8a16498b382b39083a8b261b2a13240b1a6b0b690b460b310a3b898b3a2b3a0b3825385b1a0b1b351b251b051) = box21995_14_gram114_run96 :=
  run_from_eq row21995Orientation.signs 32 93 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8a1b8a0b392839083a8b2a0b140b1b690b460a3b8a16498b382b39083a8b261b2a13240b1a6b0b690b460b310a3b898b3a2b3a0b3825385b1a0b1b351b251b051 box21995_14_gram114_run0_eq (run_from_eq row21995Orientation.signs 32 61 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8 box21995_14_gram114_run32_eq (run_from_eq row21995Orientation.signs 32 29 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa164 box21995_14_gram114_run64_eq (box21995_14_gram114_run96_eq)))

private def box21995_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram114_run96 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram114_left : Option (Grid 12) := box21995_14_gram114_leftRows.map Grid.ofRows
private theorem box21995_14_gram114_left_eq : splitChild? row21995Orientation.signs box21995_14_gram114_run96 0 0 0 5 (185160406736977) false = box21995_14_gram114_left := by decide +kernel

private def box21995_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram114_run96 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram114_right : Option (Grid 12) := box21995_14_gram114_rightRows.map Grid.ofRows
private theorem box21995_14_gram114_right_eq : splitChild? row21995Orientation.signs box21995_14_gram114_run96 0 0 0 5 (185160406736977) true = box21995_14_gram114_right := by decide +kernel

private def box21995_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram114_left.bind (run row21995Orientation.signs 10 0x843282b142b1b481b25182414321325021505310))).map Grid.toRows)
private def box21995_14_gram115_run0 : Option (Grid 12) := box21995_14_gram115_run0Rows.map Grid.ofRows
private theorem box21995_14_gram115_run0_eq : (box21995_14_gram114_left.bind (run row21995Orientation.signs 10 0x843282b142b1b481b25182414321325021505310)) = box21995_14_gram115_run0 := by decide +kernel

private theorem box21995_14_gram115_run : box21995_14_gram114_left.bind (run row21995Orientation.signs 10 0x843282b142b1b481b25182414321325021505310) = box21995_14_gram115_run0 :=
  box21995_14_gram115_run0_eq

def box21995_14_gram115 : Tree 12 := .close 10 0x843282b142b1b481b25182414321325021505310
private theorem box21995_14_gram115_checked : box21995_14_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram115_run (by decide +kernel)

private def box21995_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram114_right.bind (run row21995Orientation.signs 4 0x8432824143212150))).map Grid.toRows)
private def box21995_14_gram116_run0 : Option (Grid 12) := box21995_14_gram116_run0Rows.map Grid.ofRows
private theorem box21995_14_gram116_run0_eq : (box21995_14_gram114_right.bind (run row21995Orientation.signs 4 0x8432824143212150)) = box21995_14_gram116_run0 := by decide +kernel

private theorem box21995_14_gram116_run : box21995_14_gram114_right.bind (run row21995Orientation.signs 4 0x8432824143212150) = box21995_14_gram116_run0 :=
  box21995_14_gram116_run0_eq

def box21995_14_gram116 : Tree 12 := .close 4 0x8432824143212150
private theorem box21995_14_gram116_checked : box21995_14_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram116_run (by decide +kernel)

def box21995_14_gram114 : Tree 12 := .split 125 0x84ba81baa1b84296a1b481b492a38493a253a243a342a8b1a5b142b1b481a271432194b0b490946084ba71ba43b8a1b84296a1b481b4a253b762a342a5b184b1a2b142b140b1b481435194b0b460b64084ba4296a1b476a474b154b140b1b481a6b094b0b46084bab7a8a8b1a0b140b1b481b4a0b46084baa16440b1a6b0b4a0b46040b1b4a0b460a0b340b18491b4a0b460946084baa3b8a1b8a8b1a0b140b1a891b4a0b460a164a0b361b240b1a6b091b0b4a0b690b460a3b8a1b8a0b392839083a8b2a0b140b1b690b460a3b8a16498b382b39083a8b261b2a13240b1a6b0b690b460b310a3b898b3a2b3a0b3825385b1a0b1b351b251b051 0 5 (185160406736977) box21995_14_gram115 box21995_14_gram116
private theorem box21995_14_gram114_checked : box21995_14_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram114_run box21995_14_gram114_left_eq box21995_14_gram114_right_eq box21995_14_gram115_checked box21995_14_gram116_checked

def box21995_14_gram112 : Tree 12 := .split 27 0xb690b460a1b59083a5327132b690a18773857532713271203210a3b8738598b38053a8b2a3b2a0b27032b351b251b051325021505310 1 11 (85545196136891) box21995_14_gram113 box21995_14_gram114
private theorem box21995_14_gram112_checked : box21995_14_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram112_run box21995_14_gram112_left_eq box21995_14_gram112_right_eq box21995_14_gram113_checked box21995_14_gram114_checked

def box21995_14_gram104 : Tree 12 := .split 0 0x0 0 5 (182474960625252) box21995_14_gram105 box21995_14_gram112
theorem box21995_14_gram104_checked : box21995_14_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram104_run box21995_14_gram104_left_eq box21995_14_gram104_right_eq box21995_14_gram105_checked box21995_14_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
