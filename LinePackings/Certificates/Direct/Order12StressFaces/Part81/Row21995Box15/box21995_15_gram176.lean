module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram175_left.bind (run row21995Orientation.signs 9 0x738575327032321073859083805321505310))).map Grid.toRows)
private def box21995_15_gram176_run0 : Option (Grid 12) := box21995_15_gram176_run0Rows.map Grid.ofRows
private theorem box21995_15_gram176_run0_eq : (box21995_15_gram175_left.bind (run row21995Orientation.signs 9 0x738575327032321073859083805321505310)) = box21995_15_gram176_run0 := by decide +kernel

private theorem box21995_15_gram176_run : box21995_15_gram175_left.bind (run row21995Orientation.signs 9 0x738575327032321073859083805321505310) = box21995_15_gram176_run0 :=
  box21995_15_gram176_run0_eq

private def box21995_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram176_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box21995_15_gram176_left : Option (Grid 12) := box21995_15_gram176_leftRows.map Grid.ofRows
private theorem box21995_15_gram176_left_eq : splitChild? row21995Orientation.signs box21995_15_gram176_run0 0 0 1 11 (99318934780389) false = box21995_15_gram176_left := by decide +kernel

private def box21995_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram176_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box21995_15_gram176_right : Option (Grid 12) := box21995_15_gram176_rightRows.map Grid.ofRows
private theorem box21995_15_gram176_right_eq : splitChild? row21995Orientation.signs box21995_15_gram176_run0 0 0 1 11 (99318934780389) true = box21995_15_gram176_right := by decide +kernel

private def box21995_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram176_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_15_gram177_run0 : Option (Grid 12) := box21995_15_gram177_run0Rows.map Grid.ofRows
private theorem box21995_15_gram177_run0_eq : (box21995_15_gram176_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_15_gram177_run0 := by decide +kernel

private theorem box21995_15_gram177_run : box21995_15_gram176_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_15_gram177_run0 :=
  box21995_15_gram177_run0_eq

private def box21995_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram177_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram177_left : Option (Grid 12) := box21995_15_gram177_leftRows.map Grid.ofRows
private theorem box21995_15_gram177_left_eq : splitChild? row21995Orientation.signs box21995_15_gram177_run0 0 0 0 5 (180153353839795) false = box21995_15_gram177_left := by decide +kernel

private def box21995_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram177_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram177_right : Option (Grid 12) := box21995_15_gram177_rightRows.map Grid.ofRows
private theorem box21995_15_gram177_right_eq : splitChild? row21995Orientation.signs box21995_15_gram177_run0 0 0 0 5 (180153353839795) true = box21995_15_gram177_right := by decide +kernel

private def box21995_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram177_left.bind (run row21995Orientation.signs 32 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b260b2a6b0b690a08782b390838253a8b260b270527532813271327321b69071203210738598b382b380b3908382538053a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram178_run0 : Option (Grid 12) := box21995_15_gram178_run0Rows.map Grid.ofRows
private theorem box21995_15_gram178_run0_eq : (box21995_15_gram177_left.bind (run row21995Orientation.signs 32 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b260b2a6b0b690a08782b390838253a8b260b270527532813271327321b69071203210738598b382b380b3908382538053a0b260b2b351b251b051325021505310)) = box21995_15_gram178_run0 := by decide +kernel

private def box21995_15_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram178_run0.bind (run row21995Orientation.signs 32 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b2))).map Grid.toRows)
private def box21995_15_gram178_run32 : Option (Grid 12) := box21995_15_gram178_run32Rows.map Grid.ofRows
private theorem box21995_15_gram178_run32_eq : (box21995_15_gram178_run0.bind (run row21995Orientation.signs 32 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b2)) = box21995_15_gram178_run32 := by decide +kernel

private def box21995_15_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram178_run32.bind (run row21995Orientation.signs 27 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087))).map Grid.toRows)
private def box21995_15_gram178_run64 : Option (Grid 12) := box21995_15_gram178_run64Rows.map Grid.ofRows
private theorem box21995_15_gram178_run64_eq : (box21995_15_gram178_run32.bind (run row21995Orientation.signs 27 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087)) = box21995_15_gram178_run64 := by decide +kernel

private theorem box21995_15_gram178_run : box21995_15_gram177_left.bind (run row21995Orientation.signs 91 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b260b2a6b0b690a08782b390838253a8b260b270527532813271327321b69071203210738598b382b380b3908382538053a0b260b2b351b251b051325021505310) = box21995_15_gram178_run64 :=
  run_from_eq row21995Orientation.signs 32 59 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b260b2a6b0b690a08782b390838253a8b260b270527532813271327321b69071203210738598b382b380b3908382538053a0b260b2b351b251b051325021505310 box21995_15_gram178_run0_eq (run_from_eq row21995Orientation.signs 32 27 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b2 box21995_15_gram178_run32_eq (box21995_15_gram178_run64_eq))

private def box21995_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram178_run64 0 0 1 11 (96648066979359) false).map Grid.toRows)
private def box21995_15_gram178_left : Option (Grid 12) := box21995_15_gram178_leftRows.map Grid.ofRows
private theorem box21995_15_gram178_left_eq : splitChild? row21995Orientation.signs box21995_15_gram178_run64 0 0 1 11 (96648066979359) false = box21995_15_gram178_left := by decide +kernel

private def box21995_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram178_run64 0 0 1 11 (96648066979359) true).map Grid.toRows)
private def box21995_15_gram178_right : Option (Grid 12) := box21995_15_gram178_rightRows.map Grid.ofRows
private theorem box21995_15_gram178_right_eq : splitChild? row21995Orientation.signs box21995_15_gram178_run64 0 0 1 11 (96648066979359) true = box21995_15_gram178_right := by decide +kernel

private def box21995_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram178_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa164908361b260b2a072a2b1a0b1b721a6b0a1b0b69071baa287a087a16498b382b380b361b260b2b732a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram179_run0 : Option (Grid 12) := box21995_15_gram179_run0Rows.map Grid.ofRows
private theorem box21995_15_gram179_run0_eq : (box21995_15_gram178_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa164908361b260b2a072a2b1a0b1b721a6b0a1b0b69071baa287a087a16498b382b380b361b260b2b732a8b1a0b1b351b251b051a6b0)) = box21995_15_gram179_run0 := by decide +kernel

private def box21995_15_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram179_run0.bind (run row21995Orientation.signs 2 0x71baa164))).map Grid.toRows)
private def box21995_15_gram179_run32 : Option (Grid 12) := box21995_15_gram179_run32Rows.map Grid.ofRows
private theorem box21995_15_gram179_run32_eq : (box21995_15_gram179_run0.bind (run row21995Orientation.signs 2 0x71baa164)) = box21995_15_gram179_run32 := by decide +kernel

private theorem box21995_15_gram179_run : box21995_15_gram178_left.bind (run row21995Orientation.signs 34 0x71baa16461b2b721a6b0b69071baa164908361b260b2a072a2b1a0b1b721a6b0a1b0b69071baa287a087a16498b382b380b361b260b2b732a8b1a0b1b351b251b051a6b0) = box21995_15_gram179_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x71baa16461b2b721a6b0b69071baa164908361b260b2a072a2b1a0b1b721a6b0a1b0b69071baa287a087a16498b382b380b361b260b2b732a8b1a0b1b351b251b051a6b0 box21995_15_gram179_run0_eq (box21995_15_gram179_run32_eq)

def box21995_15_gram179 : Tree 12 := .close 34 0x71baa16461b2b721a6b0b69071baa164908361b260b2a072a2b1a0b1b721a6b0a1b0b69071baa287a087a16498b382b380b361b260b2b732a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram179_checked : box21995_15_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram179_run (by decide +kernel)

private def box21995_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram178_right.bind (run row21995Orientation.signs 23 0x20a7a072a2b1a0b1a271705171baa16461b2b721a6b0b69071baa087a16480b361b260b2b732a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram180_run0 : Option (Grid 12) := box21995_15_gram180_run0Rows.map Grid.ofRows
private theorem box21995_15_gram180_run0_eq : (box21995_15_gram178_right.bind (run row21995Orientation.signs 23 0x20a7a072a2b1a0b1a271705171baa16461b2b721a6b0b69071baa087a16480b361b260b2b732a0b1b351b251b051)) = box21995_15_gram180_run0 := by decide +kernel

private theorem box21995_15_gram180_run : box21995_15_gram178_right.bind (run row21995Orientation.signs 23 0x20a7a072a2b1a0b1a271705171baa16461b2b721a6b0b69071baa087a16480b361b260b2b732a0b1b351b251b051) = box21995_15_gram180_run0 :=
  box21995_15_gram180_run0_eq

def box21995_15_gram180 : Tree 12 := .close 23 0x20a7a072a2b1a0b1a271705171baa16461b2b721a6b0b69071baa087a16480b361b260b2b732a0b1b351b251b051
private theorem box21995_15_gram180_checked : box21995_15_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram180_run (by decide +kernel)

def box21995_15_gram178 : Tree 12 := .split 91 0xa164a832a2b1a0b1a6b0a3b0a164a0b1a6b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a832a2b1a0b1a6b0a3b0a187a087a164a8327132a2b1a0b1a6b0a187a087a1647052a8327532a2b1a6b0a3b0b690a0b17385a16461b260b27532a6b0a0b1b690a3b8a187a0877385a164a8b261b260b2a6b0b690a08782b390838253a8b260b270527532813271327321b69071203210738598b382b380b3908382538053a0b260b2b351b251b051325021505310 1 11 (96648066979359) box21995_15_gram179 box21995_15_gram180
private theorem box21995_15_gram178_checked : box21995_15_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram178_run box21995_15_gram178_left_eq box21995_15_gram178_right_eq box21995_15_gram179_checked box21995_15_gram180_checked

private def box21995_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram177_right.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b390838253a8b261b27321a6b0b69071203210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram181_run0 : Option (Grid 12) := box21995_15_gram181_run0Rows.map Grid.ofRows
private theorem box21995_15_gram181_run0_eq : (box21995_15_gram177_right.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b390838253a8b261b27321a6b0b69071203210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_15_gram181_run0 := by decide +kernel

private def box21995_15_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram181_run0.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0))).map Grid.toRows)
private def box21995_15_gram181_run32 : Option (Grid 12) := box21995_15_gram181_run32Rows.map Grid.ofRows
private theorem box21995_15_gram181_run32_eq : (box21995_15_gram181_run0.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0)) = box21995_15_gram181_run32 := by decide +kernel

private def box21995_15_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram181_run32.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385))).map Grid.toRows)
private def box21995_15_gram181_run64 : Option (Grid 12) := box21995_15_gram181_run64Rows.map Grid.ofRows
private theorem box21995_15_gram181_run64_eq : (box21995_15_gram181_run32.bind (run row21995Orientation.signs 32 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385)) = box21995_15_gram181_run64 := by decide +kernel

private def box21995_15_gram181_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram181_run64.bind (run row21995Orientation.signs 7 0x71baa164a0b1b721a6b071baa164))).map Grid.toRows)
private def box21995_15_gram181_run96 : Option (Grid 12) := box21995_15_gram181_run96Rows.map Grid.ofRows
private theorem box21995_15_gram181_run96_eq : (box21995_15_gram181_run64.bind (run row21995Orientation.signs 7 0x71baa164a0b1b721a6b071baa164)) = box21995_15_gram181_run96 := by decide +kernel

private theorem box21995_15_gram181_run : box21995_15_gram177_right.bind (run row21995Orientation.signs 103 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b390838253a8b261b27321a6b0b69071203210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_15_gram181_run96 :=
  run_from_eq row21995Orientation.signs 32 71 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b390838253a8b261b27321a6b0b69071203210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_15_gram181_run0_eq (run_from_eq row21995Orientation.signs 32 39 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0 box21995_15_gram181_run32_eq (run_from_eq row21995Orientation.signs 32 7 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385 box21995_15_gram181_run64_eq (box21995_15_gram181_run96_eq)))

private def box21995_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram181_run96 0 0 1 11 (96648066979359) false).map Grid.toRows)
private def box21995_15_gram181_left : Option (Grid 12) := box21995_15_gram181_leftRows.map Grid.ofRows
private theorem box21995_15_gram181_left_eq : splitChild? row21995Orientation.signs box21995_15_gram181_run96 0 0 1 11 (96648066979359) false = box21995_15_gram181_left := by decide +kernel

private def box21995_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram181_run96 0 0 1 11 (96648066979359) true).map Grid.toRows)
private def box21995_15_gram181_right : Option (Grid 12) := box21995_15_gram181_rightRows.map Grid.ofRows
private theorem box21995_15_gram181_right_eq : splitChild? row21995Orientation.signs box21995_15_gram181_run96 0 0 1 11 (96648066979359) true = box21995_15_gram181_right := by decide +kernel

private def box21995_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram181_left.bind (run row21995Orientation.signs 32 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071baa3b873b8a16482b3908361b260b2a0728132a2b1a0b1b721a6b0b690b31071baa287a187a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721a6b0))).map Grid.toRows)
private def box21995_15_gram182_run0 : Option (Grid 12) := box21995_15_gram182_run0Rows.map Grid.ofRows
private theorem box21995_15_gram182_run0_eq : (box21995_15_gram181_left.bind (run row21995Orientation.signs 32 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071baa3b873b8a16482b3908361b260b2a0728132a2b1a0b1b721a6b0b690b31071baa287a187a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721a6b0)) = box21995_15_gram182_run0 := by decide +kernel

private def box21995_15_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram182_run0.bind (run row21995Orientation.signs 20 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071ba))).map Grid.toRows)
private def box21995_15_gram182_run32 : Option (Grid 12) := box21995_15_gram182_run32Rows.map Grid.ofRows
private theorem box21995_15_gram182_run32_eq : (box21995_15_gram182_run0.bind (run row21995Orientation.signs 20 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071ba)) = box21995_15_gram182_run32 := by decide +kernel

private theorem box21995_15_gram182_run : box21995_15_gram181_left.bind (run row21995Orientation.signs 52 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071baa3b873b8a16482b3908361b260b2a0728132a2b1a0b1b721a6b0b690b31071baa287a187a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721a6b0) = box21995_15_gram182_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071baa3b873b8a16482b3908361b260b2a0728132a2b1a0b1b721a6b0b690b31071baa287a187a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721a6b0 box21995_15_gram182_run0_eq (box21995_15_gram182_run32_eq)

def box21995_15_gram182 : Tree 12 := .close 52 0x71b571a5a164b78361b2b382a5327532a5b175b1a2b1b7a1a371a27182717321a6b0a1b0b69071baa3b873b8a16482b3908361b260b2a0728132a2b1a0b1b721a6b0b690b31071baa287a187a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721a6b0
private theorem box21995_15_gram182_checked : box21995_15_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram181_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram182_run (by decide +kernel)

private def box21995_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram181_right.bind (run row21995Orientation.signs 28 0x753275b1b7a1a1b071ba73b8a16461b2a072b721a6b0b690b31071baa287a087a16482b380b361b260b2a8b1a2b1a0b1b351b251b051b721))).map Grid.toRows)
private def box21995_15_gram183_run0 : Option (Grid 12) := box21995_15_gram183_run0Rows.map Grid.ofRows
private theorem box21995_15_gram183_run0_eq : (box21995_15_gram181_right.bind (run row21995Orientation.signs 28 0x753275b1b7a1a1b071ba73b8a16461b2a072b721a6b0b690b31071baa287a087a16482b380b361b260b2a8b1a2b1a0b1b351b251b051b721)) = box21995_15_gram183_run0 := by decide +kernel

private theorem box21995_15_gram183_run : box21995_15_gram181_right.bind (run row21995Orientation.signs 28 0x753275b1b7a1a1b071ba73b8a16461b2a072b721a6b0b690b31071baa287a087a16482b380b361b260b2a8b1a2b1a0b1b351b251b051b721) = box21995_15_gram183_run0 :=
  box21995_15_gram183_run0_eq

def box21995_15_gram183 : Tree 12 := .close 28 0x753275b1b7a1a1b071ba73b8a16461b2a072b721a6b0b690b31071baa287a087a16482b380b361b260b2a8b1a2b1a0b1b351b251b051b721
private theorem box21995_15_gram183_checked : box21995_15_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram181_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram183_run (by decide +kernel)

def box21995_15_gram181 : Tree 12 := .split 103 0x71baa164a0b1b721a6b071baa164a0b1b721a6b071baa164a0b1b721a6b071baa187a164a0b1a6b0a164a832b732a2b1a0b1a6b0a3b0a0877385a1647052a8327532a0b1a6b0a3b0a187a0877385a16461b27052a83275327132a0b1a6b0a3b0b6907385a16461b260b2a0b1a6b0a164a2b3a0b1a6b0b690a3b8a087a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b390838253a8b261b27321a6b0b69071203210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 1 11 (96648066979359) box21995_15_gram182 box21995_15_gram183
private theorem box21995_15_gram181_checked : box21995_15_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram177_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram181_run box21995_15_gram181_left_eq box21995_15_gram181_right_eq box21995_15_gram182_checked box21995_15_gram183_checked

def box21995_15_gram177 : Tree 12 := .split 2 0xb690b051 0 5 (180153353839795) box21995_15_gram178 box21995_15_gram181
private theorem box21995_15_gram177_checked : box21995_15_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram176_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram177_run box21995_15_gram177_left_eq box21995_15_gram177_right_eq box21995_15_gram178_checked box21995_15_gram181_checked

private def box21995_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram176_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_15_gram184_run0 : Option (Grid 12) := box21995_15_gram184_run0Rows.map Grid.ofRows
private theorem box21995_15_gram184_run0_eq : (box21995_15_gram176_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_15_gram184_run0 := by decide +kernel

private theorem box21995_15_gram184_run : box21995_15_gram176_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_15_gram184_run0 :=
  box21995_15_gram184_run0_eq

private def box21995_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram184_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram184_left : Option (Grid 12) := box21995_15_gram184_leftRows.map Grid.ofRows
private theorem box21995_15_gram184_left_eq : splitChild? row21995Orientation.signs box21995_15_gram184_run0 0 0 0 5 (180153353839795) false = box21995_15_gram184_left := by decide +kernel

private def box21995_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram184_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram184_right : Option (Grid 12) := box21995_15_gram184_rightRows.map Grid.ofRows
private theorem box21995_15_gram184_right_eq : splitChild? row21995Orientation.signs box21995_15_gram184_run0 0 0 0 5 (180153353839795) true = box21995_15_gram184_right := by decide +kernel

private def box21995_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram184_left.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187a087a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram185_run0 : Option (Grid 12) := box21995_15_gram185_run0Rows.map Grid.ofRows
private theorem box21995_15_gram185_run0_eq : (box21995_15_gram184_left.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187a087a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310)) = box21995_15_gram185_run0 := by decide +kernel

private def box21995_15_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram185_run0.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187))).map Grid.toRows)
private def box21995_15_gram185_run32 : Option (Grid 12) := box21995_15_gram185_run32Rows.map Grid.ofRows
private theorem box21995_15_gram185_run32_eq : (box21995_15_gram185_run0.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187)) = box21995_15_gram185_run32 := by decide +kernel

private def box21995_15_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram185_run32.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532))).map Grid.toRows)
private def box21995_15_gram185_run64 : Option (Grid 12) := box21995_15_gram185_run64Rows.map Grid.ofRows
private theorem box21995_15_gram185_run64_eq : (box21995_15_gram185_run32.bind (run row21995Orientation.signs 32 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532)) = box21995_15_gram185_run64 := by decide +kernel

private def box21995_15_gram185_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram185_run64.bind (run row21995Orientation.signs 16 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0))).map Grid.toRows)
private def box21995_15_gram185_run96 : Option (Grid 12) := box21995_15_gram185_run96Rows.map Grid.ofRows
private theorem box21995_15_gram185_run96_eq : (box21995_15_gram185_run64.bind (run row21995Orientation.signs 16 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0)) = box21995_15_gram185_run96 := by decide +kernel

private theorem box21995_15_gram185_run : box21995_15_gram184_left.bind (run row21995Orientation.signs 112 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187a087a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310) = box21995_15_gram185_run96 :=
  run_from_eq row21995Orientation.signs 32 80 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187a087a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310 box21995_15_gram185_run0_eq (run_from_eq row21995Orientation.signs 32 48 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187 box21995_15_gram185_run32_eq (run_from_eq row21995Orientation.signs 32 16 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532 box21995_15_gram185_run64_eq (box21995_15_gram185_run96_eq)))

private def box21995_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram185_run96 0 0 1 11 (101989802581419) false).map Grid.toRows)
private def box21995_15_gram185_left : Option (Grid 12) := box21995_15_gram185_leftRows.map Grid.ofRows
private theorem box21995_15_gram185_left_eq : splitChild? row21995Orientation.signs box21995_15_gram185_run96 0 0 1 11 (101989802581419) false = box21995_15_gram185_left := by decide +kernel

private def box21995_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram185_run96 0 0 1 11 (101989802581419) true).map Grid.toRows)
private def box21995_15_gram185_right : Option (Grid 12) := box21995_15_gram185_rightRows.map Grid.ofRows
private theorem box21995_15_gram185_right_eq : splitChild? row21995Orientation.signs box21995_15_gram185_run96 0 0 1 11 (101989802581419) true = box21995_15_gram185_right := by decide +kernel

private def box21995_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram185_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa087a16480b3908361b260b2a832b732a0b1a6b0a3b0b690b310a0877385a16498b385b380b361b260b2a832a2b1a0b1b351b251b051a6b0a3b0a1b0b310))).map Grid.toRows)
private def box21995_15_gram186_run0 : Option (Grid 12) := box21995_15_gram186_run0Rows.map Grid.ofRows
private theorem box21995_15_gram186_run0_eq : (box21995_15_gram185_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa087a16480b3908361b260b2a832b732a0b1a6b0a3b0b690b310a0877385a16498b385b380b361b260b2a832a2b1a0b1b351b251b051a6b0a3b0a1b0b310)) = box21995_15_gram186_run0 := by decide +kernel

private def box21995_15_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram186_run0.bind (run row21995Orientation.signs 6 0x71baa16461b2b721a6b0b690))).map Grid.toRows)
private def box21995_15_gram186_run32 : Option (Grid 12) := box21995_15_gram186_run32Rows.map Grid.ofRows
private theorem box21995_15_gram186_run32_eq : (box21995_15_gram186_run0.bind (run row21995Orientation.signs 6 0x71baa16461b2b721a6b0b690)) = box21995_15_gram186_run32 := by decide +kernel

private theorem box21995_15_gram186_run : box21995_15_gram185_left.bind (run row21995Orientation.signs 38 0x71baa16461b2b721a6b0b69071baa087a16480b3908361b260b2a832b732a0b1a6b0a3b0b690b310a0877385a16498b385b380b361b260b2a832a2b1a0b1b351b251b051a6b0a3b0a1b0b310) = box21995_15_gram186_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x71baa16461b2b721a6b0b69071baa087a16480b3908361b260b2a832b732a0b1a6b0a3b0b690b310a0877385a16498b385b380b361b260b2a832a2b1a0b1b351b251b051a6b0a3b0a1b0b310 box21995_15_gram186_run0_eq (box21995_15_gram186_run32_eq)

def box21995_15_gram186 : Tree 12 := .close 38 0x71baa16461b2b721a6b0b69071baa087a16480b3908361b260b2a832b732a0b1a6b0a3b0b690b310a0877385a16498b385b380b361b260b2a832a2b1a0b1b351b251b051a6b0a3b0a1b0b310
private theorem box21995_15_gram186_checked : box21995_15_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram186_run (by decide +kernel)

private def box21995_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram185_right.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a16461b27051b721a6b0b69071baa087a16480b3908361b260b2a832b732a6b0a3b0b690b310a087738598b385b380b360b2a832a2b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram187_run0 : Option (Grid 12) := box21995_15_gram187_run0Rows.map Grid.ofRows
private theorem box21995_15_gram187_run0_eq : (box21995_15_gram185_right.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a16461b27051b721a6b0b69071baa087a16480b3908361b260b2a832b732a6b0a3b0b690b310a087738598b385b380b360b2a832a2b1a0b1b351b251b051)) = box21995_15_gram187_run0 := by decide +kernel

private def box21995_15_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram187_run0.bind (run row21995Orientation.signs 3 0x7321731071ba))).map Grid.toRows)
private def box21995_15_gram187_run32 : Option (Grid 12) := box21995_15_gram187_run32Rows.map Grid.ofRows
private theorem box21995_15_gram187_run32_eq : (box21995_15_gram187_run0.bind (run row21995Orientation.signs 3 0x7321731071ba)) = box21995_15_gram187_run32 := by decide +kernel

private theorem box21995_15_gram187_run : box21995_15_gram185_right.bind (run row21995Orientation.signs 35 0x7321731071ba73b8a16461b27051b721a6b0b69071baa087a16480b3908361b260b2a832b732a6b0a3b0b690b310a087738598b385b380b360b2a832a2b1a0b1b351b251b051) = box21995_15_gram187_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x7321731071ba73b8a16461b27051b721a6b0b69071baa087a16480b3908361b260b2a832b732a6b0a3b0b690b310a087738598b385b380b360b2a832a2b1a0b1b351b251b051 box21995_15_gram187_run0_eq (box21995_15_gram187_run32_eq)

def box21995_15_gram187 : Tree 12 := .close 35 0x7321731071ba73b8a16461b27051b721a6b0b69071baa087a16480b3908361b260b2a832b732a6b0a3b0b690b310a087738598b385b380b360b2a832a2b1a0b1b351b251b051
private theorem box21995_15_gram187_checked : box21995_15_gram187.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram187_run (by decide +kernel)

def box21995_15_gram185 : Tree 12 := .split 112 0xa087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a164a832a2b1a0b1a6b0a3b0a1b0a087a16461b2a832a2b1a0b1a6b0a3b0a1b0b690a3b8a087a164a8b261b260b2a0b1a6b0b690a16461b260b270527532a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b07385a164a0b1a6b0b690a087a16461b260b270527532a0b1a6b07385a164a0b1a6b0a1b0b690a187a087a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310 1 11 (101989802581419) box21995_15_gram186 box21995_15_gram187
private theorem box21995_15_gram185_checked : box21995_15_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram185_run box21995_15_gram185_left_eq box21995_15_gram185_right_eq box21995_15_gram186_checked box21995_15_gram187_checked

private def box21995_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram184_right.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram188_run0 : Option (Grid 12) := box21995_15_gram188_run0Rows.map Grid.ofRows
private theorem box21995_15_gram188_run0_eq : (box21995_15_gram184_right.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310)) = box21995_15_gram188_run0 := by decide +kernel

private def box21995_15_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_run0.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a087))).map Grid.toRows)
private def box21995_15_gram188_run32 : Option (Grid 12) := box21995_15_gram188_run32Rows.map Grid.ofRows
private theorem box21995_15_gram188_run32_eq : (box21995_15_gram188_run0.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a087)) = box21995_15_gram188_run32 := by decide +kernel

private def box21995_15_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_run32.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0))).map Grid.toRows)
private def box21995_15_gram188_run64 : Option (Grid 12) := box21995_15_gram188_run64Rows.map Grid.ofRows
private theorem box21995_15_gram188_run64_eq : (box21995_15_gram188_run32.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0)) = box21995_15_gram188_run64 := by decide +kernel

private def box21995_15_gram188_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_run64.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087))).map Grid.toRows)
private def box21995_15_gram188_run96 : Option (Grid 12) := box21995_15_gram188_run96Rows.map Grid.ofRows
private theorem box21995_15_gram188_run96_eq : (box21995_15_gram188_run64.bind (run row21995Orientation.signs 32 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087)) = box21995_15_gram188_run96 := by decide +kernel

private def box21995_15_gram188_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_run96.bind (run row21995Orientation.signs 4 0x71baa087a1648132))).map Grid.toRows)
private def box21995_15_gram188_run128 : Option (Grid 12) := box21995_15_gram188_run128Rows.map Grid.ofRows
private theorem box21995_15_gram188_run128_eq : (box21995_15_gram188_run96.bind (run row21995Orientation.signs 4 0x71baa087a1648132)) = box21995_15_gram188_run128 := by decide +kernel

private theorem box21995_15_gram188_run : box21995_15_gram184_right.bind (run row21995Orientation.signs 132 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310) = box21995_15_gram188_run128 :=
  run_from_eq row21995Orientation.signs 32 100 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310 box21995_15_gram188_run0_eq (run_from_eq row21995Orientation.signs 32 68 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a087 box21995_15_gram188_run32_eq (run_from_eq row21995Orientation.signs 32 36 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0 box21995_15_gram188_run64_eq (run_from_eq row21995Orientation.signs 32 4 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087 box21995_15_gram188_run96_eq (box21995_15_gram188_run128_eq))))

private def box21995_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram188_run128 0 0 1 11 (101989802581419) false).map Grid.toRows)
private def box21995_15_gram188_left : Option (Grid 12) := box21995_15_gram188_leftRows.map Grid.ofRows
private theorem box21995_15_gram188_left_eq : splitChild? row21995Orientation.signs box21995_15_gram188_run128 0 0 1 11 (101989802581419) false = box21995_15_gram188_left := by decide +kernel

private def box21995_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram188_run128 0 0 1 11 (101989802581419) true).map Grid.toRows)
private def box21995_15_gram188_right : Option (Grid 12) := box21995_15_gram188_rightRows.map Grid.ofRows
private theorem box21995_15_gram188_right_eq : splitChild? row21995Orientation.signs box21995_15_gram188_run128 0 0 1 11 (101989802581419) true = box21995_15_gram188_right := by decide +kernel

private def box21995_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_left.bind (run row21995Orientation.signs 20 0xb0838073b382735275b1b7818271b31071ba73b8a16482b361b281328271b351b251b051b721a6b0))).map Grid.toRows)
private def box21995_15_gram189_run0 : Option (Grid 12) := box21995_15_gram189_run0Rows.map Grid.ofRows
private theorem box21995_15_gram189_run0_eq : (box21995_15_gram188_left.bind (run row21995Orientation.signs 20 0xb0838073b382735275b1b7818271b31071ba73b8a16482b361b281328271b351b251b051b721a6b0)) = box21995_15_gram189_run0 := by decide +kernel

private theorem box21995_15_gram189_run : box21995_15_gram188_left.bind (run row21995Orientation.signs 20 0xb0838073b382735275b1b7818271b31071ba73b8a16482b361b281328271b351b251b051b721a6b0) = box21995_15_gram189_run0 :=
  box21995_15_gram189_run0_eq

def box21995_15_gram189 : Tree 12 := .close 20 0xb0838073b382735275b1b7818271b31071ba73b8a16482b361b281328271b351b251b051b721a6b0
private theorem box21995_15_gram189_checked : box21995_15_gram189.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram188_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram189_run (by decide +kernel)

private def box21995_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram188_right.bind (run row21995Orientation.signs 16 0xb283b253b3828271b31071baa16482b361b281328271b351b251b051b721a6b0))).map Grid.toRows)
private def box21995_15_gram190_run0 : Option (Grid 12) := box21995_15_gram190_run0Rows.map Grid.ofRows
private theorem box21995_15_gram190_run0_eq : (box21995_15_gram188_right.bind (run row21995Orientation.signs 16 0xb283b253b3828271b31071baa16482b361b281328271b351b251b051b721a6b0)) = box21995_15_gram190_run0 := by decide +kernel

private theorem box21995_15_gram190_run : box21995_15_gram188_right.bind (run row21995Orientation.signs 16 0xb283b253b3828271b31071baa16482b361b281328271b351b251b051b721a6b0) = box21995_15_gram190_run0 :=
  box21995_15_gram190_run0_eq

def box21995_15_gram190 : Tree 12 := .close 16 0xb283b253b3828271b31071baa16482b361b281328271b351b251b051b721a6b0
private theorem box21995_15_gram190_checked : box21995_15_gram190.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram188_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram190_run (by decide +kernel)

def box21995_15_gram188 : Tree 12 := .split 132 0x71baa087a1648132a0b182717051b721a6b071baa087a1647532a0b17051b7217321a6b071ba73b8a164a0b1b721a6b071baa087a16461b2a832a0b1b721a6b0a3b0b69071baa087a16461b260b2a832b732a2b1a0b1a6b0a3b0a1b0b690a0877385a16461b260b2a832a2b1a0b1a6b0a3b0a1b0b690a087a16460b27052a8327532a2b1a0b1a6b0a3b0a1b0a16461b2a0b1a6b0b690a0877385a16461b260b270527532a0b1a6b0b690a3b8a0877385a164a8b261b260b2705275328132a0b1a6b0b690a187a0877385a16482b38253a8b261b260b2705275327321a6b0b69071203210a087738582b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310 1 11 (101989802581419) box21995_15_gram189 box21995_15_gram190
private theorem box21995_15_gram188_checked : box21995_15_gram188.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram184_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram188_run box21995_15_gram188_left_eq box21995_15_gram188_right_eq box21995_15_gram189_checked box21995_15_gram190_checked

def box21995_15_gram184 : Tree 12 := .split 2 0xb690b051 0 5 (180153353839795) box21995_15_gram185 box21995_15_gram188
private theorem box21995_15_gram184_checked : box21995_15_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram176_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram184_run box21995_15_gram184_left_eq box21995_15_gram184_right_eq box21995_15_gram185_checked box21995_15_gram188_checked

def box21995_15_gram176 : Tree 12 := .split 9 0x738575327032321073859083805321505310 1 11 (99318934780389) box21995_15_gram177 box21995_15_gram184
theorem box21995_15_gram176_checked : box21995_15_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram175_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram176_run box21995_15_gram176_left_eq box21995_15_gram176_right_eq box21995_15_gram177_checked box21995_15_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
