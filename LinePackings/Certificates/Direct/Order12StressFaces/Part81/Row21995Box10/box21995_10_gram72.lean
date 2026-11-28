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
private theorem box21995_10_gram72_run : box21995_10_gram60_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram60_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram60_right

private def box21995_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram60_right 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram72_left : Option (Grid 12) := box21995_10_gram72_leftRows.map Grid.ofRows
private theorem box21995_10_gram72_left_eq : splitChild? row21995Orientation.signs box21995_10_gram60_right 0 0 0 5 (197108018355788) false = box21995_10_gram72_left := by decide +kernel

private def box21995_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram60_right 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram72_right : Option (Grid 12) := box21995_10_gram72_rightRows.map Grid.ofRows
private theorem box21995_10_gram72_right_eq : splitChild? row21995Orientation.signs box21995_10_gram60_right 0 0 0 5 (197108018355788) true = box21995_10_gram72_right := by decide +kernel

private def box21995_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram72_left.bind (run row21995Orientation.signs 3 0x325021505310))).map Grid.toRows)
private def box21995_10_gram73_run0 : Option (Grid 12) := box21995_10_gram73_run0Rows.map Grid.ofRows
private theorem box21995_10_gram73_run0_eq : (box21995_10_gram72_left.bind (run row21995Orientation.signs 3 0x325021505310)) = box21995_10_gram73_run0 := by decide +kernel

private theorem box21995_10_gram73_run : box21995_10_gram72_left.bind (run row21995Orientation.signs 3 0x325021505310) = box21995_10_gram73_run0 :=
  box21995_10_gram73_run0_eq

private def box21995_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram73_run0 0 0 1 11 (86665350417711) false).map Grid.toRows)
private def box21995_10_gram73_left : Option (Grid 12) := box21995_10_gram73_leftRows.map Grid.ofRows
private theorem box21995_10_gram73_left_eq : splitChild? row21995Orientation.signs box21995_10_gram73_run0 0 0 1 11 (86665350417711) false = box21995_10_gram73_left := by decide +kernel

private def box21995_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram73_run0 0 0 1 11 (86665350417711) true).map Grid.toRows)
private def box21995_10_gram73_right : Option (Grid 12) := box21995_10_gram73_rightRows.map Grid.ofRows
private theorem box21995_10_gram73_right_eq : splitChild? row21995Orientation.signs box21995_10_gram73_run0 0 0 1 11 (86665350417711) true = box21995_10_gram73_right := by decide +kernel

private def box21995_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram73_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051))).map Grid.toRows)
private def box21995_10_gram74_run0 : Option (Grid 12) := box21995_10_gram74_run0Rows.map Grid.ofRows
private theorem box21995_10_gram74_run0_eq : (box21995_10_gram73_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051)) = box21995_10_gram74_run0 := by decide +kernel

private theorem box21995_10_gram74_run : box21995_10_gram73_left.bind (run row21995Orientation.signs 8 0xa3b898b3a8b2b310825385b1b251b051) = box21995_10_gram74_run0 :=
  box21995_10_gram74_run0_eq

private def box21995_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram74_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram74_left : Option (Grid 12) := box21995_10_gram74_leftRows.map Grid.ofRows
private theorem box21995_10_gram74_left_eq : splitChild? row21995Orientation.signs box21995_10_gram74_run0 0 0 0 5 (191736188476295) false = box21995_10_gram74_left := by decide +kernel

private def box21995_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram74_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram74_right : Option (Grid 12) := box21995_10_gram74_rightRows.map Grid.ofRows
private theorem box21995_10_gram74_right_eq : splitChild? row21995Orientation.signs box21995_10_gram74_run0 0 0 0 5 (191736188476295) true = box21995_10_gram74_right := by decide +kernel

private def box21995_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram74_left.bind (run row21995Orientation.signs 32 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b091b061b0b6909460a3b8a164a2b3a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram75_run0 : Option (Grid 12) := box21995_10_gram75_run0Rows.map Grid.ofRows
private theorem box21995_10_gram75_run0_eq : (box21995_10_gram74_left.bind (run row21995Orientation.signs 32 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b091b061b0b6909460a3b8a164a2b3a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310)) = box21995_10_gram75_run0 := by decide +kernel

private def box21995_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram75_run0.bind (run row21995Orientation.signs 26 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b0))).map Grid.toRows)
private def box21995_10_gram75_run32 : Option (Grid 12) := box21995_10_gram75_run32Rows.map Grid.ofRows
private theorem box21995_10_gram75_run32_eq : (box21995_10_gram75_run0.bind (run row21995Orientation.signs 26 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b0)) = box21995_10_gram75_run32 := by decide +kernel

private theorem box21995_10_gram75_run : box21995_10_gram74_left.bind (run row21995Orientation.signs 58 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b091b061b0b6909460a3b8a164a2b3a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310) = box21995_10_gram75_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b091b061b0b6909460a3b8a164a2b3a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310 box21995_10_gram75_run0_eq (box21995_10_gram75_run32_eq)

def box21995_10_gram75 : Tree 12 := .close 58 0x219691a461a492a392838253a6b19460a3b8a1b861a4a16440b1b4a1a891a321a6b0b460a1b8a164a2b3a0b3a132a0b14091a6b091b061b0b6909460a3b8a164a2b3a0b39083a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b2b351b251b051325021505310
private theorem box21995_10_gram75_checked : box21995_10_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram75_run (by decide +kernel)

private def box21995_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram74_right.bind (run row21995Orientation.signs 32 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690b4909460a1b8a16498b3a2b3a0b39083a132a6b061b0b690b7207120b310a3b898b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram76_run0 : Option (Grid 12) := box21995_10_gram76_run0Rows.map Grid.ofRows
private theorem box21995_10_gram76_run0_eq : (box21995_10_gram74_right.bind (run row21995Orientation.signs 32 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690b4909460a1b8a16498b3a2b3a0b39083a132a6b061b0b690b7207120b310a3b898b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_10_gram76_run0 := by decide +kernel

private def box21995_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram76_run0.bind (run row21995Orientation.signs 25 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690))).map Grid.toRows)
private def box21995_10_gram76_run32 : Option (Grid 12) := box21995_10_gram76_run32Rows.map Grid.ofRows
private theorem box21995_10_gram76_run32_eq : (box21995_10_gram76_run0.bind (run row21995Orientation.signs 25 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690)) = box21995_10_gram76_run32 := by decide +kernel

private theorem box21995_10_gram76_run : box21995_10_gram74_right.bind (run row21995Orientation.signs 57 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690b4909460a1b8a16498b3a2b3a0b39083a132a6b061b0b690b7207120b310a3b898b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_10_gram76_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690b4909460a1b8a16498b3a2b3a0b39083a132a6b061b0b690b7207120b310a3b898b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_10_gram76_run0_eq (box21995_10_gram76_run32_eq)

def box21995_10_gram76 : Tree 12 := .close 57 0xa072a271a051a531a231a3b8a1b871a4a164a5b1a821a321a6b061b0b690a094a164908374b1a0b140b1a6b061b0b4a0b690b4909460a1b8a16498b3a2b3a0b39083a132a6b061b0b690b7207120b310a3b898b3a2b3a0b3908382538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_10_gram76_checked : box21995_10_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram76_run (by decide +kernel)

def box21995_10_gram74 : Tree 12 := .split 8 0xa3b898b3a8b2b310825385b1b251b051 0 5 (191736188476295) box21995_10_gram75 box21995_10_gram76
private theorem box21995_10_gram74_checked : box21995_10_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram74_run box21995_10_gram74_left_eq box21995_10_gram74_right_eq box21995_10_gram75_checked box21995_10_gram76_checked

private def box21995_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram73_right.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_10_gram77_run0 : Option (Grid 12) := box21995_10_gram77_run0Rows.map Grid.ofRows
private theorem box21995_10_gram77_run0_eq : (box21995_10_gram73_right.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_10_gram77_run0 := by decide +kernel

private theorem box21995_10_gram77_run : box21995_10_gram73_right.bind (run row21995Orientation.signs 1 0x85b1) = box21995_10_gram77_run0 :=
  box21995_10_gram77_run0_eq

private def box21995_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram77_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram77_left : Option (Grid 12) := box21995_10_gram77_leftRows.map Grid.ofRows
private theorem box21995_10_gram77_left_eq : splitChild? row21995Orientation.signs box21995_10_gram77_run0 0 0 0 5 (191736188476295) false = box21995_10_gram77_left := by decide +kernel

private def box21995_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram77_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram77_right : Option (Grid 12) := box21995_10_gram77_rightRows.map Grid.ofRows
private theorem box21995_10_gram77_right_eq : splitChild? row21995Orientation.signs box21995_10_gram77_run0 0 0 0 5 (191736188476295) true = box21995_10_gram77_right := by decide +kernel

private def box21995_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram77_left.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0b6909460a3b8738598b3a0b380b390838253a8b27532a13270327120b3103210a3b8738598b382538053a8b2a3b2a0b27032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram78_run0 : Option (Grid 12) := box21995_10_gram78_run0Rows.map Grid.ofRows
private theorem box21995_10_gram78_run0_eq : (box21995_10_gram77_left.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0b6909460a3b8738598b3a0b380b390838253a8b27532a13270327120b3103210a3b8738598b382538053a8b2a3b2a0b27032a2b1b351b251b051325021505310)) = box21995_10_gram78_run0 := by decide +kernel

private def box21995_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram78_run0.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0))).map Grid.toRows)
private def box21995_10_gram78_run32 : Option (Grid 12) := box21995_10_gram78_run32Rows.map Grid.ofRows
private theorem box21995_10_gram78_run32_eq : (box21995_10_gram78_run0.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0)) = box21995_10_gram78_run32 := by decide +kernel

private def box21995_10_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram78_run32.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a164))).map Grid.toRows)
private def box21995_10_gram78_run64 : Option (Grid 12) := box21995_10_gram78_run64Rows.map Grid.ofRows
private theorem box21995_10_gram78_run64_eq : (box21995_10_gram78_run32.bind (run row21995Orientation.signs 32 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a164)) = box21995_10_gram78_run64 := by decide +kernel

private def box21995_10_gram78_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram78_run64.bind (run row21995Orientation.signs 12 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba))).map Grid.toRows)
private def box21995_10_gram78_run96 : Option (Grid 12) := box21995_10_gram78_run96Rows.map Grid.ofRows
private theorem box21995_10_gram78_run96_eq : (box21995_10_gram78_run64.bind (run row21995Orientation.signs 12 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba)) = box21995_10_gram78_run96 := by decide +kernel

private theorem box21995_10_gram78_run : box21995_10_gram77_left.bind (run row21995Orientation.signs 108 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0b6909460a3b8738598b3a0b380b390838253a8b27532a13270327120b3103210a3b8738598b382538053a8b2a3b2a0b27032a2b1b351b251b051325021505310) = box21995_10_gram78_run96 :=
  run_from_eq row21995Orientation.signs 32 76 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0b6909460a3b8738598b3a0b380b390838253a8b27532a13270327120b3103210a3b8738598b382538053a8b2a3b2a0b27032a2b1b351b251b051325021505310 box21995_10_gram78_run0_eq (run_from_eq row21995Orientation.signs 32 44 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0 box21995_10_gram78_run32_eq (run_from_eq row21995Orientation.signs 32 12 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a164 box21995_10_gram78_run64_eq (box21995_10_gram78_run96_eq)))

def box21995_10_gram78 : Tree 12 := .close 108 0xa06460b2a072a6b1a2b140b1b481a271b261b621b46084ba71a461a4a164a13284b174b1a2b140b1b4a18491a321a6b0b46084ba74baa3b8a1b8b7a8a287a164a0b3b732a8b1a0b1a8914051a690b460a3b8a0877385a1647052a8327532a13254b1a0b14091a6b0a3b0b46094607385a1647532a0b1a0914091a6b091b061b0b69094607385a164a2b3a0b3908375324091a6b091b061b0b6909460a3b8738598b3a0b380b390838253a8b27532a13270327120b3103210a3b8738598b382538053a8b2a3b2a0b27032a2b1b351b251b051325021505310
private theorem box21995_10_gram78_checked : box21995_10_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram78_run (by decide +kernel)

private def box21995_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram77_right.bind (run row21995Orientation.signs 32 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8a164a0b3a832a132a3b0a690a3b8a0b1a891a09140919460a164a6b091b061b0b690a2b3a0b3908382533210a3b898b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram79_run0 : Option (Grid 12) := box21995_10_gram79_run0Rows.map Grid.ofRows
private theorem box21995_10_gram79_run0_eq : (box21995_10_gram77_right.bind (run row21995Orientation.signs 32 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8a164a0b3a832a132a3b0a690a3b8a0b1a891a09140919460a164a6b091b061b0b690a2b3a0b3908382533210a3b898b38053a8b2a0b2b351b251b05121505310)) = box21995_10_gram79_run0 := by decide +kernel

private def box21995_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram79_run0.bind (run row21995Orientation.signs 27 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8))).map Grid.toRows)
private def box21995_10_gram79_run32 : Option (Grid 12) := box21995_10_gram79_run32Rows.map Grid.ofRows
private theorem box21995_10_gram79_run32_eq : (box21995_10_gram79_run0.bind (run row21995Orientation.signs 27 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8)) = box21995_10_gram79_run32 := by decide +kernel

private theorem box21995_10_gram79_run : box21995_10_gram77_right.bind (run row21995Orientation.signs 59 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8a164a0b3a832a132a3b0a690a3b8a0b1a891a09140919460a164a6b091b061b0b690a2b3a0b3908382533210a3b898b38053a8b2a0b2b351b251b05121505310) = box21995_10_gram79_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8a164a0b3a832a132a3b0a690a3b8a0b1a891a09140919460a164a6b091b061b0b690a2b3a0b3908382533210a3b898b38053a8b2a0b2b351b251b05121505310 box21995_10_gram79_run0_eq (box21995_10_gram79_run32_eq)

def box21995_10_gram79 : Tree 12 := .close 59 0x846286b182b142b18691b481b261b640864084ba81ba82a7a28761a4a2538253a8b1a5b185b140b1b4a1a321a690b46081baa3b8a1b8a164a0b3a832a132a3b0a690a3b8a0b1a891a09140919460a164a6b091b061b0b690a2b3a0b3908382533210a3b898b38053a8b2a0b2b351b251b05121505310
private theorem box21995_10_gram79_checked : box21995_10_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram79_run (by decide +kernel)

def box21995_10_gram77 : Tree 12 := .split 1 0x85b1 0 5 (191736188476295) box21995_10_gram78 box21995_10_gram79
private theorem box21995_10_gram77_checked : box21995_10_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram77_run box21995_10_gram77_left_eq box21995_10_gram77_right_eq box21995_10_gram78_checked box21995_10_gram79_checked

def box21995_10_gram73 : Tree 12 := .split 3 0x325021505310 1 11 (86665350417711) box21995_10_gram74 box21995_10_gram77
private theorem box21995_10_gram73_checked : box21995_10_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram73_run box21995_10_gram73_left_eq box21995_10_gram73_right_eq box21995_10_gram74_checked box21995_10_gram77_checked

private def box21995_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram72_right.bind (run row21995Orientation.signs 4 0x2153321021505310))).map Grid.toRows)
private def box21995_10_gram80_run0 : Option (Grid 12) := box21995_10_gram80_run0Rows.map Grid.ofRows
private theorem box21995_10_gram80_run0_eq : (box21995_10_gram72_right.bind (run row21995Orientation.signs 4 0x2153321021505310)) = box21995_10_gram80_run0 := by decide +kernel

private theorem box21995_10_gram80_run : box21995_10_gram72_right.bind (run row21995Orientation.signs 4 0x2153321021505310) = box21995_10_gram80_run0 :=
  box21995_10_gram80_run0_eq

private def box21995_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram80_run0 0 0 1 11 (86665350417711) false).map Grid.toRows)
private def box21995_10_gram80_left : Option (Grid 12) := box21995_10_gram80_leftRows.map Grid.ofRows
private theorem box21995_10_gram80_left_eq : splitChild? row21995Orientation.signs box21995_10_gram80_run0 0 0 1 11 (86665350417711) false = box21995_10_gram80_left := by decide +kernel

private def box21995_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram80_run0 0 0 1 11 (86665350417711) true).map Grid.toRows)
private def box21995_10_gram80_right : Option (Grid 12) := box21995_10_gram80_rightRows.map Grid.ofRows
private theorem box21995_10_gram80_right_eq : splitChild? row21995Orientation.signs box21995_10_gram80_run0 0 0 1 11 (86665350417711) true = box21995_10_gram80_right := by decide +kernel

private def box21995_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram80_left.bind (run row21995Orientation.signs 24 0x40b1b490b46040b1b490b46040b1b490b46040b1b46040b1b690b49094609083a3b898b38053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram81_run0 : Option (Grid 12) := box21995_10_gram81_run0Rows.map Grid.ofRows
private theorem box21995_10_gram81_run0_eq : (box21995_10_gram80_left.bind (run row21995Orientation.signs 24 0x40b1b490b46040b1b490b46040b1b490b46040b1b46040b1b690b49094609083a3b898b38053a8b285b1b351b251b051)) = box21995_10_gram81_run0 := by decide +kernel

private theorem box21995_10_gram81_run : box21995_10_gram80_left.bind (run row21995Orientation.signs 24 0x40b1b490b46040b1b490b46040b1b490b46040b1b46040b1b690b49094609083a3b898b38053a8b285b1b351b251b051) = box21995_10_gram81_run0 :=
  box21995_10_gram81_run0_eq

private def box21995_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram81_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram81_left : Option (Grid 12) := box21995_10_gram81_leftRows.map Grid.ofRows
private theorem box21995_10_gram81_left_eq : splitChild? row21995Orientation.signs box21995_10_gram81_run0 0 0 0 5 (202479848235281) false = box21995_10_gram81_left := by decide +kernel

private def box21995_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram81_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram81_right : Option (Grid 12) := box21995_10_gram81_rightRows.map Grid.ofRows
private theorem box21995_10_gram81_right_eq : splitChild? row21995Orientation.signs box21995_10_gram81_run0 0 0 0 5 (202479848235281) true = box21995_10_gram81_right := by decide +kernel

private def box21995_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram81_left.bind (run row21995Orientation.signs 32 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132703285b140b1a6b061b0b4a0b690b49094607120b3103210a3b898b3a2b3a0b3908381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310))).map Grid.toRows)
private def box21995_10_gram82_run0 : Option (Grid 12) := box21995_10_gram82_run0Rows.map Grid.ofRows
private theorem box21995_10_gram82_run0_eq : (box21995_10_gram81_left.bind (run row21995Orientation.signs 32 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132703285b140b1a6b061b0b4a0b690b49094607120b3103210a3b898b3a2b3a0b3908381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310)) = box21995_10_gram82_run0 := by decide +kernel

private def box21995_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram82_run0.bind (run row21995Orientation.signs 31 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132))).map Grid.toRows)
private def box21995_10_gram82_run32 : Option (Grid 12) := box21995_10_gram82_run32Rows.map Grid.ofRows
private theorem box21995_10_gram82_run32_eq : (box21995_10_gram82_run0.bind (run row21995Orientation.signs 31 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132)) = box21995_10_gram82_run32 := by decide +kernel

private theorem box21995_10_gram82_run : box21995_10_gram81_left.bind (run row21995Orientation.signs 63 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132703285b140b1a6b061b0b4a0b690b49094607120b3103210a3b898b3a2b3a0b3908381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310) = box21995_10_gram82_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132703285b140b1a6b061b0b4a0b690b49094607120b3103210a3b898b3a2b3a0b3908381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310 box21995_10_gram82_run0_eq (box21995_10_gram82_run32_eq)

def box21995_10_gram82 : Tree 12 := .close 63 0xa072a271a051a531a231a530a3b8a1b871a4a194a094a164a8b1a5b174b1a0b1a89191b061b0b4a0b690a6909460b720a1b8a16498b3a0b390838153a132703285b140b1a6b061b0b4a0b690b49094607120b3103210a3b898b3a2b3a0b3908381538053a8b2a3b2a0b2703240b1b351b251b051b490b460325021505310
private theorem box21995_10_gram82_checked : box21995_10_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram82_run (by decide +kernel)

private def box21995_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram81_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a0b39083815385b140b161b0b4a0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram83_run0 : Option (Grid 12) := box21995_10_gram83_run0Rows.map Grid.ofRows
private theorem box21995_10_gram83_run0_eq : (box21995_10_gram81_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a0b39083815385b140b161b0b4a0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310)) = box21995_10_gram83_run0 := by decide +kernel

private theorem box21995_10_gram83_run : box21995_10_gram81_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a0b39083815385b140b161b0b4a0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310) = box21995_10_gram83_run0 :=
  box21995_10_gram83_run0_eq

def box21995_10_gram83 : Tree 12 := .close 32 0xba41b4a0b4909460a1b8a164a0b39083815385b140b161b0b4a0b690a690b4909460a3b8a1b598b3a5b3a0b3908381538053a8b2a0b2b351b251b05121505310
private theorem box21995_10_gram83_checked : box21995_10_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram83_run (by decide +kernel)

def box21995_10_gram81 : Tree 12 := .split 24 0x40b1b490b46040b1b490b46040b1b490b46040b1b46040b1b690b49094609083a3b898b38053a8b285b1b351b251b051 0 5 (202479848235281) box21995_10_gram82 box21995_10_gram83
private theorem box21995_10_gram81_checked : box21995_10_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram81_run box21995_10_gram81_left_eq box21995_10_gram81_right_eq box21995_10_gram82_checked box21995_10_gram83_checked

private def box21995_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram80_right.bind (run row21995Orientation.signs 10 0xb6909083a3b898b38053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram84_run0 : Option (Grid 12) := box21995_10_gram84_run0Rows.map Grid.ofRows
private theorem box21995_10_gram84_run0_eq : (box21995_10_gram80_right.bind (run row21995Orientation.signs 10 0xb6909083a3b898b38053a8b285b1b351b251b051)) = box21995_10_gram84_run0 := by decide +kernel

private theorem box21995_10_gram84_run : box21995_10_gram80_right.bind (run row21995Orientation.signs 10 0xb6909083a3b898b38053a8b285b1b351b251b051) = box21995_10_gram84_run0 :=
  box21995_10_gram84_run0_eq

private def box21995_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram84_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram84_left : Option (Grid 12) := box21995_10_gram84_leftRows.map Grid.ofRows
private theorem box21995_10_gram84_left_eq : splitChild? row21995Orientation.signs box21995_10_gram84_run0 0 0 0 5 (202479848235281) false = box21995_10_gram84_left := by decide +kernel

private def box21995_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram84_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram84_right : Option (Grid 12) := box21995_10_gram84_rightRows.map Grid.ofRows
private theorem box21995_10_gram84_right_eq : splitChild? row21995Orientation.signs box21995_10_gram84_run0 0 0 0 5 (202479848235281) true = box21995_10_gram84_right := by decide +kernel

private def box21995_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram84_left.bind (run row21995Orientation.signs 32 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460946084baa16440b1a6b091b061b0b4a0b690a2b3a0b38493908340b1435143b0b46094603210a3b898b3a5b38053a8b2a0b254b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_10_gram85_run0 : Option (Grid 12) := box21995_10_gram85_run0Rows.map Grid.ofRows
private theorem box21995_10_gram85_run0_eq : (box21995_10_gram84_left.bind (run row21995Orientation.signs 32 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460946084baa16440b1a6b091b061b0b4a0b690a2b3a0b38493908340b1435143b0b46094603210a3b898b3a5b38053a8b2a0b254b1b351b251b051b46021505310)) = box21995_10_gram85_run0 := by decide +kernel

private def box21995_10_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram85_run0.bind (run row21995Orientation.signs 21 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460))).map Grid.toRows)
private def box21995_10_gram85_run32 : Option (Grid 12) := box21995_10_gram85_run32Rows.map Grid.ofRows
private theorem box21995_10_gram85_run32_eq : (box21995_10_gram85_run0.bind (run row21995Orientation.signs 21 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460)) = box21995_10_gram85_run32 := by decide +kernel

private theorem box21995_10_gram85_run : box21995_10_gram84_left.bind (run row21995Orientation.signs 53 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460946084baa16440b1a6b091b061b0b4a0b690a2b3a0b38493908340b1435143b0b46094603210a3b898b3a5b38053a8b2a0b254b1b351b251b051b46021505310) = box21995_10_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460946084baa16440b1a6b091b061b0b4a0b690a2b3a0b38493908340b1435143b0b46094603210a3b898b3a5b38053a8b2a0b254b1b351b251b051b46021505310 box21995_10_gram85_run0_eq (box21995_10_gram85_run32_eq)

def box21995_10_gram85 : Tree 12 := .close 53 0x219691a461a4a194a6909460a1b8a094a854928382538153a132a5b184b154b140b18491a091b4a0b460946084baa16440b1a6b091b061b0b4a0b690a2b3a0b38493908340b1435143b0b46094603210a3b898b3a5b38053a8b2a0b254b1b351b251b051b46021505310
private theorem box21995_10_gram85_checked : box21995_10_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram85_run (by decide +kernel)

private def box21995_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram84_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8b1a891a6b094b091b0b4a09460a1b8a164a0b390838153a13285b140b161b0b690a690b4909460a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_10_gram86_run0 : Option (Grid 12) := box21995_10_gram86_run0Rows.map Grid.ofRows
private theorem box21995_10_gram86_run0_eq : (box21995_10_gram84_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8b1a891a6b094b091b0b4a09460a1b8a164a0b390838153a13285b140b161b0b690a690b4909460a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b46021505310)) = box21995_10_gram86_run0 := by decide +kernel

private def box21995_10_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram86_run0.bind (run row21995Orientation.signs 10 0x853181baa1b8a194a164a8b1a891a6b094b091b0))).map Grid.toRows)
private def box21995_10_gram86_run32 : Option (Grid 12) := box21995_10_gram86_run32Rows.map Grid.ofRows
private theorem box21995_10_gram86_run32_eq : (box21995_10_gram86_run0.bind (run row21995Orientation.signs 10 0x853181baa1b8a194a164a8b1a891a6b094b091b0)) = box21995_10_gram86_run32 := by decide +kernel

private theorem box21995_10_gram86_run : box21995_10_gram84_right.bind (run row21995Orientation.signs 42 0x853181baa1b8a194a164a8b1a891a6b094b091b0b4a09460a1b8a164a0b390838153a13285b140b161b0b690a690b4909460a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b46021505310) = box21995_10_gram86_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x853181baa1b8a194a164a8b1a891a6b094b091b0b4a09460a1b8a164a0b390838153a13285b140b161b0b690a690b4909460a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b46021505310 box21995_10_gram86_run0_eq (box21995_10_gram86_run32_eq)

def box21995_10_gram86 : Tree 12 := .close 42 0x853181baa1b8a194a164a8b1a891a6b094b091b0b4a09460a1b8a164a0b390838153a13285b140b161b0b690a690b4909460a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b46021505310
private theorem box21995_10_gram86_checked : box21995_10_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram86_run (by decide +kernel)

def box21995_10_gram84 : Tree 12 := .split 10 0xb6909083a3b898b38053a8b285b1b351b251b051 0 5 (202479848235281) box21995_10_gram85 box21995_10_gram86
private theorem box21995_10_gram84_checked : box21995_10_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram84_run box21995_10_gram84_left_eq box21995_10_gram84_right_eq box21995_10_gram85_checked box21995_10_gram86_checked

def box21995_10_gram80 : Tree 12 := .split 4 0x2153321021505310 1 11 (86665350417711) box21995_10_gram81 box21995_10_gram84
private theorem box21995_10_gram80_checked : box21995_10_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram80_run box21995_10_gram80_left_eq box21995_10_gram80_right_eq box21995_10_gram81_checked box21995_10_gram84_checked

def box21995_10_gram72 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram73 box21995_10_gram80
theorem box21995_10_gram72_checked : box21995_10_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram72_run box21995_10_gram72_left_eq box21995_10_gram72_right_eq box21995_10_gram73_checked box21995_10_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
