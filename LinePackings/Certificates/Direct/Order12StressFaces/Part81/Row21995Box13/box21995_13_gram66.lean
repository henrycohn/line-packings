module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram56_right.bind (run row21995Orientation.signs 5 0x71207032321021505310))).map Grid.toRows)
private def box21995_13_gram66_run0 : Option (Grid 12) := box21995_13_gram66_run0Rows.map Grid.ofRows
private theorem box21995_13_gram66_run0_eq : (box21995_13_gram56_right.bind (run row21995Orientation.signs 5 0x71207032321021505310)) = box21995_13_gram66_run0 := by decide +kernel

private theorem box21995_13_gram66_run : box21995_13_gram56_right.bind (run row21995Orientation.signs 5 0x71207032321021505310) = box21995_13_gram66_run0 :=
  box21995_13_gram66_run0_eq

private def box21995_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram66_run0 0 0 1 11 (76916731102026) false).map Grid.toRows)
private def box21995_13_gram66_left : Option (Grid 12) := box21995_13_gram66_leftRows.map Grid.ofRows
private theorem box21995_13_gram66_left_eq : splitChild? row21995Orientation.signs box21995_13_gram66_run0 0 0 1 11 (76916731102026) false = box21995_13_gram66_left := by decide +kernel

private def box21995_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram66_run0 0 0 1 11 (76916731102026) true).map Grid.toRows)
private def box21995_13_gram66_right : Option (Grid 12) := box21995_13_gram66_rightRows.map Grid.ofRows
private theorem box21995_13_gram66_right_eq : splitChild? row21995Orientation.signs box21995_13_gram66_run0 0 0 1 11 (76916731102026) true = box21995_13_gram66_right := by decide +kernel

private def box21995_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram66_left.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_13_gram67_run0 : Option (Grid 12) := box21995_13_gram67_run0Rows.map Grid.ofRows
private theorem box21995_13_gram67_run0_eq : (box21995_13_gram66_left.bind (run row21995Orientation.signs 1 0xb310)) = box21995_13_gram67_run0 := by decide +kernel

private theorem box21995_13_gram67_run : box21995_13_gram66_left.bind (run row21995Orientation.signs 1 0xb310) = box21995_13_gram67_run0 :=
  box21995_13_gram67_run0_eq

private def box21995_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram67_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram67_left : Option (Grid 12) := box21995_13_gram67_leftRows.map Grid.ofRows
private theorem box21995_13_gram67_left_eq : splitChild? row21995Orientation.signs box21995_13_gram67_run0 0 0 0 5 (182108026146858) false = box21995_13_gram67_left := by decide +kernel

private def box21995_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram67_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram67_right : Option (Grid 12) := box21995_13_gram67_rightRows.map Grid.ofRows
private theorem box21995_13_gram67_right_eq : splitChild? row21995Orientation.signs box21995_13_gram67_run0 0 0 0 5 (182108026146858) true = box21995_13_gram67_right := by decide +kernel

private def box21995_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram67_left.bind (run row21995Orientation.signs 32 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164908340b1a6b091b061b0b4a0b690b4909460a1b898b39083a832a2b1a0b1b3103210a3b8a1b8a18798b382538053a8b2a3b2a0b27132b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram68_run0 : Option (Grid 12) := box21995_13_gram68_run0Rows.map Grid.ofRows
private theorem box21995_13_gram68_run0_eq : (box21995_13_gram67_left.bind (run row21995Orientation.signs 32 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164908340b1a6b091b061b0b4a0b690b4909460a1b898b39083a832a2b1a0b1b3103210a3b8a1b8a18798b382538053a8b2a3b2a0b27132b351b251b05121505310)) = box21995_13_gram68_run0 := by decide +kernel

private def box21995_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram68_run0.bind (run row21995Orientation.signs 32 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164))).map Grid.toRows)
private def box21995_13_gram68_run32 : Option (Grid 12) := box21995_13_gram68_run32Rows.map Grid.ofRows
private theorem box21995_13_gram68_run32_eq : (box21995_13_gram68_run0.bind (run row21995Orientation.signs 32 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164)) = box21995_13_gram68_run32 := by decide +kernel

private def box21995_13_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram68_run32.bind (run row21995Orientation.signs 6 0x632161206310321063b921b5))).map Grid.toRows)
private def box21995_13_gram68_run64 : Option (Grid 12) := box21995_13_gram68_run64Rows.map Grid.ofRows
private theorem box21995_13_gram68_run64_eq : (box21995_13_gram68_run32.bind (run row21995Orientation.signs 6 0x632161206310321063b921b5)) = box21995_13_gram68_run64 := by decide +kernel

private theorem box21995_13_gram68_run : box21995_13_gram67_left.bind (run row21995Orientation.signs 70 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164908340b1a6b091b061b0b4a0b690b4909460a1b898b39083a832a2b1a0b1b3103210a3b8a1b8a18798b382538053a8b2a3b2a0b27132b351b251b05121505310) = box21995_13_gram68_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164908340b1a6b091b061b0b4a0b690b4909460a1b898b39083a832a2b1a0b1b3103210a3b8a1b8a18798b382538053a8b2a3b2a0b27132b351b251b05121505310 box21995_13_gram68_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164 box21995_13_gram68_run32_eq (box21995_13_gram68_run64_eq))

def box21995_13_gram68 : Tree 12 := .close 70 0x632161206310321063b921b561b460b4b26442b140b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16440b18491a6b0b4a0b460946084baa8b1a0b140b1b4a161b0b690b460a164908340b1a6b091b061b0b4a0b690b4909460a1b898b39083a832a2b1a0b1b3103210a3b8a1b8a18798b382538053a8b2a3b2a0b27132b351b251b05121505310
private theorem box21995_13_gram68_checked : box21995_13_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram68_run (by decide +kernel)

private def box21995_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram67_right.bind (run row21995Orientation.signs 32 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493908340b14391a6b091b061b0b4a0b690b4909460a1b898b3908343a2a832a2b1a0b1b310a3b8a1b898b382538053a8b2a3b2a0b242b1b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram69_run0 : Option (Grid 12) := box21995_13_gram69_run0Rows.map Grid.ofRows
private theorem box21995_13_gram69_run0_eq : (box21995_13_gram67_right.bind (run row21995Orientation.signs 32 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493908340b14391a6b091b061b0b4a0b690b4909460a1b898b3908343a2a832a2b1a0b1b310a3b8a1b898b382538053a8b2a3b2a0b242b1b351b251b05121505310)) = box21995_13_gram69_run0 := by decide +kernel

private def box21995_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram69_run0.bind (run row21995Orientation.signs 17 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493))).map Grid.toRows)
private def box21995_13_gram69_run32 : Option (Grid 12) := box21995_13_gram69_run32Rows.map Grid.ofRows
private theorem box21995_13_gram69_run32_eq : (box21995_13_gram69_run0.bind (run row21995Orientation.signs 17 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493)) = box21995_13_gram69_run32 := by decide +kernel

private theorem box21995_13_gram69_run : box21995_13_gram67_right.bind (run row21995Orientation.signs 49 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493908340b14391a6b091b061b0b4a0b690b4909460a1b898b3908343a2a832a2b1a0b1b310a3b8a1b898b382538053a8b2a3b2a0b242b1b351b251b05121505310) = box21995_13_gram69_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493908340b14391a6b091b061b0b4a0b690b4909460a1b898b3908343a2a832a2b1a0b1b310a3b8a1b898b382538053a8b2a3b2a0b242b1b351b251b05121505310 box21995_13_gram69_run0_eq (box21995_13_gram69_run32_eq)

def box21995_13_gram69 : Tree 12 := .close 49 0xb261b621b64061b4b48184bab481b46084ba84b140b1b4a18491b690b460a1648493908340b14391a6b091b061b0b4a0b690b4909460a1b898b3908343a2a832a2b1a0b1b310a3b8a1b898b382538053a8b2a3b2a0b242b1b351b251b05121505310
private theorem box21995_13_gram69_checked : box21995_13_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram69_run (by decide +kernel)

def box21995_13_gram67 : Tree 12 := .split 1 0xb310 0 5 (182108026146858) box21995_13_gram68 box21995_13_gram69
private theorem box21995_13_gram67_checked : box21995_13_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram67_run box21995_13_gram67_left_eq box21995_13_gram67_right_eq box21995_13_gram68_checked box21995_13_gram69_checked

private def box21995_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram66_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_13_gram70_run0 : Option (Grid 12) := box21995_13_gram70_run0Rows.map Grid.ofRows
private theorem box21995_13_gram70_run0_eq : (box21995_13_gram66_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_13_gram70_run0 := by decide +kernel

private theorem box21995_13_gram70_run : box21995_13_gram66_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_13_gram70_run0 :=
  box21995_13_gram70_run0_eq

private def box21995_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram70_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram70_left : Option (Grid 12) := box21995_13_gram70_leftRows.map Grid.ofRows
private theorem box21995_13_gram70_left_eq : splitChild? row21995Orientation.signs box21995_13_gram70_run0 0 0 0 5 (182108026146858) false = box21995_13_gram70_left := by decide +kernel

private def box21995_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram70_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram70_right : Option (Grid 12) := box21995_13_gram70_rightRows.map Grid.ofRows
private theorem box21995_13_gram70_right_eq : splitChild? row21995Orientation.signs box21995_13_gram70_run0 0 0 0 5 (182108026146858) true = box21995_13_gram70_right := by decide +kernel

private def box21995_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram70_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b798b3a0b390837132b7817120b3103210a3b8a18798b38053a8b2a0b2713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram71_run0 : Option (Grid 12) := box21995_13_gram71_run0Rows.map Grid.ofRows
private theorem box21995_13_gram71_run0_eq : (box21995_13_gram70_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b798b3a0b390837132b7817120b3103210a3b8a18798b38053a8b2a0b2713282b1b351b251b051325021505310)) = box21995_13_gram71_run0 := by decide +kernel

private def box21995_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram71_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8))).map Grid.toRows)
private def box21995_13_gram71_run32 : Option (Grid 12) := box21995_13_gram71_run32Rows.map Grid.ofRows
private theorem box21995_13_gram71_run32_eq : (box21995_13_gram71_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8)) = box21995_13_gram71_run32 := by decide +kernel

private def box21995_13_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram71_run32.bind (run row21995Orientation.signs 20 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0))).map Grid.toRows)
private def box21995_13_gram71_run64 : Option (Grid 12) := box21995_13_gram71_run64Rows.map Grid.ofRows
private theorem box21995_13_gram71_run64_eq : (box21995_13_gram71_run32.bind (run row21995Orientation.signs 20 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0)) = box21995_13_gram71_run64 := by decide +kernel

private theorem box21995_13_gram71_run : box21995_13_gram70_left.bind (run row21995Orientation.signs 84 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b798b3a0b390837132b7817120b3103210a3b8a18798b38053a8b2a0b2713282b1b351b251b051325021505310) = box21995_13_gram71_run64 :=
  run_from_eq row21995Orientation.signs 32 52 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b798b3a0b390837132b7817120b3103210a3b8a18798b38053a8b2a0b2713282b1b351b251b051325021505310 box21995_13_gram71_run0_eq (run_from_eq row21995Orientation.signs 32 20 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8 box21995_13_gram71_run32_eq (box21995_13_gram71_run64_eq))

private def box21995_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram71_run64 0 0 1 11 (79651977713120) false).map Grid.toRows)
private def box21995_13_gram71_left : Option (Grid 12) := box21995_13_gram71_leftRows.map Grid.ofRows
private theorem box21995_13_gram71_left_eq : splitChild? row21995Orientation.signs box21995_13_gram71_run64 0 0 1 11 (79651977713120) false = box21995_13_gram71_left := by decide +kernel

private def box21995_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram71_run64 0 0 1 11 (79651977713120) true).map Grid.toRows)
private def box21995_13_gram71_right : Option (Grid 12) := box21995_13_gram71_rightRows.map Grid.ofRows
private theorem box21995_13_gram71_right_eq : splitChild? row21995Orientation.signs box21995_13_gram71_run64 0 0 1 11 (79651977713120) true = box21995_13_gram71_right := by decide +kernel

private def box21995_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram71_left.bind (run row21995Orientation.signs 20 0xb8a4a8b184b1b481b490946084ba81baa1b4908340b1b481b46084ba98b340b1b481b351b051b460))).map Grid.toRows)
private def box21995_13_gram72_run0 : Option (Grid 12) := box21995_13_gram72_run0Rows.map Grid.ofRows
private theorem box21995_13_gram72_run0_eq : (box21995_13_gram71_left.bind (run row21995Orientation.signs 20 0xb8a4a8b184b1b481b490946084ba81baa1b4908340b1b481b46084ba98b340b1b481b351b051b460)) = box21995_13_gram72_run0 := by decide +kernel

private theorem box21995_13_gram72_run : box21995_13_gram71_left.bind (run row21995Orientation.signs 20 0xb8a4a8b184b1b481b490946084ba81baa1b4908340b1b481b46084ba98b340b1b481b351b051b460) = box21995_13_gram72_run0 :=
  box21995_13_gram72_run0_eq

def box21995_13_gram72 : Tree 12 := .close 20 0xb8a4a8b184b1b481b490946084ba81baa1b4908340b1b481b46084ba98b340b1b481b351b051b460
private theorem box21995_13_gram72_checked : box21995_13_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram72_run (by decide +kernel)

private def box21995_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram71_right.bind (run row21995Orientation.signs 32 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b26042a8b184b142b140b1b48194b091b0b690b4909460b64084ba4296a1b498b392839083825340b1b48194b0b460b31084ba98b340b1b481b351b251b051b460))).map Grid.toRows)
private def box21995_13_gram73_run0 : Option (Grid 12) := box21995_13_gram73_run0Rows.map Grid.ofRows
private theorem box21995_13_gram73_run0_eq : (box21995_13_gram71_right.bind (run row21995Orientation.signs 32 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b26042a8b184b142b140b1b48194b091b0b690b4909460b64084ba4296a1b498b392839083825340b1b48194b0b460b31084ba98b340b1b481b351b251b051b460)) = box21995_13_gram73_run0 := by decide +kernel

private def box21995_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram73_run0.bind (run row21995Orientation.signs 18 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b2))).map Grid.toRows)
private def box21995_13_gram73_run32 : Option (Grid 12) := box21995_13_gram73_run32Rows.map Grid.ofRows
private theorem box21995_13_gram73_run32_eq : (box21995_13_gram73_run0.bind (run row21995Orientation.signs 18 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b2)) = box21995_13_gram73_run32 := by decide +kernel

private theorem box21995_13_gram73_run : box21995_13_gram71_right.bind (run row21995Orientation.signs 50 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b26042a8b184b142b140b1b48194b091b0b690b4909460b64084ba4296a1b498b392839083825340b1b48194b0b460b31084ba98b340b1b481b351b251b051b460) = box21995_13_gram73_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b26042a8b184b142b140b1b48194b091b0b690b4909460b64084ba4296a1b498b392839083825340b1b48194b0b460b31084ba98b340b1b481b351b251b051b460 box21995_13_gram73_run0_eq (box21995_13_gram73_run32_eq)

def box21995_13_gram73 : Tree 12 := .close 50 0xb281b2618241b69084ba81baa1b842962196a1b481b461b460b4b26492649283908361b26042a8b184b142b140b1b48194b091b0b690b4909460b64084ba4296a1b498b392839083825340b1b48194b0b460b31084ba98b340b1b481b351b251b051b460
private theorem box21995_13_gram73_checked : box21995_13_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram73_run (by decide +kernel)

def box21995_13_gram71 : Tree 12 := .split 84 0x84ba40b1b481b46084ba84b140b1b4a1b460a16440b1b4a1a6b0b460a164a0b140b1b4a18491a6b0b460946084baa164a8b1a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a164a0b140b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b091b061b0b690a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b798b3a0b390837132b7817120b3103210a3b8a18798b38053a8b2a0b2713282b1b351b251b051325021505310 1 11 (79651977713120) box21995_13_gram72 box21995_13_gram73
private theorem box21995_13_gram71_checked : box21995_13_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram71_run box21995_13_gram71_left_eq box21995_13_gram71_right_eq box21995_13_gram72_checked box21995_13_gram73_checked

private def box21995_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram70_right.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8a8b7a164908340b1b781a6b061b0b4a0b690b490946098b390837132a0b17120b3103210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram74_run0 : Option (Grid 12) := box21995_13_gram74_run0Rows.map Grid.ofRows
private theorem box21995_13_gram74_run0_eq : (box21995_13_gram70_right.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8a8b7a164908340b1b781a6b061b0b4a0b690b490946098b390837132a0b17120b3103210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310)) = box21995_13_gram74_run0 := by decide +kernel

private def box21995_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram74_run0.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8))).map Grid.toRows)
private def box21995_13_gram74_run32 : Option (Grid 12) := box21995_13_gram74_run32Rows.map Grid.ofRows
private theorem box21995_13_gram74_run32_eq : (box21995_13_gram74_run0.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8)) = box21995_13_gram74_run32 := by decide +kernel

private def box21995_13_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram74_run32.bind (run row21995Orientation.signs 18 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba))).map Grid.toRows)
private def box21995_13_gram74_run64 : Option (Grid 12) := box21995_13_gram74_run64Rows.map Grid.ofRows
private theorem box21995_13_gram74_run64_eq : (box21995_13_gram74_run32.bind (run row21995Orientation.signs 18 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba)) = box21995_13_gram74_run64 := by decide +kernel

private theorem box21995_13_gram74_run : box21995_13_gram70_right.bind (run row21995Orientation.signs 82 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8a8b7a164908340b1b781a6b061b0b4a0b690b490946098b390837132a0b17120b3103210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310) = box21995_13_gram74_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8a8b7a164908340b1b781a6b061b0b4a0b690b490946098b390837132a0b17120b3103210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310 box21995_13_gram74_run0_eq (run_from_eq row21995Orientation.signs 32 18 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8 box21995_13_gram74_run32_eq (box21995_13_gram74_run64_eq))

def box21995_13_gram74 : Tree 12 := .close 82 0x8431432184ba81ba43b8a1b84296a1b481b492838253a8b1b481984194b0b490946084ba84b140b1b48194b0b46084ba40b1b481b46084ba84b140b1b4a1b460a16440b18491a6b0b4a0b460a1b884a7a8b174b1a0b140b1b4a191b061b0b690b460a1b8a8b7a164908340b1b781a6b061b0b4a0b690b490946098b390837132a0b17120b3103210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310
private theorem box21995_13_gram74_checked : box21995_13_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram74_run (by decide +kernel)

def box21995_13_gram70 : Tree 12 := .split 1 0x7385 0 5 (182108026146858) box21995_13_gram71 box21995_13_gram74
private theorem box21995_13_gram70_checked : box21995_13_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram70_run box21995_13_gram70_left_eq box21995_13_gram70_right_eq box21995_13_gram71_checked box21995_13_gram74_checked

def box21995_13_gram66 : Tree 12 := .split 5 0x71207032321021505310 1 11 (76916731102026) box21995_13_gram67 box21995_13_gram70
theorem box21995_13_gram66_checked : box21995_13_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram66_run box21995_13_gram66_left_eq box21995_13_gram66_right_eq box21995_13_gram67_checked box21995_13_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
