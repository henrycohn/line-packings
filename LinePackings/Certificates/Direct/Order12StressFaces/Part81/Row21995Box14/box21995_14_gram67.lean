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
private def box21995_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram66_left.bind (run row21995Orientation.signs 9 0x712032107132703221303210738521505310))).map Grid.toRows)
private def box21995_14_gram67_run0 : Option (Grid 12) := box21995_14_gram67_run0Rows.map Grid.ofRows
private theorem box21995_14_gram67_run0_eq : (box21995_14_gram66_left.bind (run row21995Orientation.signs 9 0x712032107132703221303210738521505310)) = box21995_14_gram67_run0 := by decide +kernel

private theorem box21995_14_gram67_run : box21995_14_gram66_left.bind (run row21995Orientation.signs 9 0x712032107132703221303210738521505310) = box21995_14_gram67_run0 :=
  box21995_14_gram67_run0_eq

private def box21995_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram67_run0 0 0 1 11 (77435648440008) false).map Grid.toRows)
private def box21995_14_gram67_left : Option (Grid 12) := box21995_14_gram67_leftRows.map Grid.ofRows
private theorem box21995_14_gram67_left_eq : splitChild? row21995Orientation.signs box21995_14_gram67_run0 0 0 1 11 (77435648440008) false = box21995_14_gram67_left := by decide +kernel

private def box21995_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram67_run0 0 0 1 11 (77435648440008) true).map Grid.toRows)
private def box21995_14_gram67_right : Option (Grid 12) := box21995_14_gram67_rightRows.map Grid.ofRows
private theorem box21995_14_gram67_right_eq : splitChild? row21995Orientation.signs box21995_14_gram67_run0 0 0 1 11 (77435648440008) true = box21995_14_gram67_right := by decide +kernel

private def box21995_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram67_left.bind (run row21995Orientation.signs 3 0xb310a8b7b781))).map Grid.toRows)
private def box21995_14_gram68_run0 : Option (Grid 12) := box21995_14_gram68_run0Rows.map Grid.ofRows
private theorem box21995_14_gram68_run0_eq : (box21995_14_gram67_left.bind (run row21995Orientation.signs 3 0xb310a8b7b781)) = box21995_14_gram68_run0 := by decide +kernel

private theorem box21995_14_gram68_run : box21995_14_gram67_left.bind (run row21995Orientation.signs 3 0xb310a8b7b781) = box21995_14_gram68_run0 :=
  box21995_14_gram68_run0_eq

private def box21995_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram68_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram68_left : Option (Grid 12) := box21995_14_gram68_leftRows.map Grid.ofRows
private theorem box21995_14_gram68_left_eq : splitChild? row21995Orientation.signs box21995_14_gram68_run0 0 0 0 5 (171733176178350) false = box21995_14_gram68_left := by decide +kernel

private def box21995_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram68_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram68_right : Option (Grid 12) := box21995_14_gram68_rightRows.map Grid.ofRows
private theorem box21995_14_gram68_right_eq : splitChild? row21995Orientation.signs box21995_14_gram68_run0 0 0 0 5 (171733176178350) true = box21995_14_gram68_right := by decide +kernel

private def box21995_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram68_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram69_run0 : Option (Grid 12) := box21995_14_gram69_run0Rows.map Grid.ofRows
private theorem box21995_14_gram69_run0_eq : (box21995_14_gram68_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram69_run0 := by decide +kernel

private theorem box21995_14_gram69_run : box21995_14_gram68_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram69_run0 :=
  box21995_14_gram69_run0_eq

def box21995_14_gram69 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram69_checked : box21995_14_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram69_run (by decide +kernel)

private def box21995_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram68_right.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1b4a1b251b69021303210a1649083825361b2a6b0b69021303210a1b898b390838053a0b2813282b1a0b1b2512130b3103210a1b898b38253b351b05121505310))).map Grid.toRows)
private def box21995_14_gram70_run0 : Option (Grid 12) := box21995_14_gram70_run0Rows.map Grid.ofRows
private theorem box21995_14_gram70_run0_eq : (box21995_14_gram68_right.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1b4a1b251b69021303210a1649083825361b2a6b0b69021303210a1b898b390838053a0b2813282b1a0b1b2512130b3103210a1b898b38253b351b05121505310)) = box21995_14_gram70_run0 := by decide +kernel

private def box21995_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram70_run0.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1))).map Grid.toRows)
private def box21995_14_gram70_run32 : Option (Grid 12) := box21995_14_gram70_run32Rows.map Grid.ofRows
private theorem box21995_14_gram70_run32_eq : (box21995_14_gram70_run0.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1)) = box21995_14_gram70_run32 := by decide +kernel

private def box21995_14_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram70_run32.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2))).map Grid.toRows)
private def box21995_14_gram70_run64 : Option (Grid 12) := box21995_14_gram70_run64Rows.map Grid.ofRows
private theorem box21995_14_gram70_run64_eq : (box21995_14_gram70_run32.bind (run row21995Orientation.signs 32 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2)) = box21995_14_gram70_run64 := by decide +kernel

private def box21995_14_gram70_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram70_run64.bind (run row21995Orientation.signs 11 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b1))).map Grid.toRows)
private def box21995_14_gram70_run96 : Option (Grid 12) := box21995_14_gram70_run96Rows.map Grid.ofRows
private theorem box21995_14_gram70_run96_eq : (box21995_14_gram70_run64.bind (run row21995Orientation.signs 11 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b1)) = box21995_14_gram70_run96 := by decide +kernel

private theorem box21995_14_gram70_run : box21995_14_gram68_right.bind (run row21995Orientation.signs 107 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1b4a1b251b69021303210a1649083825361b2a6b0b69021303210a1b898b390838053a0b2813282b1a0b1b2512130b3103210a1b898b38253b351b05121505310) = box21995_14_gram70_run96 :=
  run_from_eq row21995Orientation.signs 32 75 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1b4a1b251b69021303210a1649083825361b2a6b0b69021303210a1b898b390838053a0b2813282b1a0b1b2512130b3103210a1b898b38253b351b05121505310 box21995_14_gram70_run0_eq (run_from_eq row21995Orientation.signs 32 43 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1 box21995_14_gram70_run32_eq (run_from_eq row21995Orientation.signs 32 11 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2 box21995_14_gram70_run64_eq (box21995_14_gram70_run96_eq)))

private def box21995_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram70_run96 0 0 1 11 (74732465874380) false).map Grid.toRows)
private def box21995_14_gram70_left : Option (Grid 12) := box21995_14_gram70_leftRows.map Grid.ofRows
private theorem box21995_14_gram70_left_eq : splitChild? row21995Orientation.signs box21995_14_gram70_run96 0 0 1 11 (74732465874380) false = box21995_14_gram70_left := by decide +kernel

private def box21995_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram70_run96 0 0 1 11 (74732465874380) true).map Grid.toRows)
private def box21995_14_gram70_right : Option (Grid 12) := box21995_14_gram70_rightRows.map Grid.ofRows
private theorem box21995_14_gram70_right_eq : splitChild? row21995Orientation.signs box21995_14_gram70_run96 0 0 1 11 (74732465874380) true = box21995_14_gram70_right := by decide +kernel

private def box21995_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram70_left.bind (run row21995Orientation.signs 32 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b861a4a16498b3908361b28132a8b182b142b1a0b140b1b4a1a6b094b0b4a0b690b460b310a1b8a16498b361b2813282b1a0b140b1b4a1b351b251b051a6b0b460))).map Grid.toRows)
private def box21995_14_gram71_run0 : Option (Grid 12) := box21995_14_gram71_run0Rows.map Grid.ofRows
private theorem box21995_14_gram71_run0_eq : (box21995_14_gram70_left.bind (run row21995Orientation.signs 32 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b861a4a16498b3908361b28132a8b182b142b1a0b140b1b4a1a6b094b0b4a0b690b460b310a1b8a16498b361b2813282b1a0b140b1b4a1b351b251b051a6b0b460)) = box21995_14_gram71_run0 := by decide +kernel

private def box21995_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram71_run0.bind (run row21995Orientation.signs 32 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b8))).map Grid.toRows)
private def box21995_14_gram71_run32 : Option (Grid 12) := box21995_14_gram71_run32Rows.map Grid.ofRows
private theorem box21995_14_gram71_run32_eq : (box21995_14_gram71_run0.bind (run row21995Orientation.signs 32 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b8)) = box21995_14_gram71_run32 := by decide +kernel

private def box21995_14_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram71_run32.bind (run row21995Orientation.signs 10 0x3120219661a4926492a3a24361b2b642a342a6b1))).map Grid.toRows)
private def box21995_14_gram71_run64 : Option (Grid 12) := box21995_14_gram71_run64Rows.map Grid.ofRows
private theorem box21995_14_gram71_run64_eq : (box21995_14_gram71_run32.bind (run row21995Orientation.signs 10 0x3120219661a4926492a3a24361b2b642a342a6b1)) = box21995_14_gram71_run64 := by decide +kernel

private theorem box21995_14_gram71_run : box21995_14_gram70_left.bind (run row21995Orientation.signs 74 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b861a4a16498b3908361b28132a8b182b142b1a0b140b1b4a1a6b094b0b4a0b690b460b310a1b8a16498b361b2813282b1a0b140b1b4a1b351b251b051a6b0b460) = box21995_14_gram71_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b861a4a16498b3908361b28132a8b182b142b1a0b140b1b4a1a6b094b0b4a0b690b460b310a1b8a16498b361b2813282b1a0b140b1b4a1b351b251b051a6b0b460 box21995_14_gram71_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b8 box21995_14_gram71_run32_eq (box21995_14_gram71_run64_eq))

def box21995_14_gram71 : Tree 12 := .close 74 0x3120219661a4926492a3a24361b2b642a342a6b1a2b142b1b4a1a2414321a9b094b091b0b4a0b6909460a1b8a287429661a4a1649283908361b2a0b160b140b1b4a1a6b094b0b4a0b690b490946081baa3b8a1b861a4a16498b3908361b28132a8b182b142b1a0b140b1b4a1a6b094b0b4a0b690b460b310a1b8a16498b361b2813282b1a0b140b1b4a1b351b251b051a6b0b460
private theorem box21995_14_gram71_checked : box21995_14_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram71_run (by decide +kernel)

private def box21995_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram70_right.bind (run row21995Orientation.signs 28 0xb261b621b64061a4a6b140b1b4a1b690a1b861a4a164908361b2a6b0b69098b39083813282b1a0b1b310a1b8a16498b361b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram72_run0 : Option (Grid 12) := box21995_14_gram72_run0Rows.map Grid.ofRows
private theorem box21995_14_gram72_run0_eq : (box21995_14_gram70_right.bind (run row21995Orientation.signs 28 0xb261b621b64061a4a6b140b1b4a1b690a1b861a4a164908361b2a6b0b69098b39083813282b1a0b1b310a1b8a16498b361b2b351b251b051)) = box21995_14_gram72_run0 := by decide +kernel

private theorem box21995_14_gram72_run : box21995_14_gram70_right.bind (run row21995Orientation.signs 28 0xb261b621b64061a4a6b140b1b4a1b690a1b861a4a164908361b2a6b0b69098b39083813282b1a0b1b310a1b8a16498b361b2b351b251b051) = box21995_14_gram72_run0 :=
  box21995_14_gram72_run0_eq

def box21995_14_gram72 : Tree 12 := .close 28 0xb261b621b64061a4a6b140b1b4a1b690a1b861a4a164908361b2a6b0b69098b39083813282b1a0b1b310a1b8a16498b361b2b351b251b051
private theorem box21995_14_gram72_checked : box21995_14_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram72_run (by decide +kernel)

def box21995_14_gram70 : Tree 12 := .split 107 0xa1b8a1648132a0b14051a6b0a1b8a1648253813285b154b1a0b1b4a1a6b0b460a1b8a1648253813285b1a0b14051a6b03210a1b8a164825361b2813285b154b1a0b1b4a1a6b0b460405121303210a1b8a164825361b2813285b154b1a0b1b4a1b251a6b0b46021303210a1b88253813285b1a0b140b1b4a1b46021303210a1b8a164825361b281324051a6b02130321054b182b1a0b1b4a1b251b69021303210a1649083825361b2a6b0b69021303210a1b898b390838053a0b2813282b1a0b1b2512130b3103210a1b898b38253b351b05121505310 1 11 (74732465874380) box21995_14_gram71 box21995_14_gram72
private theorem box21995_14_gram70_checked : box21995_14_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram70_run box21995_14_gram70_left_eq box21995_14_gram70_right_eq box21995_14_gram71_checked box21995_14_gram72_checked

def box21995_14_gram68 : Tree 12 := .split 3 0xb310a8b7b781 0 5 (171733176178350) box21995_14_gram69 box21995_14_gram70
private theorem box21995_14_gram68_checked : box21995_14_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram68_run box21995_14_gram68_left_eq box21995_14_gram68_right_eq box21995_14_gram69_checked box21995_14_gram70_checked

private theorem box21995_14_gram73_run : box21995_14_gram67_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram67_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram67_right

private def box21995_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram67_right 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram73_left : Option (Grid 12) := box21995_14_gram73_leftRows.map Grid.ofRows
private theorem box21995_14_gram73_left_eq : splitChild? row21995Orientation.signs box21995_14_gram67_right 0 0 0 5 (171733176178350) false = box21995_14_gram73_left := by decide +kernel

private def box21995_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram67_right 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram73_right : Option (Grid 12) := box21995_14_gram73_rightRows.map Grid.ofRows
private theorem box21995_14_gram73_right_eq : splitChild? row21995Orientation.signs box21995_14_gram67_right 0 0 0 5 (171733176178350) true = box21995_14_gram73_right := by decide +kernel

private def box21995_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram73_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram74_run0 : Option (Grid 12) := box21995_14_gram74_run0Rows.map Grid.ofRows
private theorem box21995_14_gram74_run0_eq : (box21995_14_gram73_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram74_run0 := by decide +kernel

private theorem box21995_14_gram74_run : box21995_14_gram73_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram74_run0 :=
  box21995_14_gram74_run0_eq

def box21995_14_gram74 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram74_checked : box21995_14_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram74_run (by decide +kernel)

private def box21995_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram73_right.bind (run row21995Orientation.signs 32 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b0213071203210825385b1a0b121303210a1b89083813282b1b69021303210a8b798b3908382538053a0b2b732b781b251732121307120b3103210738598b37132b351b05121505310))).map Grid.toRows)
private def box21995_14_gram75_run0 : Option (Grid 12) := box21995_14_gram75_run0Rows.map Grid.ofRows
private theorem box21995_14_gram75_run0_eq : (box21995_14_gram73_right.bind (run row21995Orientation.signs 32 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b0213071203210825385b1a0b121303210a1b89083813282b1b69021303210a8b798b3908382538053a0b2b732b781b251732121307120b3103210738598b37132b351b05121505310)) = box21995_14_gram75_run0 := by decide +kernel

private def box21995_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram75_run0.bind (run row21995Orientation.signs 32 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b02130712032108253))).map Grid.toRows)
private def box21995_14_gram75_run32 : Option (Grid 12) := box21995_14_gram75_run32Rows.map Grid.ofRows
private theorem box21995_14_gram75_run32_eq : (box21995_14_gram75_run0.bind (run row21995Orientation.signs 32 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b02130712032108253)) = box21995_14_gram75_run32 := by decide +kernel

private def box21995_14_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram75_run32.bind (run row21995Orientation.signs 2 0xa1b8a164))).map Grid.toRows)
private def box21995_14_gram75_run64 : Option (Grid 12) := box21995_14_gram75_run64Rows.map Grid.ofRows
private theorem box21995_14_gram75_run64_eq : (box21995_14_gram75_run32.bind (run row21995Orientation.signs 2 0xa1b8a164)) = box21995_14_gram75_run64 := by decide +kernel

private theorem box21995_14_gram75_run : box21995_14_gram73_right.bind (run row21995Orientation.signs 66 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b0213071203210825385b1a0b121303210a1b89083813282b1b69021303210a8b798b3908382538053a0b2b732b781b251732121307120b3103210738598b37132b351b05121505310) = box21995_14_gram75_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b0213071203210825385b1a0b121303210a1b89083813282b1b69021303210a8b798b3908382538053a0b2b732b781b251732121307120b3103210738598b37132b351b05121505310 box21995_14_gram75_run0_eq (run_from_eq row21995Orientation.signs 32 2 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b02130712032108253 box21995_14_gram75_run32_eq (box21995_14_gram75_run64_eq))

private def box21995_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram75_run64 0 0 1 11 (80138831005636) false).map Grid.toRows)
private def box21995_14_gram75_left : Option (Grid 12) := box21995_14_gram75_leftRows.map Grid.ofRows
private theorem box21995_14_gram75_left_eq : splitChild? row21995Orientation.signs box21995_14_gram75_run64 0 0 1 11 (80138831005636) false = box21995_14_gram75_left := by decide +kernel

private def box21995_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram75_run64 0 0 1 11 (80138831005636) true).map Grid.toRows)
private def box21995_14_gram75_right : Option (Grid 12) := box21995_14_gram75_rightRows.map Grid.ofRows
private theorem box21995_14_gram75_right_eq : splitChild? row21995Orientation.signs box21995_14_gram75_run64 0 0 1 11 (80138831005636) true = box21995_14_gram75_right := by decide +kernel

private def box21995_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram75_left.bind (run row21995Orientation.signs 32 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287738561a4a164825361b2b762a8b1a6b176b185b1b69081baa3b861a4a164908361b2a6b0b69098b39083a0b1b310a1b8a16498b361b2a8b1b781b351b251b051))).map Grid.toRows)
private def box21995_14_gram76_run0 : Option (Grid 12) := box21995_14_gram76_run0Rows.map Grid.ofRows
private theorem box21995_14_gram76_run0_eq : (box21995_14_gram75_left.bind (run row21995Orientation.signs 32 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287738561a4a164825361b2b762a8b1a6b176b185b1b69081baa3b861a4a164908361b2a6b0b69098b39083a0b1b310a1b8a16498b361b2a8b1b781b351b251b051)) = box21995_14_gram76_run0 := by decide +kernel

private def box21995_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram76_run0.bind (run row21995Orientation.signs 13 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287))).map Grid.toRows)
private def box21995_14_gram76_run32 : Option (Grid 12) := box21995_14_gram76_run32Rows.map Grid.ofRows
private theorem box21995_14_gram76_run32_eq : (box21995_14_gram76_run0.bind (run row21995Orientation.signs 13 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287)) = box21995_14_gram76_run32 := by decide +kernel

private theorem box21995_14_gram76_run : box21995_14_gram75_left.bind (run row21995Orientation.signs 45 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287738561a4a164825361b2b762a8b1a6b176b185b1b69081baa3b861a4a164908361b2a6b0b69098b39083a0b1b310a1b8a16498b361b2a8b1b781b351b251b051) = box21995_14_gram76_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287738561a4a164825361b2b762a8b1a6b176b185b1b69081baa3b861a4a164908361b2a6b0b69098b39083a0b1b310a1b8a16498b361b2a8b1b781b351b251b051 box21995_14_gram76_run0_eq (box21995_14_gram76_run32_eq)

def box21995_14_gram76 : Tree 12 := .close 45 0x21a7a264a164a273a132a6b1a2b142b1b4a1a32171baa1b8a287738561a4a164825361b2b762a8b1a6b176b185b1b69081baa3b861a4a164908361b2a6b0b69098b39083a0b1b310a1b8a16498b361b2a8b1b781b351b251b051
private theorem box21995_14_gram76_checked : box21995_14_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram76_run (by decide +kernel)

private def box21995_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram75_right.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690b460a1b87385a16498b390838253815361b2753285b1a0b140b1b4a1a6b0b690b460b310a1b87385a16498b361b2813285b182b1a0b140b1b4a1b351b251b051))).map Grid.toRows)
private def box21995_14_gram77_run0 : Option (Grid 12) := box21995_14_gram77_run0Rows.map Grid.ofRows
private theorem box21995_14_gram77_run0_eq : (box21995_14_gram75_right.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690b460a1b87385a16498b390838253815361b2753285b1a0b140b1b4a1a6b0b690b460b310a1b87385a16498b361b2813285b182b1a0b140b1b4a1b351b251b051)) = box21995_14_gram77_run0 := by decide +kernel

private def box21995_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram77_run0.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690))).map Grid.toRows)
private def box21995_14_gram77_run32 : Option (Grid 12) := box21995_14_gram77_run32Rows.map Grid.ofRows
private theorem box21995_14_gram77_run32_eq : (box21995_14_gram77_run0.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690)) = box21995_14_gram77_run32 := by decide +kernel

private def box21995_14_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram77_run32.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4))).map Grid.toRows)
private def box21995_14_gram77_run64 : Option (Grid 12) := box21995_14_gram77_run64Rows.map Grid.ofRows
private theorem box21995_14_gram77_run64_eq : (box21995_14_gram77_run32.bind (run row21995Orientation.signs 32 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4)) = box21995_14_gram77_run64 := by decide +kernel

private def box21995_14_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram77_run64.bind (run row21995Orientation.signs 10 0xa264a27373a2a672a372764276b1a2b142b1b7a1))).map Grid.toRows)
private def box21995_14_gram77_run96 : Option (Grid 12) := box21995_14_gram77_run96Rows.map Grid.ofRows
private theorem box21995_14_gram77_run96_eq : (box21995_14_gram77_run64.bind (run row21995Orientation.signs 10 0xa264a27373a2a672a372764276b1a2b142b1b7a1)) = box21995_14_gram77_run96 := by decide +kernel

private theorem box21995_14_gram77_run : box21995_14_gram75_right.bind (run row21995Orientation.signs 106 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690b460a1b87385a16498b390838253815361b2753285b1a0b140b1b4a1a6b0b690b460b310a1b87385a16498b361b2813285b182b1a0b140b1b4a1b351b251b051) = box21995_14_gram77_run96 :=
  run_from_eq row21995Orientation.signs 32 74 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690b460a1b87385a16498b390838253815361b2753285b1a0b140b1b4a1a6b0b690b460b310a1b87385a16498b361b2813285b182b1a0b140b1b4a1b351b251b051 box21995_14_gram77_run0_eq (run_from_eq row21995Orientation.signs 32 42 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690 box21995_14_gram77_run32_eq (run_from_eq row21995Orientation.signs 32 10 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4 box21995_14_gram77_run64_eq (box21995_14_gram77_run96_eq)))

def box21995_14_gram77 : Tree 12 := .close 106 0xa264a27373a2a672a372764276b1a2b142b1b7a1a271a321b4a074ba71baa1b8a2874296738561a4a1648253a072b7627532a132a8b1a6b176b185b1a2b1a0b140b1b7a1b4a1a271b46194b081ba71ba738561a4a16461b2b7627532a8b176b185b140b1b4a1a6b0a3b0b690b4909460a3b8a1b8a287738561a4a1649283908361b275328132a8b185b1a0b140b1b4a1a6b0b690b460a1b87385a16498b390838253815361b2753285b1a0b140b1b4a1a6b0b690b460b310a1b87385a16498b361b2813285b182b1a0b140b1b4a1b351b251b051
private theorem box21995_14_gram77_checked : box21995_14_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram77_run (by decide +kernel)

def box21995_14_gram75 : Tree 12 := .split 66 0xa1b8a1648132a6b0825385b1a0b1b781a1b8a16481327132a6b071203210825361b285b1a0b121303210a1b87385a16461b275328132b2517321a6b0213071203210825385b1a0b121303210a1b89083813282b1b69021303210a8b798b3908382538053a0b2b732b781b251732121307120b3103210738598b37132b351b05121505310 1 11 (80138831005636) box21995_14_gram76 box21995_14_gram77
private theorem box21995_14_gram75_checked : box21995_14_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram75_run box21995_14_gram75_left_eq box21995_14_gram75_right_eq box21995_14_gram76_checked box21995_14_gram77_checked

def box21995_14_gram73 : Tree 12 := .split 0 0x0 0 5 (171733176178350) box21995_14_gram74 box21995_14_gram75
private theorem box21995_14_gram73_checked : box21995_14_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram73_run box21995_14_gram73_left_eq box21995_14_gram73_right_eq box21995_14_gram74_checked box21995_14_gram75_checked

def box21995_14_gram67 : Tree 12 := .split 9 0x712032107132703221303210738521505310 1 11 (77435648440008) box21995_14_gram68 box21995_14_gram73
theorem box21995_14_gram67_checked : box21995_14_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram67_run box21995_14_gram67_left_eq box21995_14_gram67_right_eq box21995_14_gram68_checked box21995_14_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
