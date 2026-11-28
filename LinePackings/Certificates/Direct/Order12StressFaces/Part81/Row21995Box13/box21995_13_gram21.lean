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
private def box21995_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram13_right.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_13_gram21_run0 : Option (Grid 12) := box21995_13_gram21_run0Rows.map Grid.ofRows
private theorem box21995_13_gram21_run0_eq : (box21995_13_gram13_right.bind (run row21995Orientation.signs 1 0xb310)) = box21995_13_gram21_run0 := by decide +kernel

private theorem box21995_13_gram21_run : box21995_13_gram13_right.bind (run row21995Orientation.signs 1 0xb310) = box21995_13_gram21_run0 :=
  box21995_13_gram21_run0_eq

private def box21995_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram21_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box21995_13_gram21_left : Option (Grid 12) := box21995_13_gram21_leftRows.map Grid.ofRows
private theorem box21995_13_gram21_left_eq : splitChild? row21995Orientation.signs box21995_13_gram21_run0 0 0 0 5 (176737634209115) false = box21995_13_gram21_left := by decide +kernel

private def box21995_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram21_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box21995_13_gram21_right : Option (Grid 12) := box21995_13_gram21_rightRows.map Grid.ofRows
private theorem box21995_13_gram21_right_eq : splitChild? row21995Orientation.signs box21995_13_gram21_run0 0 0 0 5 (176737634209115) true = box21995_13_gram21_right := by decide +kernel

private def box21995_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram21_left.bind (run row21995Orientation.signs 16 0x2130321021303210a1b8a1b5a8b2a532b25121303210a3b2b351b25121505310))).map Grid.toRows)
private def box21995_13_gram22_run0 : Option (Grid 12) := box21995_13_gram22_run0Rows.map Grid.ofRows
private theorem box21995_13_gram22_run0_eq : (box21995_13_gram21_left.bind (run row21995Orientation.signs 16 0x2130321021303210a1b8a1b5a8b2a532b25121303210a3b2b351b25121505310)) = box21995_13_gram22_run0 := by decide +kernel

private theorem box21995_13_gram22_run : box21995_13_gram21_left.bind (run row21995Orientation.signs 16 0x2130321021303210a1b8a1b5a8b2a532b25121303210a3b2b351b25121505310) = box21995_13_gram22_run0 :=
  box21995_13_gram22_run0_eq

private def box21995_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram22_run0 0 0 1 11 (65975744657649) false).map Grid.toRows)
private def box21995_13_gram22_left : Option (Grid 12) := box21995_13_gram22_leftRows.map Grid.ofRows
private theorem box21995_13_gram22_left_eq : splitChild? row21995Orientation.signs box21995_13_gram22_run0 0 0 1 11 (65975744657649) false = box21995_13_gram22_left := by decide +kernel

private def box21995_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram22_run0 0 0 1 11 (65975744657649) true).map Grid.toRows)
private def box21995_13_gram22_right : Option (Grid 12) := box21995_13_gram22_rightRows.map Grid.ofRows
private theorem box21995_13_gram22_right_eq : splitChild? row21995Orientation.signs box21995_13_gram22_run0 0 0 1 11 (65975744657649) true = box21995_13_gram22_right := by decide +kernel

private def box21995_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram22_left.bind (run row21995Orientation.signs 32 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1a2b18451b4a0b46054b1a0b1a0514051b4a084a7a1b5a3b2a532a8b1a5b154b1a2b1a0b1b4a1a0514051b690b310b210a3b8a1b8a1b5a8b154b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram23_run0 : Option (Grid 12) := box21995_13_gram23_run0Rows.map Grid.ofRows
private theorem box21995_13_gram23_run0_eq : (box21995_13_gram22_left.bind (run row21995Orientation.signs 32 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1a2b18451b4a0b46054b1a0b1a0514051b4a084a7a1b5a3b2a532a8b1a5b154b1a2b1a0b1b4a1a0514051b690b310b210a3b8a1b8a1b5a8b154b1b351b251b051)) = box21995_13_gram23_run0 := by decide +kernel

private def box21995_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram23_run0.bind (run row21995Orientation.signs 23 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1))).map Grid.toRows)
private def box21995_13_gram23_run32 : Option (Grid 12) := box21995_13_gram23_run32Rows.map Grid.ofRows
private theorem box21995_13_gram23_run32_eq : (box21995_13_gram23_run0.bind (run row21995Orientation.signs 23 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1)) = box21995_13_gram23_run32 := by decide +kernel

private theorem box21995_13_gram23_run : box21995_13_gram22_left.bind (run row21995Orientation.signs 55 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1a2b18451b4a0b46054b1a0b1a0514051b4a084a7a1b5a3b2a532a8b1a5b154b1a2b1a0b1b4a1a0514051b690b310b210a3b8a1b8a1b5a8b154b1b351b251b051) = box21995_13_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1a2b18451b4a0b46054b1a0b1a0514051b4a084a7a1b5a3b2a532a8b1a5b154b1a2b1a0b1b4a1a0514051b690b310b210a3b8a1b8a1b5a8b154b1b351b251b051 box21995_13_gram23_run0_eq (box21995_13_gram23_run32_eq)

private def box21995_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram23_run32 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box21995_13_gram23_left : Option (Grid 12) := box21995_13_gram23_leftRows.map Grid.ofRows
private theorem box21995_13_gram23_left_eq : splitChild? row21995Orientation.signs box21995_13_gram23_run32 0 0 0 5 (171367242271372) false = box21995_13_gram23_left := by decide +kernel

private def box21995_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram23_run32 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box21995_13_gram23_right : Option (Grid 12) := box21995_13_gram23_rightRows.map Grid.ofRows
private theorem box21995_13_gram23_right_eq : splitChild? row21995Orientation.signs box21995_13_gram23_run32 0 0 0 5 (171367242271372) true = box21995_13_gram23_right := by decide +kernel

private def box21995_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram23_left.bind (run row21995Orientation.signs 32 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b094b0b4a0b690b4909460b640213053203210a3b8a1b8a1b598b382538153a0b243a2a53254b1a2b142b1b3514351b251b051a051405194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_13_gram24_run0 : Option (Grid 12) := box21995_13_gram24_run0Rows.map Grid.ofRows
private theorem box21995_13_gram24_run0_eq : (box21995_13_gram23_left.bind (run row21995Orientation.signs 32 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b094b0b4a0b690b4909460b640213053203210a3b8a1b8a1b598b382538153a0b243a2a53254b1a2b142b1b3514351b251b051a051405194b0b4a0b46021505310)) = box21995_13_gram24_run0 := by decide +kernel

private def box21995_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram24_run0.bind (run row21995Orientation.signs 32 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b0))).map Grid.toRows)
private def box21995_13_gram24_run32 : Option (Grid 12) := box21995_13_gram24_run32Rows.map Grid.ofRows
private theorem box21995_13_gram24_run32_eq : (box21995_13_gram24_run0.bind (run row21995Orientation.signs 32 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b0)) = box21995_13_gram24_run32 := by decide +kernel

private def box21995_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram24_run32.bind (run row21995Orientation.signs 29 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b490))).map Grid.toRows)
private def box21995_13_gram24_run64 : Option (Grid 12) := box21995_13_gram24_run64Rows.map Grid.ofRows
private theorem box21995_13_gram24_run64_eq : (box21995_13_gram24_run32.bind (run row21995Orientation.signs 29 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b490)) = box21995_13_gram24_run64 := by decide +kernel

private theorem box21995_13_gram24_run : box21995_13_gram23_left.bind (run row21995Orientation.signs 93 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b094b0b4a0b690b4909460b640213053203210a3b8a1b8a1b598b382538153a0b243a2a53254b1a2b142b1b3514351b251b051a051405194b0b4a0b46021505310) = box21995_13_gram24_run64 :=
  run_from_eq row21995Orientation.signs 32 61 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b094b0b4a0b690b4909460b640213053203210a3b8a1b8a1b598b382538153a0b243a2a53254b1a2b142b1b3514351b251b051a051405194b0b4a0b46021505310 box21995_13_gram24_run0_eq (run_from_eq row21995Orientation.signs 32 29 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b0 box21995_13_gram24_run32_eq (box21995_13_gram24_run64_eq))

def box21995_13_gram24 : Tree 12 := .close 93 0xb641b621b4a0b490946021502130b210321061a4a064908361b2b642a132a2b140b1b4a1b2513251b051a05142315021a6b094b0b4a0b690b4909460215021305320b2103210a3b8a1b84296a16498b392b392a39083805361b2a0b243a2b3528132a5b1a2b182b142b1a0b1b251b05140514231b3215021a6b094b0b4a0b690b4909460b640213053203210a3b8a1b8a1b598b382538153a0b243a2a53254b1a2b142b1b3514351b251b051a051405194b0b4a0b46021505310
private theorem box21995_13_gram24_checked : box21995_13_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram24_run (by decide +kernel)

private def box21995_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram23_right.bind (run row21995Orientation.signs 32 0xb264b481b25142312130321084ba43a2b4a0b690b4909460b64021303210a3b8429692a3928390838253a04284b1a2b142b140b14351b25194b0b4a0b4602130b310321098b38053a0b1b351b051405121505310))).map Grid.toRows)
private def box21995_13_gram25_run0 : Option (Grid 12) := box21995_13_gram25_run0Rows.map Grid.ofRows
private theorem box21995_13_gram25_run0_eq : (box21995_13_gram23_right.bind (run row21995Orientation.signs 32 0xb264b481b25142312130321084ba43a2b4a0b690b4909460b64021303210a3b8429692a3928390838253a04284b1a2b142b140b14351b25194b0b4a0b4602130b310321098b38053a0b1b351b051405121505310)) = box21995_13_gram25_run0 := by decide +kernel

private def box21995_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram25_run0.bind (run row21995Orientation.signs 10 0xb264b481b25142312130321084ba43a2b4a0b690))).map Grid.toRows)
private def box21995_13_gram25_run32 : Option (Grid 12) := box21995_13_gram25_run32Rows.map Grid.ofRows
private theorem box21995_13_gram25_run32_eq : (box21995_13_gram25_run0.bind (run row21995Orientation.signs 10 0xb264b481b25142312130321084ba43a2b4a0b690)) = box21995_13_gram25_run32 := by decide +kernel

private theorem box21995_13_gram25_run : box21995_13_gram23_right.bind (run row21995Orientation.signs 42 0xb264b481b25142312130321084ba43a2b4a0b690b4909460b64021303210a3b8429692a3928390838253a04284b1a2b142b140b14351b25194b0b4a0b4602130b310321098b38053a0b1b351b051405121505310) = box21995_13_gram25_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb264b481b25142312130321084ba43a2b4a0b690b4909460b64021303210a3b8429692a3928390838253a04284b1a2b142b140b14351b25194b0b4a0b4602130b310321098b38053a0b1b351b051405121505310 box21995_13_gram25_run0_eq (box21995_13_gram25_run32_eq)

def box21995_13_gram25 : Tree 12 := .close 42 0xb264b481b25142312130321084ba43a2b4a0b690b4909460b64021303210a3b8429692a3928390838253a04284b1a2b142b140b14351b25194b0b4a0b4602130b310321098b38053a0b1b351b051405121505310
private theorem box21995_13_gram25_checked : box21995_13_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram25_run (by decide +kernel)

def box21995_13_gram23 : Tree 12 := .split 55 0x405154b1b4a0b460405154b1b4a0b460405154b1a051b4a0b460a8b1a5b1a0b1a0514051a3b8a1b5a532a5b154b1a2b18451b4a0b46054b1a0b1a0514051b4a084a7a1b5a3b2a532a8b1a5b154b1a2b1a0b1b4a1a0514051b690b310b210a3b8a1b8a1b5a8b154b1b351b251b051 0 5 (171367242271372) box21995_13_gram24 box21995_13_gram25
private theorem box21995_13_gram23_checked : box21995_13_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram23_run box21995_13_gram23_left_eq box21995_13_gram23_right_eq box21995_13_gram24_checked box21995_13_gram25_checked

private def box21995_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram22_right.bind (run row21995Orientation.signs 28 0x84a754b1b4a0b460405154b1b4a0b460405154b1b4a04051a8b154b1b4a0b460a1b5a532a2b1a0b1b690a1b8a3b2a0b2a8b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram26_run0 : Option (Grid 12) := box21995_13_gram26_run0Rows.map Grid.ofRows
private theorem box21995_13_gram26_run0_eq : (box21995_13_gram22_right.bind (run row21995Orientation.signs 28 0x84a754b1b4a0b460405154b1b4a0b460405154b1b4a04051a8b154b1b4a0b460a1b5a532a2b1a0b1b690a1b8a3b2a0b2a8b1b351b251b051)) = box21995_13_gram26_run0 := by decide +kernel

private theorem box21995_13_gram26_run : box21995_13_gram22_right.bind (run row21995Orientation.signs 28 0x84a754b1b4a0b460405154b1b4a0b460405154b1b4a04051a8b154b1b4a0b460a1b5a532a2b1a0b1b690a1b8a3b2a0b2a8b1b351b251b051) = box21995_13_gram26_run0 :=
  box21995_13_gram26_run0_eq

private def box21995_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram26_run0 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box21995_13_gram26_left : Option (Grid 12) := box21995_13_gram26_leftRows.map Grid.ofRows
private theorem box21995_13_gram26_left_eq : splitChild? row21995Orientation.signs box21995_13_gram26_run0 0 0 0 5 (171367242271372) false = box21995_13_gram26_left := by decide +kernel

private def box21995_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram26_run0 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box21995_13_gram26_right : Option (Grid 12) := box21995_13_gram26_rightRows.map Grid.ofRows
private theorem box21995_13_gram26_right_eq : splitChild? row21995Orientation.signs box21995_13_gram26_run0 0 0 0 5 (171367242271372) true = box21995_13_gram26_right := by decide +kernel

private def box21995_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram26_left.bind (run row21995Orientation.signs 32 0xa16461b2b642a6b142b1b4a1b461b251b690a1b861a4a1649083815361b2a6b0b6902150213053205310b210321098b390838053a0b2b352a0b1b251b051b321502121305320321098b3b351b25121505310))).map Grid.toRows)
private def box21995_13_gram27_run0 : Option (Grid 12) := box21995_13_gram27_run0Rows.map Grid.ofRows
private theorem box21995_13_gram27_run0_eq : (box21995_13_gram26_left.bind (run row21995Orientation.signs 32 0xa16461b2b642a6b142b1b4a1b461b251b690a1b861a4a1649083815361b2a6b0b6902150213053205310b210321098b390838053a0b2b352a0b1b251b051b321502121305320321098b3b351b25121505310)) = box21995_13_gram27_run0 := by decide +kernel

private def box21995_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram27_run0.bind (run row21995Orientation.signs 9 0xa16461b2b642a6b142b1b4a1b461b251b690))).map Grid.toRows)
private def box21995_13_gram27_run32 : Option (Grid 12) := box21995_13_gram27_run32Rows.map Grid.ofRows
private theorem box21995_13_gram27_run32_eq : (box21995_13_gram27_run0.bind (run row21995Orientation.signs 9 0xa16461b2b642a6b142b1b4a1b461b251b690)) = box21995_13_gram27_run32 := by decide +kernel

private theorem box21995_13_gram27_run : box21995_13_gram26_left.bind (run row21995Orientation.signs 41 0xa16461b2b642a6b142b1b4a1b461b251b690a1b861a4a1649083815361b2a6b0b6902150213053205310b210321098b390838053a0b2b352a0b1b251b051b321502121305320321098b3b351b25121505310) = box21995_13_gram27_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa16461b2b642a6b142b1b4a1b461b251b690a1b861a4a1649083815361b2a6b0b6902150213053205310b210321098b390838053a0b2b352a0b1b251b051b321502121305320321098b3b351b25121505310 box21995_13_gram27_run0_eq (box21995_13_gram27_run32_eq)

def box21995_13_gram27 : Tree 12 := .close 41 0xa16461b2b642a6b142b1b4a1b461b251b690a1b861a4a1649083815361b2a6b0b6902150213053205310b210321098b390838053a0b2b352a0b1b251b051b321502121305320321098b3b351b25121505310
private theorem box21995_13_gram27_checked : box21995_13_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram27_run (by decide +kernel)

private def box21995_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram26_right.bind (run row21995Orientation.signs 32 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b48194b0b4a0b4602130321084ba908340b1b4a0b690b490946098b3908384b140b1849194b091b0b4a0b4609460b31098b38053a0b18451b351b051405121505310))).map Grid.toRows)
private def box21995_13_gram28_run0 : Option (Grid 12) := box21995_13_gram28_run0Rows.map Grid.ofRows
private theorem box21995_13_gram28_run0_eq : (box21995_13_gram26_right.bind (run row21995Orientation.signs 32 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b48194b0b4a0b4602130321084ba908340b1b4a0b690b490946098b3908384b140b1849194b091b0b4a0b4609460b31098b38053a0b18451b351b051405121505310)) = box21995_13_gram28_run0 := by decide +kernel

private def box21995_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram28_run0.bind (run row21995Orientation.signs 18 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b481))).map Grid.toRows)
private def box21995_13_gram28_run32 : Option (Grid 12) := box21995_13_gram28_run32Rows.map Grid.ofRows
private theorem box21995_13_gram28_run32_eq : (box21995_13_gram28_run0.bind (run row21995Orientation.signs 18 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b481)) = box21995_13_gram28_run32 := by decide +kernel

private theorem box21995_13_gram28_run : box21995_13_gram26_right.bind (run row21995Orientation.signs 50 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b48194b0b4a0b4602130321084ba908340b1b4a0b690b490946098b3908384b140b1849194b091b0b4a0b4609460b31098b38053a0b18451b351b051405121505310) = box21995_13_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b48194b0b4a0b4602130321084ba908340b1b4a0b690b490946098b3908384b140b1849194b091b0b4a0b4609460b31098b38053a0b18451b351b051405121505310 box21995_13_gram28_run0_eq (box21995_13_gram28_run32_eq)

def box21995_13_gram28 : Tree 12 := .close 50 0xb264b64242b1b481b251b690b490946084ba40b1b481b49094602130321084ba40b1b48194b0b4a0b4602130321084ba908340b1b4a0b690b490946098b3908384b140b1849194b091b0b4a0b4609460b31098b38053a0b18451b351b051405121505310
private theorem box21995_13_gram28_checked : box21995_13_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram28_run (by decide +kernel)

def box21995_13_gram26 : Tree 12 := .split 28 0x84a754b1b4a0b460405154b1b4a0b460405154b1b4a04051a8b154b1b4a0b460a1b5a532a2b1a0b1b690a1b8a3b2a0b2a8b1b351b251b051 0 5 (171367242271372) box21995_13_gram27 box21995_13_gram28
private theorem box21995_13_gram26_checked : box21995_13_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram26_run box21995_13_gram26_left_eq box21995_13_gram26_right_eq box21995_13_gram27_checked box21995_13_gram28_checked

def box21995_13_gram22 : Tree 12 := .split 16 0x2130321021303210a1b8a1b5a8b2a532b25121303210a3b2b351b25121505310 1 11 (65975744657649) box21995_13_gram23 box21995_13_gram26
private theorem box21995_13_gram22_checked : box21995_13_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram22_run box21995_13_gram22_left_eq box21995_13_gram22_right_eq box21995_13_gram23_checked box21995_13_gram26_checked

private def box21995_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram21_right.bind (run row21995Orientation.signs 16 0xa1b8a8b7a1b5b7817120a5327132703232107385a3b2a0b2b351b25121505310))).map Grid.toRows)
private def box21995_13_gram29_run0 : Option (Grid 12) := box21995_13_gram29_run0Rows.map Grid.ofRows
private theorem box21995_13_gram29_run0_eq : (box21995_13_gram21_right.bind (run row21995Orientation.signs 16 0xa1b8a8b7a1b5b7817120a5327132703232107385a3b2a0b2b351b25121505310)) = box21995_13_gram29_run0 := by decide +kernel

private theorem box21995_13_gram29_run : box21995_13_gram21_right.bind (run row21995Orientation.signs 16 0xa1b8a8b7a1b5b7817120a5327132703232107385a3b2a0b2b351b25121505310) = box21995_13_gram29_run0 :=
  box21995_13_gram29_run0_eq

private def box21995_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram29_run0 0 0 1 11 (65975744657649) false).map Grid.toRows)
private def box21995_13_gram29_left : Option (Grid 12) := box21995_13_gram29_leftRows.map Grid.ofRows
private theorem box21995_13_gram29_left_eq : splitChild? row21995Orientation.signs box21995_13_gram29_run0 0 0 1 11 (65975744657649) false = box21995_13_gram29_left := by decide +kernel

private def box21995_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram29_run0 0 0 1 11 (65975744657649) true).map Grid.toRows)
private def box21995_13_gram29_right : Option (Grid 12) := box21995_13_gram29_rightRows.map Grid.ofRows
private theorem box21995_13_gram29_right_eq : splitChild? row21995Orientation.signs box21995_13_gram29_run0 0 0 1 11 (65975744657649) true = box21995_13_gram29_right := by decide +kernel

private def box21995_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram29_left.bind (run row21995Orientation.signs 32 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0b460a532a8b154b1a2b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a1b598b398b1a0b140b191b061b0b4a0b690b460b310a3b8a1b8a8b1a0b1b051))).map Grid.toRows)
private def box21995_13_gram30_run0 : Option (Grid 12) := box21995_13_gram30_run0Rows.map Grid.ofRows
private theorem box21995_13_gram30_run0_eq : (box21995_13_gram29_left.bind (run row21995Orientation.signs 32 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0b460a532a8b154b1a2b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a1b598b398b1a0b140b191b061b0b4a0b690b460b310a3b8a1b8a8b1a0b1b051)) = box21995_13_gram30_run0 := by decide +kernel

private def box21995_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram30_run0.bind (run row21995Orientation.signs 18 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0))).map Grid.toRows)
private def box21995_13_gram30_run32 : Option (Grid 12) := box21995_13_gram30_run32Rows.map Grid.ofRows
private theorem box21995_13_gram30_run32_eq : (box21995_13_gram30_run0.bind (run row21995Orientation.signs 18 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0)) = box21995_13_gram30_run32 := by decide +kernel

private theorem box21995_13_gram30_run : box21995_13_gram29_left.bind (run row21995Orientation.signs 50 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0b460a532a8b154b1a2b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a1b598b398b1a0b140b191b061b0b4a0b690b460b310a3b8a1b8a8b1a0b1b051) = box21995_13_gram30_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0b460a532a8b154b1a2b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a1b598b398b1a0b140b191b061b0b4a0b690b460b310a3b8a1b8a8b1a0b1b051 box21995_13_gram30_run0_eq (box21995_13_gram30_run32_eq)

private def box21995_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram30_run32 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram30_left : Option (Grid 12) := box21995_13_gram30_leftRows.map Grid.ofRows
private theorem box21995_13_gram30_left_eq : splitChild? row21995Orientation.signs box21995_13_gram30_run32 0 0 0 5 (182108026146858) false = box21995_13_gram30_left := by decide +kernel

private def box21995_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram30_run32 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram30_right : Option (Grid 12) := box21995_13_gram30_rightRows.map Grid.ofRows
private theorem box21995_13_gram30_right_eq : splitChild? row21995Orientation.signs box21995_13_gram30_run32 0 0 0 5 (182108026146858) true = box21995_13_gram30_right := by decide +kernel

private def box21995_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram30_left.bind (run row21995Orientation.signs 27 0xa6b1a641b62161b0b69061a4a1649083a632a2b161b0b690321063b9a3b898b38053a342b3514351b251b051425032502150b6405310))).map Grid.toRows)
private def box21995_13_gram31_run0 : Option (Grid 12) := box21995_13_gram31_run0Rows.map Grid.ofRows
private theorem box21995_13_gram31_run0_eq : (box21995_13_gram30_left.bind (run row21995Orientation.signs 27 0xa6b1a641b62161b0b69061a4a1649083a632a2b161b0b690321063b9a3b898b38053a342b3514351b251b051425032502150b6405310)) = box21995_13_gram31_run0 := by decide +kernel

private theorem box21995_13_gram31_run : box21995_13_gram30_left.bind (run row21995Orientation.signs 27 0xa6b1a641b62161b0b69061a4a1649083a632a2b161b0b690321063b9a3b898b38053a342b3514351b251b051425032502150b6405310) = box21995_13_gram31_run0 :=
  box21995_13_gram31_run0_eq

def box21995_13_gram31 : Tree 12 := .close 27 0xa6b1a641b62161b0b69061a4a1649083a632a2b161b0b690321063b9a3b898b38053a342b3514351b251b051425032502150b6405310
private theorem box21995_13_gram31_checked : box21995_13_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram31_run (by decide +kernel)

private def box21995_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram30_right.bind (run row21995Orientation.signs 32 0xb62161b0b690b64061a49083a632a2b140b1b4a0b4909460321063b9a3b8a16498b390838053a342a632a2b142b1a0b140b1b351b251b051a34194b0b46032502150b6405310))).map Grid.toRows)
private def box21995_13_gram32_run0 : Option (Grid 12) := box21995_13_gram32_run0Rows.map Grid.ofRows
private theorem box21995_13_gram32_run0_eq : (box21995_13_gram30_right.bind (run row21995Orientation.signs 32 0xb62161b0b690b64061a49083a632a2b140b1b4a0b4909460321063b9a3b8a16498b390838053a342a632a2b142b1a0b140b1b351b251b051a34194b0b46032502150b6405310)) = box21995_13_gram32_run0 := by decide +kernel

private def box21995_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram32_run0.bind (run row21995Orientation.signs 3 0xb62161b0b690))).map Grid.toRows)
private def box21995_13_gram32_run32 : Option (Grid 12) := box21995_13_gram32_run32Rows.map Grid.ofRows
private theorem box21995_13_gram32_run32_eq : (box21995_13_gram32_run0.bind (run row21995Orientation.signs 3 0xb62161b0b690)) = box21995_13_gram32_run32 := by decide +kernel

private theorem box21995_13_gram32_run : box21995_13_gram30_right.bind (run row21995Orientation.signs 35 0xb62161b0b690b64061a49083a632a2b140b1b4a0b4909460321063b9a3b8a16498b390838053a342a632a2b142b1a0b140b1b351b251b051a34194b0b46032502150b6405310) = box21995_13_gram32_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb62161b0b690b64061a49083a632a2b140b1b4a0b4909460321063b9a3b8a16498b390838053a342a632a2b142b1a0b140b1b351b251b051a34194b0b46032502150b6405310 box21995_13_gram32_run0_eq (box21995_13_gram32_run32_eq)

def box21995_13_gram32 : Tree 12 := .close 35 0xb62161b0b690b64061a49083a632a2b140b1b4a0b4909460321063b9a3b8a16498b390838053a342a632a2b142b1a0b140b1b351b251b051a34194b0b46032502150b6405310
private theorem box21995_13_gram32_checked : box21995_13_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram32_run (by decide +kernel)

def box21995_13_gram30 : Tree 12 := .split 50 0x63b9a3b8a1b5b4a040b14351b4a0b46040b1a6b0b4a0b46040b1b4a0b460b64040b1b4a0b460a532a8b154b1a2b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a1b598b398b1a0b140b191b061b0b4a0b690b460b310a3b8a1b8a8b1a0b1b051 0 5 (182108026146858) box21995_13_gram31 box21995_13_gram32
private theorem box21995_13_gram30_checked : box21995_13_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram30_run box21995_13_gram30_left_eq box21995_13_gram30_right_eq box21995_13_gram31_checked box21995_13_gram32_checked

private def box21995_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram29_right.bind (run row21995Orientation.signs 22 0x40b1b4a0b46040b1b4a0b46040b18451b4a054b140b1b4a084a798b374b1a0b1b690b460b310a1b8a8b1b051))).map Grid.toRows)
private def box21995_13_gram33_run0 : Option (Grid 12) := box21995_13_gram33_run0Rows.map Grid.ofRows
private theorem box21995_13_gram33_run0_eq : (box21995_13_gram29_right.bind (run row21995Orientation.signs 22 0x40b1b4a0b46040b1b4a0b46040b18451b4a054b140b1b4a084a798b374b1a0b1b690b460b310a1b8a8b1b051)) = box21995_13_gram33_run0 := by decide +kernel

private theorem box21995_13_gram33_run : box21995_13_gram29_right.bind (run row21995Orientation.signs 22 0x40b1b4a0b46040b1b4a0b46040b18451b4a054b140b1b4a084a798b374b1a0b1b690b460b310a1b8a8b1b051) = box21995_13_gram33_run0 :=
  box21995_13_gram33_run0_eq

private def box21995_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram33_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram33_left : Option (Grid 12) := box21995_13_gram33_leftRows.map Grid.ofRows
private theorem box21995_13_gram33_left_eq : splitChild? row21995Orientation.signs box21995_13_gram33_run0 0 0 0 5 (182108026146858) false = box21995_13_gram33_left := by decide +kernel

private def box21995_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram33_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram33_right : Option (Grid 12) := box21995_13_gram33_rightRows.map Grid.ofRows
private theorem box21995_13_gram33_right_eq : splitChild? row21995Orientation.signs box21995_13_gram33_run0 0 0 0 5 (182108026146858) true = box21995_13_gram33_right := by decide +kernel

private def box21995_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram33_left.bind (run row21995Orientation.signs 32 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460984084baa0b484b140b1b4a0b690b490946098b39083825340b1b4a0b4909460b310321098b390838053a0b2a0b140b1b351b251b05194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_13_gram34_run0 : Option (Grid 12) := box21995_13_gram34_run0Rows.map Grid.ofRows
private theorem box21995_13_gram34_run0_eq : (box21995_13_gram33_left.bind (run row21995Orientation.signs 32 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460984084baa0b484b140b1b4a0b690b490946098b39083825340b1b4a0b4909460b310321098b390838053a0b2a0b140b1b351b251b05194b0b4a0b46021505310)) = box21995_13_gram34_run0 := by decide +kernel

private def box21995_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram34_run0.bind (run row21995Orientation.signs 17 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460))).map Grid.toRows)
private def box21995_13_gram34_run32 : Option (Grid 12) := box21995_13_gram34_run32Rows.map Grid.ofRows
private theorem box21995_13_gram34_run32_eq : (box21995_13_gram34_run0.bind (run row21995Orientation.signs 17 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460)) = box21995_13_gram34_run32 := by decide +kernel

private theorem box21995_13_gram34_run : box21995_13_gram33_left.bind (run row21995Orientation.signs 49 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460984084baa0b484b140b1b4a0b690b490946098b39083825340b1b4a0b4909460b310321098b390838053a0b2a0b140b1b351b251b05194b0b4a0b46021505310) = box21995_13_gram34_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460984084baa0b484b140b1b4a0b690b490946098b39083825340b1b4a0b4909460b310321098b390838053a0b2a0b140b1b351b251b05194b0b4a0b46021505310 box21995_13_gram34_run0_eq (box21995_13_gram34_run32_eq)

def box21995_13_gram34 : Tree 12 := .close 49 0xb064604242b140b1b481b690b490946084ba42969283908340b1b48194b0b4a0b460984084baa0b484b140b1b4a0b690b490946098b39083825340b1b4a0b4909460b310321098b390838053a0b2a0b140b1b351b251b05194b0b4a0b46021505310
private theorem box21995_13_gram34_checked : box21995_13_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram34_run (by decide +kernel)

private def box21995_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram33_right.bind (run row21995Orientation.signs 32 0xb26442b1b481b690b4909460b64084ba81baa1b4908340b1b4a0b490946098b3908340b194b0b4a0b4909460b31098b390838053a0b140b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_13_gram35_run0 : Option (Grid 12) := box21995_13_gram35_run0Rows.map Grid.ofRows
private theorem box21995_13_gram35_run0_eq : (box21995_13_gram33_right.bind (run row21995Orientation.signs 32 0xb26442b1b481b690b4909460b64084ba81baa1b4908340b1b4a0b490946098b3908340b194b0b4a0b4909460b31098b390838053a0b140b1b351b251b051b4a0b46021505310)) = box21995_13_gram35_run0 := by decide +kernel

private def box21995_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram35_run0.bind (run row21995Orientation.signs 3 0xb26442b1b481))).map Grid.toRows)
private def box21995_13_gram35_run32 : Option (Grid 12) := box21995_13_gram35_run32Rows.map Grid.ofRows
private theorem box21995_13_gram35_run32_eq : (box21995_13_gram35_run0.bind (run row21995Orientation.signs 3 0xb26442b1b481)) = box21995_13_gram35_run32 := by decide +kernel

private theorem box21995_13_gram35_run : box21995_13_gram33_right.bind (run row21995Orientation.signs 35 0xb26442b1b481b690b4909460b64084ba81baa1b4908340b1b4a0b490946098b3908340b194b0b4a0b4909460b31098b390838053a0b140b1b351b251b051b4a0b46021505310) = box21995_13_gram35_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb26442b1b481b690b4909460b64084ba81baa1b4908340b1b4a0b490946098b3908340b194b0b4a0b4909460b31098b390838053a0b140b1b351b251b051b4a0b46021505310 box21995_13_gram35_run0_eq (box21995_13_gram35_run32_eq)

def box21995_13_gram35 : Tree 12 := .close 35 0xb26442b1b481b690b4909460b64084ba81baa1b4908340b1b4a0b490946098b3908340b194b0b4a0b4909460b31098b390838053a0b140b1b351b251b051b4a0b46021505310
private theorem box21995_13_gram35_checked : box21995_13_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram35_run (by decide +kernel)

def box21995_13_gram33 : Tree 12 := .split 22 0x40b1b4a0b46040b1b4a0b46040b18451b4a054b140b1b4a084a798b374b1a0b1b690b460b310a1b8a8b1b051 0 5 (182108026146858) box21995_13_gram34 box21995_13_gram35
private theorem box21995_13_gram33_checked : box21995_13_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram33_run box21995_13_gram33_left_eq box21995_13_gram33_right_eq box21995_13_gram34_checked box21995_13_gram35_checked

def box21995_13_gram29 : Tree 12 := .split 16 0xa1b8a8b7a1b5b7817120a5327132703232107385a3b2a0b2b351b25121505310 1 11 (65975744657649) box21995_13_gram30 box21995_13_gram33
private theorem box21995_13_gram29_checked : box21995_13_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram29_run box21995_13_gram29_left_eq box21995_13_gram29_right_eq box21995_13_gram30_checked box21995_13_gram33_checked

def box21995_13_gram21 : Tree 12 := .split 1 0xb310 0 5 (176737634209115) box21995_13_gram22 box21995_13_gram29
theorem box21995_13_gram21_checked : box21995_13_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram21_run box21995_13_gram21_left_eq box21995_13_gram21_right_eq box21995_13_gram22_checked box21995_13_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
