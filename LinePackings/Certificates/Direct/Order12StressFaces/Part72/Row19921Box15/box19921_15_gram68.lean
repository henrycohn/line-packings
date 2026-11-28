module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram18_right.bind (run row19921Orientation.signs 7 0x70b37081a051a1b381b3b051b031))).map Grid.toRows)
private def box19921_15_gram68_run0 : Option (Grid 12) := box19921_15_gram68_run0Rows.map Grid.ofRows
private theorem box19921_15_gram68_run0_eq : (box19921_15_gram18_right.bind (run row19921Orientation.signs 7 0x70b37081a051a1b381b3b051b031)) = box19921_15_gram68_run0 := by decide +kernel

private theorem box19921_15_gram68_run : box19921_15_gram18_right.bind (run row19921Orientation.signs 7 0x70b37081a051a1b381b3b051b031) = box19921_15_gram68_run0 :=
  box19921_15_gram68_run0_eq

private def box19921_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram68_run0 0 0 3 11 (-98569278431198) false).map Grid.toRows)
private def box19921_15_gram68_left : Option (Grid 12) := box19921_15_gram68_leftRows.map Grid.ofRows
private theorem box19921_15_gram68_left_eq : splitChild? row19921Orientation.signs box19921_15_gram68_run0 0 0 3 11 (-98569278431198) false = box19921_15_gram68_left := by decide +kernel

private def box19921_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram68_run0 0 0 3 11 (-98569278431198) true).map Grid.toRows)
private def box19921_15_gram68_right : Option (Grid 12) := box19921_15_gram68_rightRows.map Grid.ofRows
private theorem box19921_15_gram68_right_eq : splitChild? row19921Orientation.signs box19921_15_gram68_run0 0 0 3 11 (-98569278431198) true = box19921_15_gram68_right := by decide +kernel

private def box19921_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram68_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram69_run0 : Option (Grid 12) := box19921_15_gram69_run0Rows.map Grid.ofRows
private theorem box19921_15_gram69_run0_eq : (box19921_15_gram68_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram69_run0 := by decide +kernel

private theorem box19921_15_gram69_run : box19921_15_gram68_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram69_run0 :=
  box19921_15_gram69_run0_eq

def box19921_15_gram69 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram69_checked : box19921_15_gram69.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram69_run (by decide +kernel)

private def box19921_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram68_right.bind (run row19921Orientation.signs 6 0x6152807365b2a3b787b3b073))).map Grid.toRows)
private def box19921_15_gram70_run0 : Option (Grid 12) := box19921_15_gram70_run0Rows.map Grid.ofRows
private theorem box19921_15_gram70_run0_eq : (box19921_15_gram68_right.bind (run row19921Orientation.signs 6 0x6152807365b2a3b787b3b073)) = box19921_15_gram70_run0 := by decide +kernel

private theorem box19921_15_gram70_run : box19921_15_gram68_right.bind (run row19921Orientation.signs 6 0x6152807365b2a3b787b3b073) = box19921_15_gram70_run0 :=
  box19921_15_gram70_run0_eq

private def box19921_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram70_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box19921_15_gram70_left : Option (Grid 12) := box19921_15_gram70_leftRows.map Grid.ofRows
private theorem box19921_15_gram70_left_eq : splitChild? row19921Orientation.signs box19921_15_gram70_run0 0 0 1 11 (110002405984511) false = box19921_15_gram70_left := by decide +kernel

private def box19921_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram70_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box19921_15_gram70_right : Option (Grid 12) := box19921_15_gram70_rightRows.map Grid.ofRows
private theorem box19921_15_gram70_right_eq : splitChild? row19921Orientation.signs box19921_15_gram70_run0 0 0 1 11 (110002405984511) true = box19921_15_gram70_right := by decide +kernel

private def box19921_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram70_left.bind (run row19921Orientation.signs 11 0x2130321064b0b4802130321021b5b253605250b1b051))).map Grid.toRows)
private def box19921_15_gram71_run0 : Option (Grid 12) := box19921_15_gram71_run0Rows.map Grid.ofRows
private theorem box19921_15_gram71_run0_eq : (box19921_15_gram70_left.bind (run row19921Orientation.signs 11 0x2130321064b0b4802130321021b5b253605250b1b051)) = box19921_15_gram71_run0 := by decide +kernel

private theorem box19921_15_gram71_run : box19921_15_gram70_left.bind (run row19921Orientation.signs 11 0x2130321064b0b4802130321021b5b253605250b1b051) = box19921_15_gram71_run0 :=
  box19921_15_gram71_run0_eq

private def box19921_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram71_run0 0 0 3 11 (-93976420036605) false).map Grid.toRows)
private def box19921_15_gram71_left : Option (Grid 12) := box19921_15_gram71_leftRows.map Grid.ofRows
private theorem box19921_15_gram71_left_eq : splitChild? row19921Orientation.signs box19921_15_gram71_run0 0 0 3 11 (-93976420036605) false = box19921_15_gram71_left := by decide +kernel

private def box19921_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram71_run0 0 0 3 11 (-93976420036605) true).map Grid.toRows)
private def box19921_15_gram71_right : Option (Grid 12) := box19921_15_gram71_rightRows.map Grid.ofRows
private theorem box19921_15_gram71_right_eq : splitChild? row19921Orientation.signs box19921_15_gram71_run0 0 0 3 11 (-93976420036605) true = box19921_15_gram71_right := by decide +kernel

private def box19921_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram71_left.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253a25363b142b1b4a12130321043a742a621b561a4a1b3a263b253a25364b163b1b4a161b063a021303210a3b721b561a4a5b3a1b3a0b3b253605253b150b1b031))).map Grid.toRows)
private def box19921_15_gram72_run0 : Option (Grid 12) := box19921_15_gram72_run0Rows.map Grid.ofRows
private theorem box19921_15_gram72_run0_eq : (box19921_15_gram71_left.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253a25363b142b1b4a12130321043a742a621b561a4a1b3a263b253a25364b163b1b4a161b063a021303210a3b721b561a4a5b3a1b3a0b3b253605253b150b1b031)) = box19921_15_gram72_run0 := by decide +kernel

private def box19921_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram72_run0.bind (run row19921Orientation.signs 18 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253))).map Grid.toRows)
private def box19921_15_gram72_run32 : Option (Grid 12) := box19921_15_gram72_run32Rows.map Grid.ofRows
private theorem box19921_15_gram72_run32_eq : (box19921_15_gram72_run0.bind (run row19921Orientation.signs 18 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253)) = box19921_15_gram72_run32 := by decide +kernel

private theorem box19921_15_gram72_run : box19921_15_gram71_left.bind (run row19921Orientation.signs 50 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253a25363b142b1b4a12130321043a742a621b561a4a1b3a263b253a25364b163b1b4a161b063a021303210a3b721b561a4a5b3a1b3a0b3b253605253b150b1b031) = box19921_15_gram72_run32 :=
  run_from_eq row19921Orientation.signs 32 18 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253a25363b142b1b4a12130321043a742a621b561a4a1b3a263b253a25364b163b1b4a161b063a021303210a3b721b561a4a5b3a1b3a0b3b253605253b150b1b031 box19921_15_gram72_run0_eq (box19921_15_gram72_run32_eq)

def box19921_15_gram72 : Tree 12 := .close 50 0xa24343a2423143212130321042a621a4a263a25343a242b12130321042a621a4a263b253a25363b142b1b4a12130321043a742a621b561a4a1b3a263b253a25364b163b1b4a161b063a021303210a3b721b561a4a5b3a1b3a0b3b253605253b150b1b031
private theorem box19921_15_gram72_checked : box19921_15_gram72.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram72_run (by decide +kernel)

private def box19921_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram71_right.bind (run row19921Orientation.signs 4 0xa3b761a487b3a1b3))).map Grid.toRows)
private def box19921_15_gram73_run0 : Option (Grid 12) := box19921_15_gram73_run0Rows.map Grid.ofRows
private theorem box19921_15_gram73_run0_eq : (box19921_15_gram71_right.bind (run row19921Orientation.signs 4 0xa3b761a487b3a1b3)) = box19921_15_gram73_run0 := by decide +kernel

private theorem box19921_15_gram73_run : box19921_15_gram71_right.bind (run row19921Orientation.signs 4 0xa3b761a487b3a1b3) = box19921_15_gram73_run0 :=
  box19921_15_gram73_run0_eq

private def box19921_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram73_run0 0 0 1 11 (107331538183480) false).map Grid.toRows)
private def box19921_15_gram73_left : Option (Grid 12) := box19921_15_gram73_leftRows.map Grid.ofRows
private theorem box19921_15_gram73_left_eq : splitChild? row19921Orientation.signs box19921_15_gram73_run0 0 0 1 11 (107331538183480) false = box19921_15_gram73_left := by decide +kernel

private def box19921_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram73_run0 0 0 1 11 (107331538183480) true).map Grid.toRows)
private def box19921_15_gram73_right : Option (Grid 12) := box19921_15_gram73_rightRows.map Grid.ofRows
private theorem box19921_15_gram73_right_eq : splitChild? row19921Orientation.signs box19921_15_gram73_run0 0 0 1 11 (107331538183480) true = box19921_15_gram73_right := by decide +kernel

private def box19921_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram73_left.bind (run row19921Orientation.signs 28 0x64b161a461b264b1b2512130321021b5b25361b2b251b4802130321021b58073b25361b021303210a1b521b5a5b370b3b25353b160b1b051))).map Grid.toRows)
private def box19921_15_gram74_run0 : Option (Grid 12) := box19921_15_gram74_run0Rows.map Grid.ofRows
private theorem box19921_15_gram74_run0_eq : (box19921_15_gram73_left.bind (run row19921Orientation.signs 28 0x64b161a461b264b1b2512130321021b5b25361b2b251b4802130321021b58073b25361b021303210a1b521b5a5b370b3b25353b160b1b051)) = box19921_15_gram74_run0 := by decide +kernel

private theorem box19921_15_gram74_run : box19921_15_gram73_left.bind (run row19921Orientation.signs 28 0x64b161a461b264b1b2512130321021b5b25361b2b251b4802130321021b58073b25361b021303210a1b521b5a5b370b3b25353b160b1b051) = box19921_15_gram74_run0 :=
  box19921_15_gram74_run0_eq

private def box19921_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram74_run0 0 0 3 11 (-91679990839308) false).map Grid.toRows)
private def box19921_15_gram74_left : Option (Grid 12) := box19921_15_gram74_leftRows.map Grid.ofRows
private theorem box19921_15_gram74_left_eq : splitChild? row19921Orientation.signs box19921_15_gram74_run0 0 0 3 11 (-91679990839308) false = box19921_15_gram74_left := by decide +kernel

private def box19921_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram74_run0 0 0 3 11 (-91679990839308) true).map Grid.toRows)
private def box19921_15_gram74_right : Option (Grid 12) := box19921_15_gram74_rightRows.map Grid.ofRows
private theorem box19921_15_gram74_right_eq : splitChild? row19921Orientation.signs box19921_15_gram74_run0 0 0 3 11 (-91679990839308) true = box19921_15_gram74_right := by decide +kernel

private def box19921_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram74_left.bind (run row19921Orientation.signs 32 0x42a3a263a24343a24231432121306320321043ba42a6a263a25343b160b1b4a1b42121306320321042a621b561a4a1b3a263b253a25364b163b142b160b1b4a163b021303210a3b721b561a4a5b3a1b3b073b25353b1))).map Grid.toRows)
private def box19921_15_gram75_run0 : Option (Grid 12) := box19921_15_gram75_run0Rows.map Grid.ofRows
private theorem box19921_15_gram75_run0_eq : (box19921_15_gram74_left.bind (run row19921Orientation.signs 32 0x42a3a263a24343a24231432121306320321043ba42a6a263a25343b160b1b4a1b42121306320321042a621b561a4a1b3a263b253a25364b163b142b160b1b4a163b021303210a3b721b561a4a5b3a1b3b073b25353b1)) = box19921_15_gram75_run0 := by decide +kernel

private def box19921_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram75_run0.bind (run row19921Orientation.signs 11 0x42a3a263a24343a24231432121306320321043ba42a6))).map Grid.toRows)
private def box19921_15_gram75_run32 : Option (Grid 12) := box19921_15_gram75_run32Rows.map Grid.ofRows
private theorem box19921_15_gram75_run32_eq : (box19921_15_gram75_run0.bind (run row19921Orientation.signs 11 0x42a3a263a24343a24231432121306320321043ba42a6)) = box19921_15_gram75_run32 := by decide +kernel

private theorem box19921_15_gram75_run : box19921_15_gram74_left.bind (run row19921Orientation.signs 43 0x42a3a263a24343a24231432121306320321043ba42a6a263a25343b160b1b4a1b42121306320321042a621b561a4a1b3a263b253a25364b163b142b160b1b4a163b021303210a3b721b561a4a5b3a1b3b073b25353b1) = box19921_15_gram75_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0x42a3a263a24343a24231432121306320321043ba42a6a263a25343b160b1b4a1b42121306320321042a621b561a4a1b3a263b253a25364b163b142b160b1b4a163b021303210a3b721b561a4a5b3a1b3b073b25353b1 box19921_15_gram75_run0_eq (box19921_15_gram75_run32_eq)

def box19921_15_gram75 : Tree 12 := .close 43 0x42a3a263a24343a24231432121306320321043ba42a6a263a25343b160b1b4a1b42121306320321042a621b561a4a1b3a263b253a25364b163b142b160b1b4a163b021303210a3b721b561a4a5b3a1b3b073b25353b1
private theorem box19921_15_gram75_checked : box19921_15_gram75.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram75_run (by decide +kernel)

private def box19921_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram74_right.bind (run row19921Orientation.signs 32 0x42a3a24343a2423143212130321043ba42a6a26343b1b42121306320321042a621b5a263b253a25360b1b4a121306320321061a4a1b364b160b1b4a1427163b021303210a3b7a1b521b561a4a5b372b3a1b3b073b253))).map Grid.toRows)
private def box19921_15_gram76_run0 : Option (Grid 12) := box19921_15_gram76_run0Rows.map Grid.ofRows
private theorem box19921_15_gram76_run0_eq : (box19921_15_gram74_right.bind (run row19921Orientation.signs 32 0x42a3a24343a2423143212130321043ba42a6a26343b1b42121306320321042a621b5a263b253a25360b1b4a121306320321061a4a1b364b160b1b4a1427163b021303210a3b7a1b521b561a4a5b372b3a1b3b073b253)) = box19921_15_gram76_run0 := by decide +kernel

private def box19921_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram76_run0.bind (run row19921Orientation.signs 11 0x42a3a24343a2423143212130321043ba42a6a26343b1))).map Grid.toRows)
private def box19921_15_gram76_run32 : Option (Grid 12) := box19921_15_gram76_run32Rows.map Grid.ofRows
private theorem box19921_15_gram76_run32_eq : (box19921_15_gram76_run0.bind (run row19921Orientation.signs 11 0x42a3a24343a2423143212130321043ba42a6a26343b1)) = box19921_15_gram76_run32 := by decide +kernel

private theorem box19921_15_gram76_run : box19921_15_gram74_right.bind (run row19921Orientation.signs 43 0x42a3a24343a2423143212130321043ba42a6a26343b1b42121306320321042a621b5a263b253a25360b1b4a121306320321061a4a1b364b160b1b4a1427163b021303210a3b7a1b521b561a4a5b372b3a1b3b073b253) = box19921_15_gram76_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0x42a3a24343a2423143212130321043ba42a6a26343b1b42121306320321042a621b5a263b253a25360b1b4a121306320321061a4a1b364b160b1b4a1427163b021303210a3b7a1b521b561a4a5b372b3a1b3b073b253 box19921_15_gram76_run0_eq (box19921_15_gram76_run32_eq)

def box19921_15_gram76 : Tree 12 := .close 43 0x42a3a24343a2423143212130321043ba42a6a26343b1b42121306320321042a621b5a263b253a25360b1b4a121306320321061a4a1b364b160b1b4a1427163b021303210a3b7a1b521b561a4a5b372b3a1b3b073b253
private theorem box19921_15_gram76_checked : box19921_15_gram76.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram76_run (by decide +kernel)

def box19921_15_gram74 : Tree 12 := .split 28 0x64b161a461b264b1b2512130321021b5b25361b2b251b4802130321021b58073b25361b021303210a1b521b5a5b370b3b25353b160b1b051 3 11 (-91679990839308) box19921_15_gram75 box19921_15_gram76
private theorem box19921_15_gram74_checked : box19921_15_gram74.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram74_run box19921_15_gram74_left_eq box19921_15_gram74_right_eq box19921_15_gram75_checked box19921_15_gram76_checked

private def box19921_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram73_right.bind (run row19921Orientation.signs 32 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25321306320321060b12130321021b543a561a4b25364b154b1b4a1b471547163b061b02130321021b5a5b3a1b371b3b253605253b160b150b1b051b031))).map Grid.toRows)
private def box19921_15_gram77_run0 : Option (Grid 12) := box19921_15_gram77_run0Rows.map Grid.ofRows
private theorem box19921_15_gram77_run0_eq : (box19921_15_gram73_right.bind (run row19921Orientation.signs 32 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25321306320321060b12130321021b543a561a4b25364b154b1b4a1b471547163b061b02130321021b5a5b3a1b371b3b253605253b160b150b1b051b031)) = box19921_15_gram77_run0 := by decide +kernel

private def box19921_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram77_run0.bind (run row19921Orientation.signs 32 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263))).map Grid.toRows)
private def box19921_15_gram77_run32 : Option (Grid 12) := box19921_15_gram77_run32Rows.map Grid.ofRows
private theorem box19921_15_gram77_run32_eq : (box19921_15_gram77_run0.bind (run row19921Orientation.signs 32 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263)) = box19921_15_gram77_run32 := by decide +kernel

private def box19921_15_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram77_run32.bind (run row19921Orientation.signs 31 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263))).map Grid.toRows)
private def box19921_15_gram77_run64 : Option (Grid 12) := box19921_15_gram77_run64Rows.map Grid.ofRows
private theorem box19921_15_gram77_run64_eq : (box19921_15_gram77_run32.bind (run row19921Orientation.signs 31 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263)) = box19921_15_gram77_run64 := by decide +kernel

private theorem box19921_15_gram77_run : box19921_15_gram73_right.bind (run row19921Orientation.signs 95 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25321306320321060b12130321021b543a561a4b25364b154b1b4a1b471547163b061b02130321021b5a5b3a1b371b3b253605253b160b150b1b051b031) = box19921_15_gram77_run64 :=
  run_from_eq row19921Orientation.signs 32 63 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25321306320321060b12130321021b543a561a4b25364b154b1b4a1b471547163b061b02130321021b5a5b3a1b371b3b253605253b160b150b1b051b031 box19921_15_gram77_run0_eq (run_from_eq row19921Orientation.signs 32 31 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263 box19921_15_gram77_run32_eq (box19921_15_gram77_run64_eq))

private def box19921_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram77_run64 0 0 3 11 (-91679990839308) false).map Grid.toRows)
private def box19921_15_gram77_left : Option (Grid 12) := box19921_15_gram77_leftRows.map Grid.ofRows
private theorem box19921_15_gram77_left_eq : splitChild? row19921Orientation.signs box19921_15_gram77_run64 0 0 3 11 (-91679990839308) false = box19921_15_gram77_left := by decide +kernel

private def box19921_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram77_run64 0 0 3 11 (-91679990839308) true).map Grid.toRows)
private def box19921_15_gram77_right : Option (Grid 12) := box19921_15_gram77_rightRows.map Grid.ofRows
private theorem box19921_15_gram77_right_eq : splitChild? row19921Orientation.signs box19921_15_gram77_run64 0 0 3 11 (-91679990839308) true = box19921_15_gram77_right := by decide +kernel

private def box19921_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram77_left.bind (run row19921Orientation.signs 7 0x42a3a263a24363b1432121303210))).map Grid.toRows)
private def box19921_15_gram78_run0 : Option (Grid 12) := box19921_15_gram78_run0Rows.map Grid.ofRows
private theorem box19921_15_gram78_run0_eq : (box19921_15_gram77_left.bind (run row19921Orientation.signs 7 0x42a3a263a24363b1432121303210)) = box19921_15_gram78_run0 := by decide +kernel

private theorem box19921_15_gram78_run : box19921_15_gram77_left.bind (run row19921Orientation.signs 7 0x42a3a263a24363b1432121303210) = box19921_15_gram78_run0 :=
  box19921_15_gram78_run0_eq

def box19921_15_gram78 : Tree 12 := .close 7 0x42a3a263a24363b1432121303210
private theorem box19921_15_gram78_checked : box19921_15_gram78.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram78_run (by decide +kernel)

private def box19921_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram77_right.bind (run row19921Orientation.signs 7 0x32a4a263a2434231432121303210))).map Grid.toRows)
private def box19921_15_gram79_run0 : Option (Grid 12) := box19921_15_gram79_run0Rows.map Grid.ofRows
private theorem box19921_15_gram79_run0_eq : (box19921_15_gram77_right.bind (run row19921Orientation.signs 7 0x32a4a263a2434231432121303210)) = box19921_15_gram79_run0 := by decide +kernel

private theorem box19921_15_gram79_run : box19921_15_gram77_right.bind (run row19921Orientation.signs 7 0x32a4a263a2434231432121303210) = box19921_15_gram79_run0 :=
  box19921_15_gram79_run0_eq

def box19921_15_gram79 : Tree 12 := .close 7 0x32a4a263a2434231432121303210
private theorem box19921_15_gram79_checked : box19921_15_gram79.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram79_run (by decide +kernel)

def box19921_15_gram77 : Tree 12 := .split 95 0x43ba42a621a4a263a2534231b4212130321043ba42a621a4a263b253a25343b14231b4212130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b5a25343a2423121303210a25343a24231a263b25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25321306320321060b12130321021b543a561a4b25364b154b1b4a1b471547163b061b02130321021b5a5b3a1b371b3b253605253b160b150b1b051b031 3 11 (-91679990839308) box19921_15_gram78 box19921_15_gram79
private theorem box19921_15_gram77_checked : box19921_15_gram77.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram77_run box19921_15_gram77_left_eq box19921_15_gram77_right_eq box19921_15_gram78_checked box19921_15_gram79_checked

def box19921_15_gram73 : Tree 12 := .split 4 0xa3b761a487b3a1b3 1 11 (107331538183480) box19921_15_gram74 box19921_15_gram77
private theorem box19921_15_gram73_checked : box19921_15_gram73.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram73_run box19921_15_gram73_left_eq box19921_15_gram73_right_eq box19921_15_gram74_checked box19921_15_gram77_checked

def box19921_15_gram71 : Tree 12 := .split 11 0x2130321064b0b4802130321021b5b253605250b1b051 3 11 (-93976420036605) box19921_15_gram72 box19921_15_gram73
private theorem box19921_15_gram71_checked : box19921_15_gram71.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram71_run box19921_15_gram71_left_eq box19921_15_gram71_right_eq box19921_15_gram72_checked box19921_15_gram73_checked

private def box19921_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram70_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a621a4a263a253321042a621b5a263b253a25363b142b12130321021b561a4b25364b1b4a1437163b061b02130321021b5a5b3a1b3a0b3b253605253b150b1b031))).map Grid.toRows)
private def box19921_15_gram80_run0 : Option (Grid 12) := box19921_15_gram80_run0Rows.map Grid.ofRows
private theorem box19921_15_gram80_run0_eq : (box19921_15_gram70_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a621a4a263a253321042a621b5a263b253a25363b142b12130321021b561a4b25364b1b4a1437163b061b02130321021b5a5b3a1b3a0b3b253605253b150b1b031)) = box19921_15_gram80_run0 := by decide +kernel

private def box19921_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram80_run0.bind (run row19921Orientation.signs 17 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a6))).map Grid.toRows)
private def box19921_15_gram80_run32 : Option (Grid 12) := box19921_15_gram80_run32Rows.map Grid.ofRows
private theorem box19921_15_gram80_run32_eq : (box19921_15_gram80_run0.bind (run row19921Orientation.signs 17 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a6)) = box19921_15_gram80_run32 := by decide +kernel

private theorem box19921_15_gram80_run : box19921_15_gram70_right.bind (run row19921Orientation.signs 49 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a621a4a263a253321042a621b5a263b253a25363b142b12130321021b561a4b25364b1b4a1437163b061b02130321021b5a5b3a1b3a0b3b253605253b150b1b031) = box19921_15_gram80_run32 :=
  run_from_eq row19921Orientation.signs 32 17 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a621a4a263a253321042a621b5a263b253a25363b142b12130321021b561a4b25364b1b4a1437163b061b02130321021b5a5b3a1b3a0b3b253605253b150b1b031 box19921_15_gram80_run0_eq (box19921_15_gram80_run32_eq)

def box19921_15_gram80 : Tree 12 := .close 49 0xa04343a2a0424231403143212130321042a621a4a263a25343a242b12130321042a621a4a263a253321042a621b5a263b253a25363b142b12130321021b561a4b25364b1b4a1437163b061b02130321021b5a5b3a1b3a0b3b253605253b150b1b031
private theorem box19921_15_gram80_checked : box19921_15_gram80.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram80_run (by decide +kernel)

def box19921_15_gram70 : Tree 12 := .split 6 0x6152807365b2a3b787b3b073 1 11 (110002405984511) box19921_15_gram71 box19921_15_gram80
private theorem box19921_15_gram70_checked : box19921_15_gram70.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram70_run box19921_15_gram70_left_eq box19921_15_gram70_right_eq box19921_15_gram71_checked box19921_15_gram80_checked

def box19921_15_gram68 : Tree 12 := .split 7 0x70b37081a051a1b381b3b051b031 3 11 (-98569278431198) box19921_15_gram69 box19921_15_gram70
theorem box19921_15_gram68_checked : box19921_15_gram68.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram68_run box19921_15_gram68_left_eq box19921_15_gram68_right_eq box19921_15_gram69_checked box19921_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
