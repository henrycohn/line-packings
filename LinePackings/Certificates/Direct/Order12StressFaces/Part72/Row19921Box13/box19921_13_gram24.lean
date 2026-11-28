module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

/-! # Gram checks for row 19921 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram10_right.bind (run row19921Orientation.signs 5 0x7081a051a1b781b3b051))).map Grid.toRows)
private def box19921_13_gram24_run0 : Option (Grid 12) := box19921_13_gram24_run0Rows.map Grid.ofRows
private theorem box19921_13_gram24_run0_eq : (box19921_13_gram10_right.bind (run row19921Orientation.signs 5 0x7081a051a1b781b3b051)) = box19921_13_gram24_run0 := by decide +kernel

private theorem box19921_13_gram24_run : box19921_13_gram10_right.bind (run row19921Orientation.signs 5 0x7081a051a1b781b3b051) = box19921_13_gram24_run0 :=
  box19921_13_gram24_run0_eq

private def box19921_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram24_run0 0 0 3 11 (-97038818072758) false).map Grid.toRows)
private def box19921_13_gram24_left : Option (Grid 12) := box19921_13_gram24_leftRows.map Grid.ofRows
private theorem box19921_13_gram24_left_eq : splitChild? row19921Orientation.signs box19921_13_gram24_run0 0 0 3 11 (-97038818072758) false = box19921_13_gram24_left := by decide +kernel

private def box19921_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram24_run0 0 0 3 11 (-97038818072758) true).map Grid.toRows)
private def box19921_13_gram24_right : Option (Grid 12) := box19921_13_gram24_rightRows.map Grid.ofRows
private theorem box19921_13_gram24_right_eq : splitChild? row19921Orientation.signs box19921_13_gram24_run0 0 0 3 11 (-97038818072758) true = box19921_13_gram24_right := by decide +kernel

private def box19921_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram24_left.bind (run row19921Orientation.signs 32 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0b3a742a661b561a4a5b3a1b3a0b3b6a3a263b253a253653263b153b163b03210a3b7b3a761a4a5b3a1b364b163b1b4a161b0a3b7a1b32153605253b150b1b031))).map Grid.toRows)
private def box19921_13_gram25_run0 : Option (Grid 12) := box19921_13_gram25_run0Rows.map Grid.ofRows
private theorem box19921_13_gram25_run0_eq : (box19921_13_gram24_left.bind (run row19921Orientation.signs 32 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0b3a742a661b561a4a5b3a1b3a0b3b6a3a263b253a253653263b153b163b03210a3b7b3a761a4a5b3a1b364b163b1b4a161b0a3b7a1b32153605253b150b1b031)) = box19921_13_gram25_run0 := by decide +kernel

private def box19921_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram25_run0.bind (run row19921Orientation.signs 19 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0))).map Grid.toRows)
private def box19921_13_gram25_run32 : Option (Grid 12) := box19921_13_gram25_run32Rows.map Grid.ofRows
private theorem box19921_13_gram25_run32_eq : (box19921_13_gram25_run0.bind (run row19921Orientation.signs 19 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0)) = box19921_13_gram25_run32 := by decide +kernel

private theorem box19921_13_gram25_run : box19921_13_gram24_left.bind (run row19921Orientation.signs 51 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0b3a742a661b561a4a5b3a1b3a0b3b6a3a263b253a253653263b153b163b03210a3b7b3a761a4a5b3a1b364b163b1b4a161b0a3b7a1b32153605253b150b1b031) = box19921_13_gram25_run32 :=
  run_from_eq row19921Orientation.signs 32 19 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0b3a742a661b561a4a5b3a1b3a0b3b6a3a263b253a253653263b153b163b03210a3b7b3a761a4a5b3a1b364b163b1b4a161b0a3b7a1b32153605253b150b1b031 box19921_13_gram25_run0_eq (box19921_13_gram25_run32_eq)

def box19921_13_gram25 : Tree 12 := .close 51 0x216021306120321021b561a421a4a1b3b2a3a263a253605265b142b160b150b1b4a1b03132a0b3a742a661b561a4a5b3a1b3a0b3b6a3a263b253a253653263b153b163b03210a3b7b3a761a4a5b3a1b364b163b1b4a161b0a3b7a1b32153605253b150b1b031
private theorem box19921_13_gram25_checked : box19921_13_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram25_run (by decide +kernel)

private def box19921_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram24_right.bind (run row19921Orientation.signs 32 0x65b261522130321021b5b25332102130321021b5b25365b22130321021b561a480a3b25364b0b4802130321086b9b9a821b5a8b3a1b3a0b38073b253605250b12130321063a8a3b7a1b521b587b3a5b370b3b073b253))).map Grid.toRows)
private def box19921_13_gram26_run0 : Option (Grid 12) := box19921_13_gram26_run0Rows.map Grid.ofRows
private theorem box19921_13_gram26_run0_eq : (box19921_13_gram24_right.bind (run row19921Orientation.signs 32 0x65b261522130321021b5b25332102130321021b5b25365b22130321021b561a480a3b25364b0b4802130321086b9b9a821b5a8b3a1b3a0b38073b253605250b12130321063a8a3b7a1b521b587b3a5b370b3b073b253)) = box19921_13_gram26_run0 := by decide +kernel

private def box19921_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram26_run0.bind (run row19921Orientation.signs 11 0x65b261522130321021b5b25332102130321021b5b253))).map Grid.toRows)
private def box19921_13_gram26_run32 : Option (Grid 12) := box19921_13_gram26_run32Rows.map Grid.ofRows
private theorem box19921_13_gram26_run32_eq : (box19921_13_gram26_run0.bind (run row19921Orientation.signs 11 0x65b261522130321021b5b25332102130321021b5b253)) = box19921_13_gram26_run32 := by decide +kernel

private theorem box19921_13_gram26_run : box19921_13_gram24_right.bind (run row19921Orientation.signs 43 0x65b261522130321021b5b25332102130321021b5b25365b22130321021b561a480a3b25364b0b4802130321086b9b9a821b5a8b3a1b3a0b38073b253605250b12130321063a8a3b7a1b521b587b3a5b370b3b073b253) = box19921_13_gram26_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0x65b261522130321021b5b25332102130321021b5b25365b22130321021b561a480a3b25364b0b4802130321086b9b9a821b5a8b3a1b3a0b38073b253605250b12130321063a8a3b7a1b521b587b3a5b370b3b073b253 box19921_13_gram26_run0_eq (box19921_13_gram26_run32_eq)

private def box19921_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram26_run32 0 0 1 11 (109739690435160) false).map Grid.toRows)
private def box19921_13_gram26_left : Option (Grid 12) := box19921_13_gram26_leftRows.map Grid.ofRows
private theorem box19921_13_gram26_left_eq : splitChild? row19921Orientation.signs box19921_13_gram26_run32 0 0 1 11 (109739690435160) false = box19921_13_gram26_left := by decide +kernel

private def box19921_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram26_run32 0 0 1 11 (109739690435160) true).map Grid.toRows)
private def box19921_13_gram26_right : Option (Grid 12) := box19921_13_gram26_rightRows.map Grid.ofRows
private theorem box19921_13_gram26_right_eq : splitChild? row19921Orientation.signs box19921_13_gram26_run32 0 0 1 11 (109739690435160) true = box19921_13_gram26_right := by decide +kernel

private def box19921_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram26_left.bind (run row19921Orientation.signs 19 0x61b264b1b251b4802130321021b561a4b25361b261b021303210a1b521b5605260b150b1b051))).map Grid.toRows)
private def box19921_13_gram27_run0 : Option (Grid 12) := box19921_13_gram27_run0Rows.map Grid.ofRows
private theorem box19921_13_gram27_run0_eq : (box19921_13_gram26_left.bind (run row19921Orientation.signs 19 0x61b264b1b251b4802130321021b561a4b25361b261b021303210a1b521b5605260b150b1b051)) = box19921_13_gram27_run0 := by decide +kernel

private theorem box19921_13_gram27_run : box19921_13_gram26_left.bind (run row19921Orientation.signs 19 0x61b264b1b251b4802130321021b561a4b25361b261b021303210a1b521b5605260b150b1b051) = box19921_13_gram27_run0 :=
  box19921_13_gram27_run0_eq

private def box19921_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram27_run0 0 0 3 11 (-92400751991575) false).map Grid.toRows)
private def box19921_13_gram27_left : Option (Grid 12) := box19921_13_gram27_leftRows.map Grid.ofRows
private theorem box19921_13_gram27_left_eq : splitChild? row19921Orientation.signs box19921_13_gram27_run0 0 0 3 11 (-92400751991575) false = box19921_13_gram27_left := by decide +kernel

private def box19921_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram27_run0 0 0 3 11 (-92400751991575) true).map Grid.toRows)
private def box19921_13_gram27_right : Option (Grid 12) := box19921_13_gram27_rightRows.map Grid.ofRows
private theorem box19921_13_gram27_right_eq : splitChild? row19921Orientation.signs box19921_13_gram27_run0 0 0 3 11 (-92400751991575) true = box19921_13_gram27_right := by decide +kernel

private def box19921_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram27_left.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b25121306320321021b561a4b25361b264b160b1b4a1b25163b02130321021b561a4a5b3a1b3b25361b264b1b4a121303210a3b721b561a475b3a1b371b3b073b25353b1))).map Grid.toRows)
private def box19921_13_gram28_run0 : Option (Grid 12) := box19921_13_gram28_run0Rows.map Grid.ofRows
private theorem box19921_13_gram28_run0_eq : (box19921_13_gram27_left.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b25121306320321021b561a4b25361b264b160b1b4a1b25163b02130321021b561a4a5b3a1b3b25361b264b1b4a121303210a3b721b561a475b3a1b371b3b073b25353b1)) = box19921_13_gram28_run0 := by decide +kernel

private def box19921_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram28_run0.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b2512130))).map Grid.toRows)
private def box19921_13_gram28_run32 : Option (Grid 12) := box19921_13_gram28_run32Rows.map Grid.ofRows
private theorem box19921_13_gram28_run32_eq : (box19921_13_gram28_run0.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b2512130)) = box19921_13_gram28_run32 := by decide +kernel

private def box19921_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram28_run32.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263))).map Grid.toRows)
private def box19921_13_gram28_run64 : Option (Grid 12) := box19921_13_gram28_run64Rows.map Grid.ofRows
private theorem box19921_13_gram28_run64_eq : (box19921_13_gram28_run32.bind (run row19921Orientation.signs 32 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263)) = box19921_13_gram28_run64 := by decide +kernel

private def box19921_13_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram28_run64.bind (run row19921Orientation.signs 13 0xa253a543a24343a254325471423143212130321074ba43ba42a6))).map Grid.toRows)
private def box19921_13_gram28_run96 : Option (Grid 12) := box19921_13_gram28_run96Rows.map Grid.ofRows
private theorem box19921_13_gram28_run96_eq : (box19921_13_gram28_run64.bind (run row19921Orientation.signs 13 0xa253a543a24343a254325471423143212130321074ba43ba42a6)) = box19921_13_gram28_run96 := by decide +kernel

private theorem box19921_13_gram28_run : box19921_13_gram27_left.bind (run row19921Orientation.signs 109 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b25121306320321021b561a4b25361b264b160b1b4a1b25163b02130321021b561a4a5b3a1b3b25361b264b1b4a121303210a3b721b561a475b3a1b371b3b073b25353b1) = box19921_13_gram28_run96 :=
  run_from_eq row19921Orientation.signs 32 77 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b25121306320321021b561a4b25361b264b160b1b4a1b25163b02130321021b561a4a5b3a1b3b25361b264b1b4a121303210a3b721b561a475b3a1b371b3b073b25353b1 box19921_13_gram28_run0_eq (run_from_eq row19921Orientation.signs 32 45 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b2512130 box19921_13_gram28_run32_eq (run_from_eq row19921Orientation.signs 32 13 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263 box19921_13_gram28_run64_eq (box19921_13_gram28_run96_eq)))

def box19921_13_gram28 : Tree 12 := .close 109 0xa253a543a24343a254325471423143212130321074ba43ba42a621a4a26343b14231b4212130321042a621a4a263b253a25343a2b251423121306320321042a621a443a260b14231a26343a242312130321042a621b561a4a263b253a25343a2423121306320321042a621b5a263b253a25343a264b160b1427121306320321042a621b561a472b3a263b253a253725361b264b160b1b25121306320321021b561a4b25361b264b160b1b4a1b25163b02130321021b561a4a5b3a1b3b25361b264b1b4a121303210a3b721b561a475b3a1b371b3b073b25353b1
private theorem box19921_13_gram28_checked : box19921_13_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram28_run (by decide +kernel)

private def box19921_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram27_right.bind (run row19921Orientation.signs 32 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a621b5a263b253a25321306320321060b12130321021b561a4b25364b1b4802130321021b561a4a1b3a0b3807361b2a3b7a1b587b3a5b370b3b073b25353b163b0))).map Grid.toRows)
private def box19921_13_gram29_run0 : Option (Grid 12) := box19921_13_gram29_run0Rows.map Grid.ofRows
private theorem box19921_13_gram29_run0_eq : (box19921_13_gram27_right.bind (run row19921Orientation.signs 32 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a621b5a263b253a25321306320321060b12130321021b561a4b25364b1b4802130321021b561a4a1b3a0b3807361b2a3b7a1b587b3a5b370b3b073b25353b163b0)) = box19921_13_gram29_run0 := by decide +kernel

private def box19921_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram29_run0.bind (run row19921Orientation.signs 21 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a6))).map Grid.toRows)
private def box19921_13_gram29_run32 : Option (Grid 12) := box19921_13_gram29_run32Rows.map Grid.ofRows
private theorem box19921_13_gram29_run32_eq : (box19921_13_gram29_run0.bind (run row19921Orientation.signs 21 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a6)) = box19921_13_gram29_run32 := by decide +kernel

private theorem box19921_13_gram29_run : box19921_13_gram27_right.bind (run row19921Orientation.signs 53 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a621b5a263b253a25321306320321060b12130321021b561a4b25364b1b4802130321021b561a4a1b3a0b3807361b2a3b7a1b587b3a5b370b3b073b25353b163b0) = box19921_13_gram29_run32 :=
  run_from_eq row19921Orientation.signs 32 21 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a621b5a263b253a25321306320321060b12130321021b561a4b25364b1b4802130321021b561a4a1b3a0b3807361b2a3b7a1b587b3a5b370b3b073b25353b163b0 box19921_13_gram29_run0_eq (box19921_13_gram29_run32_eq)

def box19921_13_gram29 : Tree 12 := .close 53 0xb0a4b4a3b0a340a3a043a0424231403143212130321043ba42a621b5a263b253a253b4212130321042a621b5a263b253a25321306320321060b12130321021b561a4b25364b1b4802130321021b561a4a1b3a0b3807361b2a3b7a1b587b3a5b370b3b073b25353b163b0
private theorem box19921_13_gram29_checked : box19921_13_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram29_run (by decide +kernel)

def box19921_13_gram27 : Tree 12 := .split 19 0x61b264b1b251b4802130321021b561a4b25361b261b021303210a1b521b5605260b150b1b051 3 11 (-92400751991575) box19921_13_gram28 box19921_13_gram29
private theorem box19921_13_gram27_checked : box19921_13_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram27_run box19921_13_gram27_left_eq box19921_13_gram27_right_eq box19921_13_gram28_checked box19921_13_gram29_checked

private def box19921_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram26_right.bind (run row19921Orientation.signs 32 0x64b12130321021b561a4b25361b264b12130321021b561a4b25364b12130321061b2b4a163b061b061802130321021b561a4a5b3a1b381b3b2536152605253b160b150b1b031))).map Grid.toRows)
private def box19921_13_gram30_run0 : Option (Grid 12) := box19921_13_gram30_run0Rows.map Grid.ofRows
private theorem box19921_13_gram30_run0_eq : (box19921_13_gram26_right.bind (run row19921Orientation.signs 32 0x64b12130321021b561a4b25361b264b12130321021b561a4b25364b12130321061b2b4a163b061b061802130321021b561a4a5b3a1b381b3b2536152605253b160b150b1b031)) = box19921_13_gram30_run0 := by decide +kernel

private def box19921_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram30_run0.bind (run row19921Orientation.signs 3 0x64b121303210))).map Grid.toRows)
private def box19921_13_gram30_run32 : Option (Grid 12) := box19921_13_gram30_run32Rows.map Grid.ofRows
private theorem box19921_13_gram30_run32_eq : (box19921_13_gram30_run0.bind (run row19921Orientation.signs 3 0x64b121303210)) = box19921_13_gram30_run32 := by decide +kernel

private theorem box19921_13_gram30_run : box19921_13_gram26_right.bind (run row19921Orientation.signs 35 0x64b12130321021b561a4b25361b264b12130321021b561a4b25364b12130321061b2b4a163b061b061802130321021b561a4a5b3a1b381b3b2536152605253b160b150b1b031) = box19921_13_gram30_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x64b12130321021b561a4b25361b264b12130321021b561a4b25364b12130321061b2b4a163b061b061802130321021b561a4a5b3a1b381b3b2536152605253b160b150b1b031 box19921_13_gram30_run0_eq (box19921_13_gram30_run32_eq)

private def box19921_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram30_run32 0 0 3 11 (-92400751991575) false).map Grid.toRows)
private def box19921_13_gram30_left : Option (Grid 12) := box19921_13_gram30_leftRows.map Grid.ofRows
private theorem box19921_13_gram30_left_eq : splitChild? row19921Orientation.signs box19921_13_gram30_run32 0 0 3 11 (-92400751991575) false = box19921_13_gram30_left := by decide +kernel

private def box19921_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram30_run32 0 0 3 11 (-92400751991575) true).map Grid.toRows)
private def box19921_13_gram30_right : Option (Grid 12) := box19921_13_gram30_rightRows.map Grid.ofRows
private theorem box19921_13_gram30_right_eq : splitChild? row19921Orientation.signs box19921_13_gram30_run32 0 0 3 11 (-92400751991575) true = box19921_13_gram30_right := by decide +kernel

private def box19921_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram30_left.bind (run row19921Orientation.signs 17 0xb421b4a02130321042a621a661b561a4a1b3a0b3a263b253a253653263b153b1b031))).map Grid.toRows)
private def box19921_13_gram31_run0 : Option (Grid 12) := box19921_13_gram31_run0Rows.map Grid.ofRows
private theorem box19921_13_gram31_run0_eq : (box19921_13_gram30_left.bind (run row19921Orientation.signs 17 0xb421b4a02130321042a621a661b561a4a1b3a0b3a263b253a253653263b153b1b031)) = box19921_13_gram31_run0 := by decide +kernel

private theorem box19921_13_gram31_run : box19921_13_gram30_left.bind (run row19921Orientation.signs 17 0xb421b4a02130321042a621a661b561a4a1b3a0b3a263b253a253653263b153b1b031) = box19921_13_gram31_run0 :=
  box19921_13_gram31_run0_eq

def box19921_13_gram31 : Tree 12 := .close 17 0xb421b4a02130321042a621a661b561a4a1b3a0b3a263b253a253653263b153b1b031
private theorem box19921_13_gram31_checked : box19921_13_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram31_run (by decide +kernel)

private def box19921_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram30_right.bind (run row19921Orientation.signs 32 0xa3423241423143212130321043ba42a621a4a26363b1b4a14231b4212130321042a621b543a561a4a1b3a263b253a25364b154b163b1b4a1b47121303210a3b721b561a4a5b3a1b371b3b25353b1))).map Grid.toRows)
private def box19921_13_gram32_run0 : Option (Grid 12) := box19921_13_gram32_run0Rows.map Grid.ofRows
private theorem box19921_13_gram32_run0_eq : (box19921_13_gram30_right.bind (run row19921Orientation.signs 32 0xa3423241423143212130321043ba42a621a4a26363b1b4a14231b4212130321042a621b543a561a4a1b3a263b253a25364b154b163b1b4a1b47121303210a3b721b561a4a5b3a1b371b3b25353b1)) = box19921_13_gram32_run0 := by decide +kernel

private def box19921_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram32_run0.bind (run row19921Orientation.signs 7 0xa3423241423143212130321043ba))).map Grid.toRows)
private def box19921_13_gram32_run32 : Option (Grid 12) := box19921_13_gram32_run32Rows.map Grid.ofRows
private theorem box19921_13_gram32_run32_eq : (box19921_13_gram32_run0.bind (run row19921Orientation.signs 7 0xa3423241423143212130321043ba)) = box19921_13_gram32_run32 := by decide +kernel

private theorem box19921_13_gram32_run : box19921_13_gram30_right.bind (run row19921Orientation.signs 39 0xa3423241423143212130321043ba42a621a4a26363b1b4a14231b4212130321042a621b543a561a4a1b3a263b253a25364b154b163b1b4a1b47121303210a3b721b561a4a5b3a1b371b3b25353b1) = box19921_13_gram32_run32 :=
  run_from_eq row19921Orientation.signs 32 7 0xa3423241423143212130321043ba42a621a4a26363b1b4a14231b4212130321042a621b543a561a4a1b3a263b253a25364b154b163b1b4a1b47121303210a3b721b561a4a5b3a1b371b3b25353b1 box19921_13_gram32_run0_eq (box19921_13_gram32_run32_eq)

def box19921_13_gram32 : Tree 12 := .close 39 0xa3423241423143212130321043ba42a621a4a26363b1b4a14231b4212130321042a621b543a561a4a1b3a263b253a25364b154b163b1b4a1b47121303210a3b721b561a4a5b3a1b371b3b25353b1
private theorem box19921_13_gram32_checked : box19921_13_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram32_run (by decide +kernel)

def box19921_13_gram30 : Tree 12 := .split 35 0x64b12130321021b561a4b25361b264b12130321021b561a4b25364b12130321061b2b4a163b061b061802130321021b561a4a5b3a1b381b3b2536152605253b160b150b1b031 3 11 (-92400751991575) box19921_13_gram31 box19921_13_gram32
private theorem box19921_13_gram30_checked : box19921_13_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram30_run box19921_13_gram30_left_eq box19921_13_gram30_right_eq box19921_13_gram31_checked box19921_13_gram32_checked

def box19921_13_gram26 : Tree 12 := .split 43 0x65b261522130321021b5b25332102130321021b5b25365b22130321021b561a480a3b25364b0b4802130321086b9b9a821b5a8b3a1b3a0b38073b253605250b12130321063a8a3b7a1b521b587b3a5b370b3b073b253 1 11 (109739690435160) box19921_13_gram27 box19921_13_gram30
private theorem box19921_13_gram26_checked : box19921_13_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram26_run box19921_13_gram26_left_eq box19921_13_gram26_right_eq box19921_13_gram27_checked box19921_13_gram30_checked

def box19921_13_gram24 : Tree 12 := .split 5 0x7081a051a1b781b3b051 3 11 (-97038818072758) box19921_13_gram25 box19921_13_gram26
theorem box19921_13_gram24_checked : box19921_13_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram24_run box19921_13_gram24_left_eq box19921_13_gram24_right_eq box19921_13_gram25_checked box19921_13_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
