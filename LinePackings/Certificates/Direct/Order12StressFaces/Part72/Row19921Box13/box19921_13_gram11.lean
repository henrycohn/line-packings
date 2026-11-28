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
private def box19921_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram10_left.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a051a1b7a1b5b051))).map Grid.toRows)
private def box19921_13_gram11_run0 : Option (Grid 12) := box19921_13_gram11_run0Rows.map Grid.ofRows
private theorem box19921_13_gram11_run0_eq : (box19921_13_gram10_left.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a051a1b7a1b5b051)) = box19921_13_gram11_run0 := by decide +kernel

private theorem box19921_13_gram11_run : box19921_13_gram10_left.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a051a1b7a1b5b051) = box19921_13_gram11_run0 :=
  box19921_13_gram11_run0_eq

private def box19921_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram11_run0 0 0 3 11 (-97038818072758) false).map Grid.toRows)
private def box19921_13_gram11_left : Option (Grid 12) := box19921_13_gram11_leftRows.map Grid.ofRows
private theorem box19921_13_gram11_left_eq : splitChild? row19921Orientation.signs box19921_13_gram11_run0 0 0 3 11 (-97038818072758) false = box19921_13_gram11_left := by decide +kernel

private def box19921_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram11_run0 0 0 3 11 (-97038818072758) true).map Grid.toRows)
private def box19921_13_gram11_right : Option (Grid 12) := box19921_13_gram11_rightRows.map Grid.ofRows
private theorem box19921_13_gram11_right_eq : splitChild? row19921Orientation.signs box19921_13_gram11_run0 0 0 3 11 (-97038818072758) true = box19921_13_gram11_right := by decide +kernel

private def box19921_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram11_left.bind (run row19921Orientation.signs 19 0xb3a761a4a5b364b0b480a3b7b3a763a7a1b5a5b3b0738073605250b1a3b7b3a787b3b073a3b7))).map Grid.toRows)
private def box19921_13_gram12_run0 : Option (Grid 12) := box19921_13_gram12_run0Rows.map Grid.ofRows
private theorem box19921_13_gram12_run0_eq : (box19921_13_gram11_left.bind (run row19921Orientation.signs 19 0xb3a761a4a5b364b0b480a3b7b3a763a7a1b5a5b3b0738073605250b1a3b7b3a787b3b073a3b7)) = box19921_13_gram12_run0 := by decide +kernel

private theorem box19921_13_gram12_run : box19921_13_gram11_left.bind (run row19921Orientation.signs 19 0xb3a761a4a5b364b0b480a3b7b3a763a7a1b5a5b3b0738073605250b1a3b7b3a787b3b073a3b7) = box19921_13_gram12_run0 :=
  box19921_13_gram12_run0_eq

private def box19921_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram12_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
private def box19921_13_gram12_left : Option (Grid 12) := box19921_13_gram12_leftRows.map Grid.ofRows
private theorem box19921_13_gram12_left_eq : splitChild? row19921Orientation.signs box19921_13_gram12_run0 0 0 1 11 (98798703990782) false = box19921_13_gram12_left := by decide +kernel

private def box19921_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram12_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
private def box19921_13_gram12_right : Option (Grid 12) := box19921_13_gram12_rightRows.map Grid.ofRows
private theorem box19921_13_gram12_right_eq : splitChild? row19921Orientation.signs box19921_13_gram12_run0 0 0 1 11 (98798703990782) true = box19921_13_gram12_right := by decide +kernel

private def box19921_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram12_left.bind (run row19921Orientation.signs 32 0x43a242a6a26321306320321021b561a4b253a25364b160b142712130321021b561a472b3b253725364b1b4a163b061b021303210a1b7a1b521b5b253605260b150b1b051))).map Grid.toRows)
private def box19921_13_gram13_run0 : Option (Grid 12) := box19921_13_gram13_run0Rows.map Grid.ofRows
private theorem box19921_13_gram13_run0_eq : (box19921_13_gram12_left.bind (run row19921Orientation.signs 32 0x43a242a6a26321306320321021b561a4b253a25364b160b142712130321021b561a472b3b253725364b1b4a163b061b021303210a1b7a1b521b5b253605260b150b1b051)) = box19921_13_gram13_run0 := by decide +kernel

private def box19921_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram13_run0.bind (run row19921Orientation.signs 2 0x43a242a6))).map Grid.toRows)
private def box19921_13_gram13_run32 : Option (Grid 12) := box19921_13_gram13_run32Rows.map Grid.ofRows
private theorem box19921_13_gram13_run32_eq : (box19921_13_gram13_run0.bind (run row19921Orientation.signs 2 0x43a242a6)) = box19921_13_gram13_run32 := by decide +kernel

private theorem box19921_13_gram13_run : box19921_13_gram12_left.bind (run row19921Orientation.signs 34 0x43a242a6a26321306320321021b561a4b253a25364b160b142712130321021b561a472b3b253725364b1b4a163b061b021303210a1b7a1b521b5b253605260b150b1b051) = box19921_13_gram13_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x43a242a6a26321306320321021b561a4b253a25364b160b142712130321021b561a472b3b253725364b1b4a163b061b021303210a1b7a1b521b5b253605260b150b1b051 box19921_13_gram13_run0_eq (box19921_13_gram13_run32_eq)

private def box19921_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram13_run32 0 0 3 11 (-100454262940842) false).map Grid.toRows)
private def box19921_13_gram13_left : Option (Grid 12) := box19921_13_gram13_leftRows.map Grid.ofRows
private theorem box19921_13_gram13_left_eq : splitChild? row19921Orientation.signs box19921_13_gram13_run32 0 0 3 11 (-100454262940842) false = box19921_13_gram13_left := by decide +kernel

private def box19921_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram13_run32 0 0 3 11 (-100454262940842) true).map Grid.toRows)
private def box19921_13_gram13_right : Option (Grid 12) := box19921_13_gram13_rightRows.map Grid.ofRows
private theorem box19921_13_gram13_right_eq : splitChild? row19921Orientation.signs box19921_13_gram13_run32 0 0 3 11 (-100454262940842) true = box19921_13_gram13_right := by decide +kernel

private def box19921_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram13_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b0213063203210a3b7b3a742a621b561a4a263b253a25343a26052653264b160b150b1b4a1423161b021303210a3b7a1b7a1b521b5a5b371b3b073b253a25343a253b14231))).map Grid.toRows)
private def box19921_13_gram14_run0 : Option (Grid 12) := box19921_13_gram14_run0Rows.map Grid.ofRows
private theorem box19921_13_gram14_run0_eq : (box19921_13_gram13_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b0213063203210a3b7b3a742a621b561a4a263b253a25343a26052653264b160b150b1b4a1423161b021303210a3b7a1b7a1b521b5a5b371b3b073b253a25343a253b14231)) = box19921_13_gram14_run0 := by decide +kernel

private def box19921_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram14_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b021306320))).map Grid.toRows)
private def box19921_13_gram14_run32 : Option (Grid 12) := box19921_13_gram14_run32Rows.map Grid.ofRows
private theorem box19921_13_gram14_run32_eq : (box19921_13_gram14_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b021306320)) = box19921_13_gram14_run32 := by decide +kernel

private def box19921_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram14_run32.bind (run row19921Orientation.signs 19 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4))).map Grid.toRows)
private def box19921_13_gram14_run64 : Option (Grid 12) := box19921_13_gram14_run64Rows.map Grid.ofRows
private theorem box19921_13_gram14_run64_eq : (box19921_13_gram14_run32.bind (run row19921Orientation.signs 19 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4)) = box19921_13_gram14_run64 := by decide +kernel

private theorem box19921_13_gram14_run : box19921_13_gram13_left.bind (run row19921Orientation.signs 83 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b0213063203210a3b7b3a742a621b561a4a263b253a25343a26052653264b160b150b1b4a1423161b021303210a3b7a1b7a1b521b5a5b371b3b073b253a25343a253b14231) = box19921_13_gram14_run64 :=
  run_from_eq row19921Orientation.signs 32 51 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b0213063203210a3b7b3a742a621b561a4a263b253a25343a26052653264b160b150b1b4a1423161b021303210a3b7a1b7a1b521b5a5b371b3b073b253a25343a253b14231 box19921_13_gram14_run0_eq (run_from_eq row19921Orientation.signs 32 19 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b021306320 box19921_13_gram14_run32_eq (box19921_13_gram14_run64_eq))

def box19921_13_gram14 : Tree 12 := .close 83 0xa342423143212130321042a621a4a263a25343a24231213063203210a3b7a1b7b3a742a621a4a5b371b3a263a25343a253b160b14231213063203210a3b7a1b7b3a743a742a621b561a4a5b371b3b073a263b253a25343a264b153b160b1423161b0213063203210a3b7b3a742a621b561a4a263b253a25343a26052653264b160b150b1b4a1423161b021303210a3b7a1b7a1b521b5a5b371b3b073b253a25343a253b14231
private theorem box19921_13_gram14_checked : box19921_13_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram14_run (by decide +kernel)

private def box19921_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram13_right.bind (run row19921Orientation.signs 28 0xa342423143212130321042a621a4a2636320321042a621b5a263b253a25343a260b1423121303210a3b7a1b521b5a5b3b073b25343a24231))).map Grid.toRows)
private def box19921_13_gram15_run0 : Option (Grid 12) := box19921_13_gram15_run0Rows.map Grid.ofRows
private theorem box19921_13_gram15_run0_eq : (box19921_13_gram13_right.bind (run row19921Orientation.signs 28 0xa342423143212130321042a621a4a2636320321042a621b5a263b253a25343a260b1423121303210a3b7a1b521b5a5b3b073b25343a24231)) = box19921_13_gram15_run0 := by decide +kernel

private theorem box19921_13_gram15_run : box19921_13_gram13_right.bind (run row19921Orientation.signs 28 0xa342423143212130321042a621a4a2636320321042a621b5a263b253a25343a260b1423121303210a3b7a1b521b5a5b3b073b25343a24231) = box19921_13_gram15_run0 :=
  box19921_13_gram15_run0_eq

def box19921_13_gram15 : Tree 12 := .close 28 0xa342423143212130321042a621a4a2636320321042a621b5a263b253a25343a260b1423121303210a3b7a1b521b5a5b3b073b25343a24231
private theorem box19921_13_gram15_checked : box19921_13_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram15_run (by decide +kernel)

def box19921_13_gram13 : Tree 12 := .split 34 0x43a242a6a26321306320321021b561a4b253a25364b160b142712130321021b561a472b3b253725364b1b4a163b061b021303210a1b7a1b521b5b253605260b150b1b051 3 11 (-100454262940842) box19921_13_gram14 box19921_13_gram15
private theorem box19921_13_gram13_checked : box19921_13_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram13_run box19921_13_gram13_left_eq box19921_13_gram13_right_eq box19921_13_gram14_checked box19921_13_gram15_checked

private def box19921_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram12_right.bind (run row19921Orientation.signs 22 0x64b12130321021b561a4b25364b163b061b0b4802130321021b561a4a5b3a1b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_13_gram16_run0 : Option (Grid 12) := box19921_13_gram16_run0Rows.map Grid.ofRows
private theorem box19921_13_gram16_run0_eq : (box19921_13_gram12_right.bind (run row19921Orientation.signs 22 0x64b12130321021b561a4b25364b163b061b0b4802130321021b561a4a5b3a1b3b253605253b160b150b1b051)) = box19921_13_gram16_run0 := by decide +kernel

private theorem box19921_13_gram16_run : box19921_13_gram12_right.bind (run row19921Orientation.signs 22 0x64b12130321021b561a4b25364b163b061b0b4802130321021b561a4a5b3a1b3b253605253b160b150b1b051) = box19921_13_gram16_run0 :=
  box19921_13_gram16_run0_eq

private def box19921_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram16_run0 0 0 3 11 (-100454262940842) false).map Grid.toRows)
private def box19921_13_gram16_left : Option (Grid 12) := box19921_13_gram16_leftRows.map Grid.ofRows
private theorem box19921_13_gram16_left_eq : splitChild? row19921Orientation.signs box19921_13_gram16_run0 0 0 3 11 (-100454262940842) false = box19921_13_gram16_left := by decide +kernel

private def box19921_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram16_run0 0 0 3 11 (-100454262940842) true).map Grid.toRows)
private def box19921_13_gram16_right : Option (Grid 12) := box19921_13_gram16_rightRows.map Grid.ofRows
private theorem box19921_13_gram16_right_eq : splitChild? row19921Orientation.signs box19921_13_gram16_run0 0 0 3 11 (-100454262940842) true = box19921_13_gram16_right := by decide +kernel

private def box19921_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram16_left.bind (run row19921Orientation.signs 32 0xa432a241423143212130321042a621a4a1b3a263a25343a242b1b4a1213063203210a3b7b3a742a621a4a1b3a263a25363b142b160b1b4a121303210a3b742a621b561a4a5b3a1b3b073a263b253a25363b153b1))).map Grid.toRows)
private def box19921_13_gram17_run0 : Option (Grid 12) := box19921_13_gram17_run0Rows.map Grid.ofRows
private theorem box19921_13_gram17_run0_eq : (box19921_13_gram16_left.bind (run row19921Orientation.signs 32 0xa432a241423143212130321042a621a4a1b3a263a25343a242b1b4a1213063203210a3b7b3a742a621a4a1b3a263a25363b142b160b1b4a121303210a3b742a621b561a4a5b3a1b3b073a263b253a25363b153b1)) = box19921_13_gram17_run0 := by decide +kernel

private def box19921_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram17_run0.bind (run row19921Orientation.signs 10 0xa432a241423143212130321042a621a4a1b3a263))).map Grid.toRows)
private def box19921_13_gram17_run32 : Option (Grid 12) := box19921_13_gram17_run32Rows.map Grid.ofRows
private theorem box19921_13_gram17_run32_eq : (box19921_13_gram17_run0.bind (run row19921Orientation.signs 10 0xa432a241423143212130321042a621a4a1b3a263)) = box19921_13_gram17_run32 := by decide +kernel

private theorem box19921_13_gram17_run : box19921_13_gram16_left.bind (run row19921Orientation.signs 42 0xa432a241423143212130321042a621a4a1b3a263a25343a242b1b4a1213063203210a3b7b3a742a621a4a1b3a263a25363b142b160b1b4a121303210a3b742a621b561a4a5b3a1b3b073a263b253a25363b153b1) = box19921_13_gram17_run32 :=
  run_from_eq row19921Orientation.signs 32 10 0xa432a241423143212130321042a621a4a1b3a263a25343a242b1b4a1213063203210a3b7b3a742a621a4a1b3a263a25363b142b160b1b4a121303210a3b742a621b561a4a5b3a1b3b073a263b253a25363b153b1 box19921_13_gram17_run0_eq (box19921_13_gram17_run32_eq)

def box19921_13_gram17 : Tree 12 := .close 42 0xa432a241423143212130321042a621a4a1b3a263a25343a242b1b4a1213063203210a3b7b3a742a621a4a1b3a263a25363b142b160b1b4a121303210a3b742a621b561a4a5b3a1b3b073a263b253a25363b153b1
private theorem box19921_13_gram17_checked : box19921_13_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram17_run (by decide +kernel)

private def box19921_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram16_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320321042a621b561a4a263b253a25364b160b1b4a1427121306320321043a721b561a4a5b372b3a1b3a0b364b160b1b4a1a3b761a4a1b371b3b073b253725353b1))).map Grid.toRows)
private def box19921_13_gram18_run0 : Option (Grid 12) := box19921_13_gram18_run0Rows.map Grid.ofRows
private theorem box19921_13_gram18_run0_eq : (box19921_13_gram16_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320321042a621b561a4a263b253a25364b160b1b4a1427121306320321043a721b561a4a5b372b3a1b3a0b364b160b1b4a1a3b761a4a1b371b3b073b253725353b1)) = box19921_13_gram18_run0 := by decide +kernel

private def box19921_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram18_run0.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320))).map Grid.toRows)
private def box19921_13_gram18_run32 : Option (Grid 12) := box19921_13_gram18_run32Rows.map Grid.ofRows
private theorem box19921_13_gram18_run32_eq : (box19921_13_gram18_run0.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320)) = box19921_13_gram18_run32 := by decide +kernel

private def box19921_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram18_run32.bind (run row19921Orientation.signs 2 0xa04343a2))).map Grid.toRows)
private def box19921_13_gram18_run64 : Option (Grid 12) := box19921_13_gram18_run64Rows.map Grid.ofRows
private theorem box19921_13_gram18_run64_eq : (box19921_13_gram18_run32.bind (run row19921Orientation.signs 2 0xa04343a2)) = box19921_13_gram18_run64 := by decide +kernel

private theorem box19921_13_gram18_run : box19921_13_gram16_right.bind (run row19921Orientation.signs 66 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320321042a621b561a4a263b253a25364b160b1b4a1427121306320321043a721b561a4a5b372b3a1b3a0b364b160b1b4a1a3b761a4a1b371b3b073b253725353b1) = box19921_13_gram18_run64 :=
  run_from_eq row19921Orientation.signs 32 34 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320321042a621b561a4a263b253a25364b160b1b4a1427121306320321043a721b561a4a5b372b3a1b3a0b364b160b1b4a1a3b761a4a1b371b3b073b253725353b1 box19921_13_gram18_run0_eq (run_from_eq row19921Orientation.signs 32 2 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320 box19921_13_gram18_run32_eq (box19921_13_gram18_run64_eq))

def box19921_13_gram18 : Tree 12 := .close 66 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321042a621a4a263a25343a260b142312130321042a621b5a263b253a25343a221306320321042a621b561a4a263b253a25364b160b1b4a1427121306320321043a721b561a4a5b372b3a1b3a0b364b160b1b4a1a3b761a4a1b371b3b073b253725353b1
private theorem box19921_13_gram18_checked : box19921_13_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram18_run (by decide +kernel)

def box19921_13_gram16 : Tree 12 := .split 22 0x64b12130321021b561a4b25364b163b061b0b4802130321021b561a4a5b3a1b3b253605253b160b150b1b051 3 11 (-100454262940842) box19921_13_gram17 box19921_13_gram18
private theorem box19921_13_gram16_checked : box19921_13_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram16_run box19921_13_gram16_left_eq box19921_13_gram16_right_eq box19921_13_gram17_checked box19921_13_gram18_checked

def box19921_13_gram12 : Tree 12 := .split 19 0xb3a761a4a5b364b0b480a3b7b3a763a7a1b5a5b3b0738073605250b1a3b7b3a787b3b073a3b7 1 11 (98798703990782) box19921_13_gram13 box19921_13_gram16
private theorem box19921_13_gram12_checked : box19921_13_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram12_run box19921_13_gram12_left_eq box19921_13_gram12_right_eq box19921_13_gram13_checked box19921_13_gram16_checked

private def box19921_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram11_right.bind (run row19921Orientation.signs 28 0x321021b561a4b253a25361b264b063b061b021303210b2536152605250b142712130321063a8a8b7a3b7a1b521b587b3a5b372b3b073b253))).map Grid.toRows)
private def box19921_13_gram19_run0 : Option (Grid 12) := box19921_13_gram19_run0Rows.map Grid.ofRows
private theorem box19921_13_gram19_run0_eq : (box19921_13_gram11_right.bind (run row19921Orientation.signs 28 0x321021b561a4b253a25361b264b063b061b021303210b2536152605250b142712130321063a8a8b7a3b7a1b521b587b3a5b372b3b073b253)) = box19921_13_gram19_run0 := by decide +kernel

private theorem box19921_13_gram19_run : box19921_13_gram11_right.bind (run row19921Orientation.signs 28 0x321021b561a4b253a25361b264b063b061b021303210b2536152605250b142712130321063a8a8b7a3b7a1b521b587b3a5b372b3b073b253) = box19921_13_gram19_run0 :=
  box19921_13_gram19_run0_eq

private def box19921_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram19_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
private def box19921_13_gram19_left : Option (Grid 12) := box19921_13_gram19_leftRows.map Grid.ofRows
private theorem box19921_13_gram19_left_eq : splitChild? row19921Orientation.signs box19921_13_gram19_run0 0 0 1 11 (98798703990782) false = box19921_13_gram19_left := by decide +kernel

private def box19921_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram19_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
private def box19921_13_gram19_right : Option (Grid 12) := box19921_13_gram19_rightRows.map Grid.ofRows
private theorem box19921_13_gram19_right_eq : splitChild? row19921Orientation.signs box19921_13_gram19_run0 0 0 1 11 (98798703990782) true = box19921_13_gram19_right := by decide +kernel

private def box19921_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram19_left.bind (run row19921Orientation.signs 5 0xb1a7a1b5a5b371b353b1))).map Grid.toRows)
private def box19921_13_gram20_run0 : Option (Grid 12) := box19921_13_gram20_run0Rows.map Grid.ofRows
private theorem box19921_13_gram20_run0_eq : (box19921_13_gram19_left.bind (run row19921Orientation.signs 5 0xb1a7a1b5a5b371b353b1)) = box19921_13_gram20_run0 := by decide +kernel

private theorem box19921_13_gram20_run : box19921_13_gram19_left.bind (run row19921Orientation.signs 5 0xb1a7a1b5a5b371b353b1) = box19921_13_gram20_run0 :=
  box19921_13_gram20_run0_eq

def box19921_13_gram20 : Tree 12 := .close 5 0xb1a7a1b5a5b371b353b1
private theorem box19921_13_gram20_checked : box19921_13_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram20_run (by decide +kernel)

private def box19921_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram19_right.bind (run row19921Orientation.signs 28 0x43a2423143a2423143a2423143a2423143a2423143a254b1b42142a6a263632064b160b161a464b1b4a1a1b761a461b264b1b451b251b051))).map Grid.toRows)
private def box19921_13_gram21_run0 : Option (Grid 12) := box19921_13_gram21_run0Rows.map Grid.ofRows
private theorem box19921_13_gram21_run0_eq : (box19921_13_gram19_right.bind (run row19921Orientation.signs 28 0x43a2423143a2423143a2423143a2423143a2423143a254b1b42142a6a263632064b160b161a464b1b4a1a1b761a461b264b1b451b251b051)) = box19921_13_gram21_run0 := by decide +kernel

private theorem box19921_13_gram21_run : box19921_13_gram19_right.bind (run row19921Orientation.signs 28 0x43a2423143a2423143a2423143a2423143a2423143a254b1b42142a6a263632064b160b161a464b1b4a1a1b761a461b264b1b451b251b051) = box19921_13_gram21_run0 :=
  box19921_13_gram21_run0_eq

private def box19921_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram21_run0 0 0 3 11 (-92400751991575) false).map Grid.toRows)
private def box19921_13_gram21_left : Option (Grid 12) := box19921_13_gram21_leftRows.map Grid.ofRows
private theorem box19921_13_gram21_left_eq : splitChild? row19921Orientation.signs box19921_13_gram21_run0 0 0 3 11 (-92400751991575) false = box19921_13_gram21_left := by decide +kernel

private def box19921_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram21_run0 0 0 3 11 (-92400751991575) true).map Grid.toRows)
private def box19921_13_gram21_right : Option (Grid 12) := box19921_13_gram21_rightRows.map Grid.ofRows
private theorem box19921_13_gram21_right_eq : splitChild? row19921Orientation.signs box19921_13_gram21_run0 0 0 3 11 (-92400751991575) true = box19921_13_gram21_right := by decide +kernel

private def box19921_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram21_left.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321043a742a6a0b3a263a25343a264b160b1423121303210a3b7a1b521b5a5b3b073b25343a24231))).map Grid.toRows)
private def box19921_13_gram22_run0 : Option (Grid 12) := box19921_13_gram22_run0Rows.map Grid.ofRows
private theorem box19921_13_gram22_run0_eq : (box19921_13_gram21_left.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321043a742a6a0b3a263a25343a264b160b1423121303210a3b7a1b521b5a5b3b073b25343a24231)) = box19921_13_gram22_run0 := by decide +kernel

private def box19921_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram22_run0.bind (run row19921Orientation.signs 4 0xa04343a2a0424231))).map Grid.toRows)
private def box19921_13_gram22_run32 : Option (Grid 12) := box19921_13_gram22_run32Rows.map Grid.ofRows
private theorem box19921_13_gram22_run32_eq : (box19921_13_gram22_run0.bind (run row19921Orientation.signs 4 0xa04343a2a0424231)) = box19921_13_gram22_run32 := by decide +kernel

private theorem box19921_13_gram22_run : box19921_13_gram21_left.bind (run row19921Orientation.signs 36 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321043a742a6a0b3a263a25343a264b160b1423121303210a3b7a1b521b5a5b3b073b25343a24231) = box19921_13_gram22_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321043a742a6a0b3a263a25343a264b160b1423121303210a3b7a1b521b5a5b3b073b25343a24231 box19921_13_gram22_run0_eq (box19921_13_gram22_run32_eq)

def box19921_13_gram22 : Tree 12 := .close 36 0xa04343a2a0424231403143212130321042a621a4a263a25343a2423121306320321043a742a6a0b3a263a25343a264b160b1423121303210a3b7a1b521b5a5b3b073b25343a24231
private theorem box19921_13_gram22_checked : box19921_13_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram22_run (by decide +kernel)

private def box19921_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram21_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1))).map Grid.toRows)
private def box19921_13_gram23_run0 : Option (Grid 12) := box19921_13_gram23_run0Rows.map Grid.ofRows
private theorem box19921_13_gram23_run0_eq : (box19921_13_gram21_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1)) = box19921_13_gram23_run0 := by decide +kernel

private theorem box19921_13_gram23_run : box19921_13_gram21_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1) = box19921_13_gram23_run0 :=
  box19921_13_gram23_run0_eq

def box19921_13_gram23 : Tree 12 := .close 10 0x43212130321042a621b543a5a5b3a2b3b25353b1
private theorem box19921_13_gram23_checked : box19921_13_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram23_run (by decide +kernel)

def box19921_13_gram21 : Tree 12 := .split 28 0x43a2423143a2423143a2423143a2423143a2423143a254b1b42142a6a263632064b160b161a464b1b4a1a1b761a461b264b1b451b251b051 3 11 (-92400751991575) box19921_13_gram22 box19921_13_gram23
private theorem box19921_13_gram21_checked : box19921_13_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram21_run box19921_13_gram21_left_eq box19921_13_gram21_right_eq box19921_13_gram22_checked box19921_13_gram23_checked

def box19921_13_gram19 : Tree 12 := .split 28 0x321021b561a4b253a25361b264b063b061b021303210b2536152605250b142712130321063a8a8b7a3b7a1b521b587b3a5b372b3b073b253 1 11 (98798703990782) box19921_13_gram20 box19921_13_gram21
private theorem box19921_13_gram19_checked : box19921_13_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram19_run box19921_13_gram19_left_eq box19921_13_gram19_right_eq box19921_13_gram20_checked box19921_13_gram21_checked

def box19921_13_gram11 : Tree 12 := .split 7 0x70a3a0b3b073a051a1b7a1b5b051 3 11 (-97038818072758) box19921_13_gram12 box19921_13_gram19
theorem box19921_13_gram11_checked : box19921_13_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram11_run box19921_13_gram11_left_eq box19921_13_gram11_right_eq box19921_13_gram12_checked box19921_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
