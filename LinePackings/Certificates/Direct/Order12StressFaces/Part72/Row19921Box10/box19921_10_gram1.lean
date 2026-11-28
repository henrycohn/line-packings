module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.Bounds

/-! # Gram checks for row 19921 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram0_left.bind (run row19921Orientation.signs 18 0x65b2b2533210215342315021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box19921_10_gram1_run0 : Option (Grid 12) := box19921_10_gram1_run0Rows.map Grid.ofRows
private theorem box19921_10_gram1_run0_eq : (box19921_10_gram0_left.bind (run row19921Orientation.signs 18 0x65b2b2533210215342315021213032102153213032102153213032102153213032102153)) = box19921_10_gram1_run0 := by decide +kernel

private theorem box19921_10_gram1_run : box19921_10_gram0_left.bind (run row19921Orientation.signs 18 0x65b2b2533210215342315021213032102153213032102153213032102153213032102153) = box19921_10_gram1_run0 :=
  box19921_10_gram1_run0_eq

private def box19921_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram1_run0 0 0 1 11 (69601834144997) false).map Grid.toRows)
private def box19921_10_gram1_left : Option (Grid 12) := box19921_10_gram1_leftRows.map Grid.ofRows
private theorem box19921_10_gram1_left_eq : splitChild? row19921Orientation.signs box19921_10_gram1_run0 0 0 1 11 (69601834144997) false = box19921_10_gram1_left := by decide +kernel

private def box19921_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram1_run0 0 0 1 11 (69601834144997) true).map Grid.toRows)
private def box19921_10_gram1_right : Option (Grid 12) := box19921_10_gram1_rightRows.map Grid.ofRows
private theorem box19921_10_gram1_right_eq : splitChild? row19921Orientation.signs box19921_10_gram1_run0 0 0 1 11 (69601834144997) true = box19921_10_gram1_right := by decide +kernel

private def box19921_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram1_left.bind (run row19921Orientation.signs 18 0x10b3b052b231b031b3212130321021b5b073b253b13232b1b231b3212130321021b5b251))).map Grid.toRows)
private def box19921_10_gram2_run0 : Option (Grid 12) := box19921_10_gram2_run0Rows.map Grid.ofRows
private theorem box19921_10_gram2_run0_eq : (box19921_10_gram1_left.bind (run row19921Orientation.signs 18 0x10b3b052b231b031b3212130321021b5b073b253b13232b1b231b3212130321021b5b251)) = box19921_10_gram2_run0 := by decide +kernel

private theorem box19921_10_gram2_run : box19921_10_gram1_left.bind (run row19921Orientation.signs 18 0x10b3b052b231b031b3212130321021b5b073b253b13232b1b231b3212130321021b5b251) = box19921_10_gram2_run0 :=
  box19921_10_gram2_run0_eq

def box19921_10_gram2 : Tree 12 := .close 18 0x10b3b052b231b031b3212130321021b5b073b253b13232b1b231b3212130321021b5b251
private theorem box19921_10_gram2_checked : box19921_10_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram2_run (by decide +kernel)

private def box19921_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_10_gram3_run0 : Option (Grid 12) := box19921_10_gram3_run0Rows.map Grid.ofRows
private theorem box19921_10_gram3_run0_eq : (box19921_10_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_10_gram3_run0 := by decide +kernel

private theorem box19921_10_gram3_run : box19921_10_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_10_gram3_run0 :=
  box19921_10_gram3_run0_eq

private def box19921_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram3_run0 0 0 3 11 (-85344784943586) false).map Grid.toRows)
private def box19921_10_gram3_left : Option (Grid 12) := box19921_10_gram3_leftRows.map Grid.ofRows
private theorem box19921_10_gram3_left_eq : splitChild? row19921Orientation.signs box19921_10_gram3_run0 0 0 3 11 (-85344784943586) false = box19921_10_gram3_left := by decide +kernel

private def box19921_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram3_run0 0 0 3 11 (-85344784943586) true).map Grid.toRows)
private def box19921_10_gram3_right : Option (Grid 12) := box19921_10_gram3_rightRows.map Grid.ofRows
private theorem box19921_10_gram3_right_eq : splitChild? row19921Orientation.signs box19921_10_gram3_run0 0 0 3 11 (-85344784943586) true = box19921_10_gram3_right := by decide +kernel

private def box19921_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram3_left.bind (run row19921Orientation.signs 19 0xb253a5b365b2a05163a8a3b7b3a7a1b5a8b3a5b3b073b25386b9a3b7b3a7a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_10_gram4_run0 : Option (Grid 12) := box19921_10_gram4_run0Rows.map Grid.ofRows
private theorem box19921_10_gram4_run0_eq : (box19921_10_gram3_left.bind (run row19921Orientation.signs 19 0xb253a5b365b2a05163a8a3b7b3a7a1b5a8b3a5b3b073b25386b9a3b7b3a7a3b7b3a772a3a3b7)) = box19921_10_gram4_run0 := by decide +kernel

private theorem box19921_10_gram4_run : box19921_10_gram3_left.bind (run row19921Orientation.signs 19 0xb253a5b365b2a05163a8a3b7b3a7a1b5a8b3a5b3b073b25386b9a3b7b3a7a3b7b3a772a3a3b7) = box19921_10_gram4_run0 :=
  box19921_10_gram4_run0_eq

private def box19921_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram4_run0 0 0 1 11 (92199891785370) false).map Grid.toRows)
private def box19921_10_gram4_left : Option (Grid 12) := box19921_10_gram4_leftRows.map Grid.ofRows
private theorem box19921_10_gram4_left_eq : splitChild? row19921Orientation.signs box19921_10_gram4_run0 0 0 1 11 (92199891785370) false = box19921_10_gram4_left := by decide +kernel

private def box19921_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram4_run0 0 0 1 11 (92199891785370) true).map Grid.toRows)
private def box19921_10_gram4_right : Option (Grid 12) := box19921_10_gram4_rightRows.map Grid.ofRows
private theorem box19921_10_gram4_right_eq : splitChild? row19921Orientation.signs box19921_10_gram4_run0 0 0 1 11 (92199891785370) true = box19921_10_gram4_right := by decide +kernel

private def box19921_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram4_left.bind (run row19921Orientation.signs 32 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1b4a154a163a1b261502161b02130321042a621b561a4a1b3b073b253a25361526052a5b17051502164b021303210a1b7a1b521b571b3605254b150b1b451b051))).map Grid.toRows)
private def box19921_10_gram5_run0 : Option (Grid 12) := box19921_10_gram5_run0Rows.map Grid.ofRows
private theorem box19921_10_gram5_run0_eq : (box19921_10_gram4_left.bind (run row19921Orientation.signs 32 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1b4a154a163a1b261502161b02130321042a621b561a4a1b3b073b253a25361526052a5b17051502164b021303210a1b7a1b521b571b3605254b150b1b451b051)) = box19921_10_gram5_run0 := by decide +kernel

private def box19921_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram5_run0.bind (run row19921Orientation.signs 19 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1))).map Grid.toRows)
private def box19921_10_gram5_run32 : Option (Grid 12) := box19921_10_gram5_run32Rows.map Grid.ofRows
private theorem box19921_10_gram5_run32_eq : (box19921_10_gram5_run0.bind (run row19921Orientation.signs 19 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1)) = box19921_10_gram5_run32 := by decide +kernel

private theorem box19921_10_gram5_run : box19921_10_gram4_left.bind (run row19921Orientation.signs 51 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1b4a154a163a1b261502161b02130321042a621b561a4a1b3b073b253a25361526052a5b17051502164b021303210a1b7a1b521b571b3605254b150b1b451b051) = box19921_10_gram5_run32 :=
  run_from_eq row19921Orientation.signs 32 19 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1b4a154a163a1b261502161b02130321042a621b561a4a1b3b073b253a25361526052a5b17051502164b021303210a1b7a1b521b571b3605254b150b1b451b051 box19921_10_gram5_run0_eq (box19921_10_gram5_run32_eq)

def box19921_10_gram5 : Tree 12 := .close 51 0xb2a1a261a241b231423121306120321042a643a561a421a4a263a2536052a5b164b142b160b1b4a154a163a1b261502161b02130321042a621b561a4a1b3b073b253a25361526052a5b17051502164b021303210a1b7a1b521b571b3605254b150b1b451b051
private theorem box19921_10_gram5_checked : box19921_10_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram5_run (by decide +kernel)

private def box19921_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram4_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051))).map Grid.toRows)
private def box19921_10_gram6_run0 : Option (Grid 12) := box19921_10_gram6_run0Rows.map Grid.ofRows
private theorem box19921_10_gram6_run0_eq : (box19921_10_gram4_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051)) = box19921_10_gram6_run0 := by decide +kernel

private theorem box19921_10_gram6_run : box19921_10_gram4_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051) = box19921_10_gram6_run0 :=
  box19921_10_gram6_run0_eq

private def box19921_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram6_run0 0 0 1 11 (103498920605557) false).map Grid.toRows)
private def box19921_10_gram6_left : Option (Grid 12) := box19921_10_gram6_leftRows.map Grid.ofRows
private theorem box19921_10_gram6_left_eq : splitChild? row19921Orientation.signs box19921_10_gram6_run0 0 0 1 11 (103498920605557) false = box19921_10_gram6_left := by decide +kernel

private def box19921_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram6_run0 0 0 1 11 (103498920605557) true).map Grid.toRows)
private def box19921_10_gram6_right : Option (Grid 12) := box19921_10_gram6_rightRows.map Grid.ofRows
private theorem box19921_10_gram6_right_eq : splitChild? row19921Orientation.signs box19921_10_gram6_run0 0 0 1 11 (103498920605557) true = box19921_10_gram6_right := by decide +kernel

private def box19921_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram6_left.bind (run row19921Orientation.signs 20 0x61b260b1321021b561a461b021303210b253615264b021303210a1b7a1b521b5605250b1b451b051))).map Grid.toRows)
private def box19921_10_gram7_run0 : Option (Grid 12) := box19921_10_gram7_run0Rows.map Grid.ofRows
private theorem box19921_10_gram7_run0_eq : (box19921_10_gram6_left.bind (run row19921Orientation.signs 20 0x61b260b1321021b561a461b021303210b253615264b021303210a1b7a1b521b5605250b1b451b051)) = box19921_10_gram7_run0 := by decide +kernel

private theorem box19921_10_gram7_run : box19921_10_gram6_left.bind (run row19921Orientation.signs 20 0x61b260b1321021b561a461b021303210b253615264b021303210a1b7a1b521b5605250b1b451b051) = box19921_10_gram7_run0 :=
  box19921_10_gram7_run0_eq

private def box19921_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram7_run0 0 0 3 11 (-94756939977111) false).map Grid.toRows)
private def box19921_10_gram7_left : Option (Grid 12) := box19921_10_gram7_leftRows.map Grid.ofRows
private theorem box19921_10_gram7_left_eq : splitChild? row19921Orientation.signs box19921_10_gram7_run0 0 0 3 11 (-94756939977111) false = box19921_10_gram7_left := by decide +kernel

private def box19921_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram7_run0 0 0 3 11 (-94756939977111) true).map Grid.toRows)
private def box19921_10_gram7_right : Option (Grid 12) := box19921_10_gram7_rightRows.map Grid.ofRows
private theorem box19921_10_gram7_right_eq : splitChild? row19921Orientation.signs box19921_10_gram7_run0 0 0 3 11 (-94756939977111) true = box19921_10_gram7_right := by decide +kernel

private def box19921_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram7_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a25343a24271724042a6a1b5a5b372b3a263b253a25363b0213063203210a3b7b3a743a721b560b1a3b761a4a5b370b3b073b25364b1))).map Grid.toRows)
private def box19921_10_gram8_run0 : Option (Grid 12) := box19921_10_gram8_run0Rows.map Grid.ofRows
private theorem box19921_10_gram8_run0_eq : (box19921_10_gram7_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a25343a24271724042a6a1b5a5b372b3a263b253a25363b0213063203210a3b7b3a743a721b560b1a3b761a4a5b370b3b073b25364b1)) = box19921_10_gram8_run0 := by decide +kernel

private def box19921_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram8_run0.bind (run row19921Orientation.signs 2 0xa3424231))).map Grid.toRows)
private def box19921_10_gram8_run32 : Option (Grid 12) := box19921_10_gram8_run32Rows.map Grid.ofRows
private theorem box19921_10_gram8_run32_eq : (box19921_10_gram8_run0.bind (run row19921Orientation.signs 2 0xa3424231)) = box19921_10_gram8_run32 := by decide +kernel

private theorem box19921_10_gram8_run : box19921_10_gram7_left.bind (run row19921Orientation.signs 34 0xa342423143212130321042a621a4a25343a24271724042a6a1b5a5b372b3a263b253a25363b0213063203210a3b7b3a743a721b560b1a3b761a4a5b370b3b073b25364b1) = box19921_10_gram8_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0xa342423143212130321042a621a4a25343a24271724042a6a1b5a5b372b3a263b253a25363b0213063203210a3b7b3a743a721b560b1a3b761a4a5b370b3b073b25364b1 box19921_10_gram8_run0_eq (box19921_10_gram8_run32_eq)

def box19921_10_gram8 : Tree 12 := .close 34 0xa342423143212130321042a621a4a25343a24271724042a6a1b5a5b372b3a263b253a25363b0213063203210a3b7b3a743a721b560b1a3b761a4a5b370b3b073b25364b1
private theorem box19921_10_gram8_checked : box19921_10_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram8_run (by decide +kernel)

private def box19921_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram7_right.bind (run row19921Orientation.signs 17 0x72414231742172402130321042a621b5a2b372b370b3a263b25364b153b163b06320))).map Grid.toRows)
private def box19921_10_gram9_run0 : Option (Grid 12) := box19921_10_gram9_run0Rows.map Grid.ofRows
private theorem box19921_10_gram9_run0_eq : (box19921_10_gram7_right.bind (run row19921Orientation.signs 17 0x72414231742172402130321042a621b5a2b372b370b3a263b25364b153b163b06320)) = box19921_10_gram9_run0 := by decide +kernel

private theorem box19921_10_gram9_run : box19921_10_gram7_right.bind (run row19921Orientation.signs 17 0x72414231742172402130321042a621b5a2b372b370b3a263b25364b153b163b06320) = box19921_10_gram9_run0 :=
  box19921_10_gram9_run0_eq

def box19921_10_gram9 : Tree 12 := .close 17 0x72414231742172402130321042a621b5a2b372b370b3a263b25364b153b163b06320
private theorem box19921_10_gram9_checked : box19921_10_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram9_run (by decide +kernel)

def box19921_10_gram7 : Tree 12 := .split 20 0x61b260b1321021b561a461b021303210b253615264b021303210a1b7a1b521b5605250b1b451b051 3 11 (-94756939977111) box19921_10_gram8 box19921_10_gram9
private theorem box19921_10_gram7_checked : box19921_10_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram7_run box19921_10_gram7_left_eq box19921_10_gram7_right_eq box19921_10_gram8_checked box19921_10_gram9_checked

private def box19921_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram6_right.bind (run row19921Orientation.signs 6 0x63a0a1b7a0b3605250b1b051))).map Grid.toRows)
private def box19921_10_gram10_run0 : Option (Grid 12) := box19921_10_gram10_run0Rows.map Grid.ofRows
private theorem box19921_10_gram10_run0_eq : (box19921_10_gram6_right.bind (run row19921Orientation.signs 6 0x63a0a1b7a0b3605250b1b051)) = box19921_10_gram10_run0 := by decide +kernel

private theorem box19921_10_gram10_run : box19921_10_gram6_right.bind (run row19921Orientation.signs 6 0x63a0a1b7a0b3605250b1b051) = box19921_10_gram10_run0 :=
  box19921_10_gram10_run0_eq

private def box19921_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram10_run0 0 0 3 11 (-94756939977111) false).map Grid.toRows)
private def box19921_10_gram10_left : Option (Grid 12) := box19921_10_gram10_leftRows.map Grid.ofRows
private theorem box19921_10_gram10_left_eq : splitChild? row19921Orientation.signs box19921_10_gram10_run0 0 0 3 11 (-94756939977111) false = box19921_10_gram10_left := by decide +kernel

private def box19921_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram10_run0 0 0 3 11 (-94756939977111) true).map Grid.toRows)
private def box19921_10_gram10_right : Option (Grid 12) := box19921_10_gram10_rightRows.map Grid.ofRows
private theorem box19921_10_gram10_right_eq : splitChild? row19921Orientation.signs box19921_10_gram10_run0 0 0 3 11 (-94756939977111) true = box19921_10_gram10_right := by decide +kernel

private def box19921_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram10_left.bind (run row19921Orientation.signs 31 0x21b561a4a5b3a1b3b073b25361b264b063b061b0b4802130a3b7b3a7b073b2536081a3b7b3a761a480736152605250b1847164b0a3b787b3a1b381b3b073))).map Grid.toRows)
private def box19921_10_gram11_run0 : Option (Grid 12) := box19921_10_gram11_run0Rows.map Grid.ofRows
private theorem box19921_10_gram11_run0_eq : (box19921_10_gram10_left.bind (run row19921Orientation.signs 31 0x21b561a4a5b3a1b3b073b25361b264b063b061b0b4802130a3b7b3a7b073b2536081a3b7b3a761a480736152605250b1847164b0a3b787b3a1b381b3b073)) = box19921_10_gram11_run0 := by decide +kernel

private theorem box19921_10_gram11_run : box19921_10_gram10_left.bind (run row19921Orientation.signs 31 0x21b561a4a5b3a1b3b073b25361b264b063b061b0b4802130a3b7b3a7b073b2536081a3b7b3a761a480736152605250b1847164b0a3b787b3a1b381b3b073) = box19921_10_gram11_run0 :=
  box19921_10_gram11_run0_eq

private def box19921_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram11_run0 0 0 1 11 (109148435015650) false).map Grid.toRows)
private def box19921_10_gram11_left : Option (Grid 12) := box19921_10_gram11_leftRows.map Grid.ofRows
private theorem box19921_10_gram11_left_eq : splitChild? row19921Orientation.signs box19921_10_gram11_run0 0 0 1 11 (109148435015650) false = box19921_10_gram11_left := by decide +kernel

private def box19921_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram11_run0 0 0 1 11 (109148435015650) true).map Grid.toRows)
private def box19921_10_gram11_right : Option (Grid 12) := box19921_10_gram11_rightRows.map Grid.ofRows
private theorem box19921_10_gram11_right_eq : splitChild? row19921Orientation.signs box19921_10_gram11_run0 0 0 1 11 (109148435015650) true = box19921_10_gram11_right := by decide +kernel

private def box19921_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram11_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a2423121306320321042a621b543a5a263b253a25360b1547121306320321021b561a4a5b375b3a1b3b25364b154b153b160b121303210))).map Grid.toRows)
private def box19921_10_gram12_run0 : Option (Grid 12) := box19921_10_gram12_run0Rows.map Grid.ofRows
private theorem box19921_10_gram12_run0_eq : (box19921_10_gram11_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a2423121306320321042a621b543a5a263b253a25360b1547121306320321021b561a4a5b375b3a1b3b25364b154b153b160b121303210)) = box19921_10_gram12_run0 := by decide +kernel

private def box19921_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram12_run0.bind (run row19921Orientation.signs 5 0xa3424231432121303210))).map Grid.toRows)
private def box19921_10_gram12_run32 : Option (Grid 12) := box19921_10_gram12_run32Rows.map Grid.ofRows
private theorem box19921_10_gram12_run32_eq : (box19921_10_gram12_run0.bind (run row19921Orientation.signs 5 0xa3424231432121303210)) = box19921_10_gram12_run32 := by decide +kernel

private theorem box19921_10_gram12_run : box19921_10_gram11_left.bind (run row19921Orientation.signs 37 0xa342423143212130321042a621a4a263a25343a2423121306320321042a621b543a5a263b253a25360b1547121306320321021b561a4a5b375b3a1b3b25364b154b153b160b121303210) = box19921_10_gram12_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0xa342423143212130321042a621a4a263a25343a2423121306320321042a621b543a5a263b253a25360b1547121306320321021b561a4a5b375b3a1b3b25364b154b153b160b121303210 box19921_10_gram12_run0_eq (box19921_10_gram12_run32_eq)

def box19921_10_gram12 : Tree 12 := .close 37 0xa342423143212130321042a621a4a263a25343a2423121306320321042a621b543a5a263b253a25360b1547121306320321021b561a4a5b375b3a1b3b25364b154b153b160b121303210
private theorem box19921_10_gram12_checked : box19921_10_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram12_run (by decide +kernel)

private def box19921_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram11_right.bind (run row19921Orientation.signs 12 0x21a661b521b561a4a1b3b2a3a263a253653263b153b13210))).map Grid.toRows)
private def box19921_10_gram13_run0 : Option (Grid 12) := box19921_10_gram13_run0Rows.map Grid.ofRows
private theorem box19921_10_gram13_run0_eq : (box19921_10_gram11_right.bind (run row19921Orientation.signs 12 0x21a661b521b561a4a1b3b2a3a263a253653263b153b13210)) = box19921_10_gram13_run0 := by decide +kernel

private theorem box19921_10_gram13_run : box19921_10_gram11_right.bind (run row19921Orientation.signs 12 0x21a661b521b561a4a1b3b2a3a263a253653263b153b13210) = box19921_10_gram13_run0 :=
  box19921_10_gram13_run0_eq

def box19921_10_gram13 : Tree 12 := .close 12 0x21a661b521b561a4a1b3b2a3a263a253653263b153b13210
private theorem box19921_10_gram13_checked : box19921_10_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram13_run (by decide +kernel)

def box19921_10_gram11 : Tree 12 := .split 31 0x21b561a4a5b3a1b3b073b25361b264b063b061b0b4802130a3b7b3a7b073b2536081a3b7b3a761a480736152605250b1847164b0a3b787b3a1b381b3b073 1 11 (109148435015650) box19921_10_gram12 box19921_10_gram13
private theorem box19921_10_gram11_checked : box19921_10_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram11_run box19921_10_gram11_left_eq box19921_10_gram11_right_eq box19921_10_gram12_checked box19921_10_gram13_checked

private def box19921_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram10_right.bind (run row19921Orientation.signs 18 0x61a464b161b261b0213060b1b45161a4b253615264b03210a3b7a1b521b5a5b3b073b253))).map Grid.toRows)
private def box19921_10_gram14_run0 : Option (Grid 12) := box19921_10_gram14_run0Rows.map Grid.ofRows
private theorem box19921_10_gram14_run0_eq : (box19921_10_gram10_right.bind (run row19921Orientation.signs 18 0x61a464b161b261b0213060b1b45161a4b253615264b03210a3b7a1b521b5a5b3b073b253)) = box19921_10_gram14_run0 := by decide +kernel

private theorem box19921_10_gram14_run : box19921_10_gram10_right.bind (run row19921Orientation.signs 18 0x61a464b161b261b0213060b1b45161a4b253615264b03210a3b7a1b521b5a5b3b073b253) = box19921_10_gram14_run0 :=
  box19921_10_gram14_run0_eq

private def box19921_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram14_run0 0 0 1 11 (109148435015650) false).map Grid.toRows)
private def box19921_10_gram14_left : Option (Grid 12) := box19921_10_gram14_leftRows.map Grid.ofRows
private theorem box19921_10_gram14_left_eq : splitChild? row19921Orientation.signs box19921_10_gram14_run0 0 0 1 11 (109148435015650) false = box19921_10_gram14_left := by decide +kernel

private def box19921_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram14_run0 0 0 1 11 (109148435015650) true).map Grid.toRows)
private def box19921_10_gram14_right : Option (Grid 12) := box19921_10_gram14_rightRows.map Grid.ofRows
private theorem box19921_10_gram14_right_eq : splitChild? row19921Orientation.signs box19921_10_gram14_run0 0 0 1 11 (109148435015650) true = box19921_10_gram14_right := by decide +kernel

private def box19921_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram14_left.bind (run row19921Orientation.signs 32 0x216021306120321021a6a1b461a4a154a263605265b154b160b1b4212130321042a621b561a4a263b253a25363b261b2b4a1b251213063203210a1b7a1b521b560b150b1))).map Grid.toRows)
private def box19921_10_gram15_run0 : Option (Grid 12) := box19921_10_gram15_run0Rows.map Grid.ofRows
private theorem box19921_10_gram15_run0_eq : (box19921_10_gram14_left.bind (run row19921Orientation.signs 32 0x216021306120321021a6a1b461a4a154a263605265b154b160b1b4212130321042a621b561a4a263b253a25363b261b2b4a1b251213063203210a1b7a1b521b560b150b1)) = box19921_10_gram15_run0 := by decide +kernel

private def box19921_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram15_run0.bind (run row19921Orientation.signs 2 0x21602130))).map Grid.toRows)
private def box19921_10_gram15_run32 : Option (Grid 12) := box19921_10_gram15_run32Rows.map Grid.ofRows
private theorem box19921_10_gram15_run32_eq : (box19921_10_gram15_run0.bind (run row19921Orientation.signs 2 0x21602130)) = box19921_10_gram15_run32 := by decide +kernel

private theorem box19921_10_gram15_run : box19921_10_gram14_left.bind (run row19921Orientation.signs 34 0x216021306120321021a6a1b461a4a154a263605265b154b160b1b4212130321042a621b561a4a263b253a25363b261b2b4a1b251213063203210a1b7a1b521b560b150b1) = box19921_10_gram15_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x216021306120321021a6a1b461a4a154a263605265b154b160b1b4212130321042a621b561a4a263b253a25363b261b2b4a1b251213063203210a1b7a1b521b560b150b1 box19921_10_gram15_run0_eq (box19921_10_gram15_run32_eq)

def box19921_10_gram15 : Tree 12 := .close 34 0x216021306120321021a6a1b461a4a154a263605265b154b160b1b4212130321042a621b561a4a263b253a25363b261b2b4a1b251213063203210a1b7a1b521b560b150b1
private theorem box19921_10_gram15_checked : box19921_10_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram15_run (by decide +kernel)

private def box19921_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram14_right.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6217472b3a263b45172406320321042a621b5a263b253a25360b1427121306320321061a472b364b160b154712130321021b561a475b3a1b370b363b261b264b1))).map Grid.toRows)
private def box19921_10_gram16_run0 : Option (Grid 12) := box19921_10_gram16_run0Rows.map Grid.ofRows
private theorem box19921_10_gram16_run0_eq : (box19921_10_gram14_right.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6217472b3a263b45172406320321042a621b5a263b253a25360b1427121306320321061a472b364b160b154712130321021b561a475b3a1b370b363b261b264b1)) = box19921_10_gram16_run0 := by decide +kernel

private def box19921_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram16_run0.bind (run row19921Orientation.signs 20 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6))).map Grid.toRows)
private def box19921_10_gram16_run32 : Option (Grid 12) := box19921_10_gram16_run32Rows.map Grid.ofRows
private theorem box19921_10_gram16_run32_eq : (box19921_10_gram16_run0.bind (run row19921Orientation.signs 20 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6)) = box19921_10_gram16_run32 := by decide +kernel

private theorem box19921_10_gram16_run : box19921_10_gram14_right.bind (run row19921Orientation.signs 52 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6217472b3a263b45172406320321042a621b5a263b253a25360b1427121306320321061a472b364b160b154712130321021b561a475b3a1b370b363b261b264b1) = box19921_10_gram16_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6217472b3a263b45172406320321042a621b5a263b253a25360b1427121306320321061a472b364b160b154712130321021b561a475b3a1b370b363b261b264b1 box19921_10_gram16_run0_eq (box19921_10_gram16_run32_eq)

def box19921_10_gram16 : Tree 12 := .close 52 0x743272413241423143212130321074ba43ba42a6217472b3a263b253a253b42172402130321042a6217472b3a263b45172406320321042a621b5a263b253a25360b1427121306320321061a472b364b160b154712130321021b561a475b3a1b370b363b261b264b1
private theorem box19921_10_gram16_checked : box19921_10_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram16_run (by decide +kernel)

def box19921_10_gram14 : Tree 12 := .split 18 0x61a464b161b261b0213060b1b45161a4b253615264b03210a3b7a1b521b5a5b3b073b253 1 11 (109148435015650) box19921_10_gram15 box19921_10_gram16
private theorem box19921_10_gram14_checked : box19921_10_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram14_run box19921_10_gram14_left_eq box19921_10_gram14_right_eq box19921_10_gram15_checked box19921_10_gram16_checked

def box19921_10_gram10 : Tree 12 := .split 6 0x63a0a1b7a0b3605250b1b051 3 11 (-94756939977111) box19921_10_gram11 box19921_10_gram14
private theorem box19921_10_gram10_checked : box19921_10_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram10_run box19921_10_gram10_left_eq box19921_10_gram10_right_eq box19921_10_gram11_checked box19921_10_gram14_checked

def box19921_10_gram6 : Tree 12 := .split 4 0xb07370a3a0b3b051 1 11 (103498920605557) box19921_10_gram7 box19921_10_gram10
private theorem box19921_10_gram6_checked : box19921_10_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram6_run box19921_10_gram6_left_eq box19921_10_gram6_right_eq box19921_10_gram7_checked box19921_10_gram10_checked

def box19921_10_gram4 : Tree 12 := .split 19 0xb253a5b365b2a05163a8a3b7b3a7a1b5a8b3a5b3b073b25386b9a3b7b3a7a3b7b3a772a3a3b7 1 11 (92199891785370) box19921_10_gram5 box19921_10_gram6
private theorem box19921_10_gram4_checked : box19921_10_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram4_run box19921_10_gram4_left_eq box19921_10_gram4_right_eq box19921_10_gram5_checked box19921_10_gram6_checked

private def box19921_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram3_right.bind (run row19921Orientation.signs 31 0x61a476a363b23210a3b763a7a1b521b5a5b3b25364b021303210603221303210b3a8a8b721b587b3b25363b261522130321063b8b3a821b5a8b3b083b253))).map Grid.toRows)
private def box19921_10_gram17_run0 : Option (Grid 12) := box19921_10_gram17_run0Rows.map Grid.ofRows
private theorem box19921_10_gram17_run0_eq : (box19921_10_gram3_right.bind (run row19921Orientation.signs 31 0x61a476a363b23210a3b763a7a1b521b5a5b3b25364b021303210603221303210b3a8a8b721b587b3b25363b261522130321063b8b3a821b5a8b3b083b253)) = box19921_10_gram17_run0 := by decide +kernel

private theorem box19921_10_gram17_run : box19921_10_gram3_right.bind (run row19921Orientation.signs 31 0x61a476a363b23210a3b763a7a1b521b5a5b3b25364b021303210603221303210b3a8a8b721b587b3b25363b261522130321063b8b3a821b5a8b3b083b253) = box19921_10_gram17_run0 :=
  box19921_10_gram17_run0_eq

private def box19921_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram17_run0 0 0 1 11 (92199891785370) false).map Grid.toRows)
private def box19921_10_gram17_left : Option (Grid 12) := box19921_10_gram17_leftRows.map Grid.ofRows
private theorem box19921_10_gram17_left_eq : splitChild? row19921Orientation.signs box19921_10_gram17_run0 0 0 1 11 (92199891785370) false = box19921_10_gram17_left := by decide +kernel

private def box19921_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram17_run0 0 0 1 11 (92199891785370) true).map Grid.toRows)
private def box19921_10_gram17_right : Option (Grid 12) := box19921_10_gram17_rightRows.map Grid.ofRows
private theorem box19921_10_gram17_right_eq : splitChild? row19921Orientation.signs box19921_10_gram17_run0 0 0 1 11 (92199891785370) true = box19921_10_gram17_right := by decide +kernel

private def box19921_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram17_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram18_run0 : Option (Grid 12) := box19921_10_gram18_run0Rows.map Grid.ofRows
private theorem box19921_10_gram18_run0_eq : (box19921_10_gram17_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram18_run0 := by decide +kernel

private theorem box19921_10_gram18_run : box19921_10_gram17_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram18_run0 :=
  box19921_10_gram18_run0_eq

def box19921_10_gram18 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram18_checked : box19921_10_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram18_run (by decide +kernel)

private def box19921_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram17_right.bind (run row19921Orientation.signs 8 0x61b26471b26176b161a46471a1b761b2))).map Grid.toRows)
private def box19921_10_gram19_run0 : Option (Grid 12) := box19921_10_gram19_run0Rows.map Grid.ofRows
private theorem box19921_10_gram19_run0_eq : (box19921_10_gram17_right.bind (run row19921Orientation.signs 8 0x61b26471b26176b161a46471a1b761b2)) = box19921_10_gram19_run0 := by decide +kernel

private theorem box19921_10_gram19_run : box19921_10_gram17_right.bind (run row19921Orientation.signs 8 0x61b26471b26176b161a46471a1b761b2) = box19921_10_gram19_run0 :=
  box19921_10_gram19_run0_eq

private def box19921_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram19_run0 0 0 3 11 (-71003378229074) false).map Grid.toRows)
private def box19921_10_gram19_left : Option (Grid 12) := box19921_10_gram19_leftRows.map Grid.ofRows
private theorem box19921_10_gram19_left_eq : splitChild? row19921Orientation.signs box19921_10_gram19_run0 0 0 3 11 (-71003378229074) false = box19921_10_gram19_left := by decide +kernel

private def box19921_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram19_run0 0 0 3 11 (-71003378229074) true).map Grid.toRows)
private def box19921_10_gram19_right : Option (Grid 12) := box19921_10_gram19_rightRows.map Grid.ofRows
private theorem box19921_10_gram19_right_eq : splitChild? row19921Orientation.signs box19921_10_gram19_run0 0 0 3 11 (-71003378229074) true = box19921_10_gram19_right := by decide +kernel

private def box19921_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram19_left.bind (run row19921Orientation.signs 32 0x42a3a243423143212130321043ba42a621b5a2b3b2536471b261b4212130321042a621b561a4a2b376a3b253a25363b261b2b26121303210a3b7a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_10_gram20_run0 : Option (Grid 12) := box19921_10_gram20_run0Rows.map Grid.ofRows
private theorem box19921_10_gram20_run0_eq : (box19921_10_gram19_left.bind (run row19921Orientation.signs 32 0x42a3a243423143212130321043ba42a621b5a2b3b2536471b261b4212130321042a621b561a4a2b376a3b253a25363b261b2b26121303210a3b7a1b521b5a5b3b253)) = box19921_10_gram20_run0 := by decide +kernel

private def box19921_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram20_run0.bind (run row19921Orientation.signs 1 0x42a3))).map Grid.toRows)
private def box19921_10_gram20_run32 : Option (Grid 12) := box19921_10_gram20_run32Rows.map Grid.ofRows
private theorem box19921_10_gram20_run32_eq : (box19921_10_gram20_run0.bind (run row19921Orientation.signs 1 0x42a3)) = box19921_10_gram20_run32 := by decide +kernel

private theorem box19921_10_gram20_run : box19921_10_gram19_left.bind (run row19921Orientation.signs 33 0x42a3a243423143212130321043ba42a621b5a2b3b2536471b261b4212130321042a621b561a4a2b376a3b253a25363b261b2b26121303210a3b7a1b521b5a5b3b253) = box19921_10_gram20_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x42a3a243423143212130321043ba42a621b5a2b3b2536471b261b4212130321042a621b561a4a2b376a3b253a25363b261b2b26121303210a3b7a1b521b5a5b3b253 box19921_10_gram20_run0_eq (box19921_10_gram20_run32_eq)

def box19921_10_gram20 : Tree 12 := .close 33 0x42a3a243423143212130321043ba42a621b5a2b3b2536471b261b4212130321042a621b561a4a2b376a3b253a25363b261b2b26121303210a3b7a1b521b5a5b3b253
private theorem box19921_10_gram20_checked : box19921_10_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram20_run (by decide +kernel)

private def box19921_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram19_right.bind (run row19921Orientation.signs 1 0xb231))).map Grid.toRows)
private def box19921_10_gram21_run0 : Option (Grid 12) := box19921_10_gram21_run0Rows.map Grid.ofRows
private theorem box19921_10_gram21_run0_eq : (box19921_10_gram19_right.bind (run row19921Orientation.signs 1 0xb231)) = box19921_10_gram21_run0 := by decide +kernel

private theorem box19921_10_gram21_run : box19921_10_gram19_right.bind (run row19921Orientation.signs 1 0xb231) = box19921_10_gram21_run0 :=
  box19921_10_gram21_run0_eq

def box19921_10_gram21 : Tree 12 := .close 1 0xb231
private theorem box19921_10_gram21_checked : box19921_10_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram21_run (by decide +kernel)

def box19921_10_gram19 : Tree 12 := .split 8 0x61b26471b26176b161a46471a1b761b2 3 11 (-71003378229074) box19921_10_gram20 box19921_10_gram21
private theorem box19921_10_gram19_checked : box19921_10_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram19_run box19921_10_gram19_left_eq box19921_10_gram19_right_eq box19921_10_gram20_checked box19921_10_gram21_checked

def box19921_10_gram17 : Tree 12 := .split 31 0x61a476a363b23210a3b763a7a1b521b5a5b3b25364b021303210603221303210b3a8a8b721b587b3b25363b261522130321063b8b3a821b5a8b3b083b253 1 11 (92199891785370) box19921_10_gram18 box19921_10_gram19
private theorem box19921_10_gram17_checked : box19921_10_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram17_run box19921_10_gram17_left_eq box19921_10_gram17_right_eq box19921_10_gram18_checked box19921_10_gram19_checked

def box19921_10_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-85344784943586) box19921_10_gram4 box19921_10_gram17
private theorem box19921_10_gram3_checked : box19921_10_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram3_run box19921_10_gram3_left_eq box19921_10_gram3_right_eq box19921_10_gram4_checked box19921_10_gram17_checked

def box19921_10_gram1 : Tree 12 := .split 18 0x65b2b2533210215342315021213032102153213032102153213032102153213032102153 1 11 (69601834144997) box19921_10_gram2 box19921_10_gram3
theorem box19921_10_gram1_checked : box19921_10_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram1_run box19921_10_gram1_left_eq box19921_10_gram1_right_eq box19921_10_gram2_checked box19921_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
