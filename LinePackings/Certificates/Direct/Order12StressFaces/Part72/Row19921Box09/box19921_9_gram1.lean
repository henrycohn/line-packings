module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.Bounds

/-! # Gram checks for row 19921 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram0_left.bind (run row19921Orientation.signs 15 0x21303210215321303210b25321303210215321303210215365b2b4513210))).map Grid.toRows)
private def box19921_9_gram1_run0 : Option (Grid 12) := box19921_9_gram1_run0Rows.map Grid.ofRows
private theorem box19921_9_gram1_run0_eq : (box19921_9_gram0_left.bind (run row19921Orientation.signs 15 0x21303210215321303210b25321303210215321303210215365b2b4513210)) = box19921_9_gram1_run0 := by decide +kernel

private theorem box19921_9_gram1_run : box19921_9_gram0_left.bind (run row19921Orientation.signs 15 0x21303210215321303210b25321303210215321303210215365b2b4513210) = box19921_9_gram1_run0 :=
  box19921_9_gram1_run0_eq

private def box19921_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram1_run0 0 0 1 11 (68937279374077) false).map Grid.toRows)
private def box19921_9_gram1_left : Option (Grid 12) := box19921_9_gram1_leftRows.map Grid.ofRows
private theorem box19921_9_gram1_left_eq : splitChild? row19921Orientation.signs box19921_9_gram1_run0 0 0 1 11 (68937279374077) false = box19921_9_gram1_left := by decide +kernel

private def box19921_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram1_run0 0 0 1 11 (68937279374077) true).map Grid.toRows)
private def box19921_9_gram1_right : Option (Grid 12) := box19921_9_gram1_rightRows.map Grid.ofRows
private theorem box19921_9_gram1_right_eq : splitChild? row19921Orientation.signs box19921_9_gram1_run0 0 0 1 11 (68937279374077) true = box19921_9_gram1_right := by decide +kernel

private def box19921_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram1_left.bind (run row19921Orientation.signs 11 0x21b3b25353b2b35232b1b2312130321021b5b253b321))).map Grid.toRows)
private def box19921_9_gram2_run0 : Option (Grid 12) := box19921_9_gram2_run0Rows.map Grid.ofRows
private theorem box19921_9_gram2_run0_eq : (box19921_9_gram1_left.bind (run row19921Orientation.signs 11 0x21b3b25353b2b35232b1b2312130321021b5b253b321)) = box19921_9_gram2_run0 := by decide +kernel

private theorem box19921_9_gram2_run : box19921_9_gram1_left.bind (run row19921Orientation.signs 11 0x21b3b25353b2b35232b1b2312130321021b5b253b321) = box19921_9_gram2_run0 :=
  box19921_9_gram2_run0_eq

def box19921_9_gram2 : Tree 12 := .close 11 0x21b3b25353b2b35232b1b2312130321021b5b253b321
private theorem box19921_9_gram2_checked : box19921_9_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram2_run (by decide +kernel)

private def box19921_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram1_right.bind (run row19921Orientation.signs 1 0xa1b7))).map Grid.toRows)
private def box19921_9_gram3_run0 : Option (Grid 12) := box19921_9_gram3_run0Rows.map Grid.ofRows
private theorem box19921_9_gram3_run0_eq : (box19921_9_gram1_right.bind (run row19921Orientation.signs 1 0xa1b7)) = box19921_9_gram3_run0 := by decide +kernel

private theorem box19921_9_gram3_run : box19921_9_gram1_right.bind (run row19921Orientation.signs 1 0xa1b7) = box19921_9_gram3_run0 :=
  box19921_9_gram3_run0_eq

private def box19921_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram3_run0 0 0 3 11 (-84542385757396) false).map Grid.toRows)
private def box19921_9_gram3_left : Option (Grid 12) := box19921_9_gram3_leftRows.map Grid.ofRows
private theorem box19921_9_gram3_left_eq : splitChild? row19921Orientation.signs box19921_9_gram3_run0 0 0 3 11 (-84542385757396) false = box19921_9_gram3_left := by decide +kernel

private def box19921_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram3_run0 0 0 3 11 (-84542385757396) true).map Grid.toRows)
private def box19921_9_gram3_right : Option (Grid 12) := box19921_9_gram3_rightRows.map Grid.ofRows
private theorem box19921_9_gram3_right_eq : splitChild? row19921Orientation.signs box19921_9_gram3_run0 0 0 3 11 (-84542385757396) true = box19921_9_gram3_right := by decide +kernel

private def box19921_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram3_left.bind (run row19921Orientation.signs 21 0xa1b521b587b3a5b3b3a7a3b7b3a7a3b7b3a7b073b253423163baa3b7b3a743a5a5b3a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_9_gram4_run0 : Option (Grid 12) := box19921_9_gram4_run0Rows.map Grid.ofRows
private theorem box19921_9_gram4_run0_eq : (box19921_9_gram3_left.bind (run row19921Orientation.signs 21 0xa1b521b587b3a5b3b3a7a3b7b3a7a3b7b3a7b073b253423163baa3b7b3a743a5a5b3a3b7b3a772a3a3b7)) = box19921_9_gram4_run0 := by decide +kernel

private theorem box19921_9_gram4_run : box19921_9_gram3_left.bind (run row19921Orientation.signs 21 0xa1b521b587b3a5b3b3a7a3b7b3a7a3b7b3a7b073b253423163baa3b7b3a743a5a5b3a3b7b3a772a3a3b7) = box19921_9_gram4_run0 :=
  box19921_9_gram4_run0_eq

private def box19921_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram4_run0 0 0 1 11 (91747215630158) false).map Grid.toRows)
private def box19921_9_gram4_left : Option (Grid 12) := box19921_9_gram4_leftRows.map Grid.ofRows
private theorem box19921_9_gram4_left_eq : splitChild? row19921Orientation.signs box19921_9_gram4_run0 0 0 1 11 (91747215630158) false = box19921_9_gram4_left := by decide +kernel

private def box19921_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram4_run0 0 0 1 11 (91747215630158) true).map Grid.toRows)
private def box19921_9_gram4_right : Option (Grid 12) := box19921_9_gram4_rightRows.map Grid.ofRows
private theorem box19921_9_gram4_right_eq : splitChild? row19921Orientation.signs box19921_9_gram4_run0 0 0 1 11 (91747215630158) true = box19921_9_gram4_right := by decide +kernel

private def box19921_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram4_left.bind (run row19921Orientation.signs 32 0x403243b142b132b1b4a143a1b2314031b42143212130321042a621b543a5a1b3b253a253a5b14371b25164b02130321071baa1b7a1b521b571b3b253605250b1b451b051502121303210))).map Grid.toRows)
private def box19921_9_gram5_run0 : Option (Grid 12) := box19921_9_gram5_run0Rows.map Grid.ofRows
private theorem box19921_9_gram5_run0_eq : (box19921_9_gram4_left.bind (run row19921Orientation.signs 32 0x403243b142b132b1b4a143a1b2314031b42143212130321042a621b543a5a1b3b253a253a5b14371b25164b02130321071baa1b7a1b521b571b3b253605250b1b451b051502121303210)) = box19921_9_gram5_run0 := by decide +kernel

private def box19921_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram5_run0.bind (run row19921Orientation.signs 5 0x403243b142b132b1b4a1))).map Grid.toRows)
private def box19921_9_gram5_run32 : Option (Grid 12) := box19921_9_gram5_run32Rows.map Grid.ofRows
private theorem box19921_9_gram5_run32_eq : (box19921_9_gram5_run0.bind (run row19921Orientation.signs 5 0x403243b142b132b1b4a1)) = box19921_9_gram5_run32 := by decide +kernel

private theorem box19921_9_gram5_run : box19921_9_gram4_left.bind (run row19921Orientation.signs 37 0x403243b142b132b1b4a143a1b2314031b42143212130321042a621b543a5a1b3b253a253a5b14371b25164b02130321071baa1b7a1b521b571b3b253605250b1b451b051502121303210) = box19921_9_gram5_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0x403243b142b132b1b4a143a1b2314031b42143212130321042a621b543a5a1b3b253a253a5b14371b25164b02130321071baa1b7a1b521b571b3b253605250b1b451b051502121303210 box19921_9_gram5_run0_eq (box19921_9_gram5_run32_eq)

def box19921_9_gram5 : Tree 12 := .close 37 0x403243b142b132b1b4a143a1b2314031b42143212130321042a621b543a5a1b3b253a253a5b14371b25164b02130321071baa1b7a1b521b571b3b253605250b1b451b051502121303210
private theorem box19921_9_gram5_checked : box19921_9_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram5_run (by decide +kernel)

private def box19921_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram4_right.bind (run row19921Orientation.signs 22 0x61a464b0605250b1b07361522130321070b3b073b2532130321070b8a1b721b5b25365b2b051502121303210))).map Grid.toRows)
private def box19921_9_gram6_run0 : Option (Grid 12) := box19921_9_gram6_run0Rows.map Grid.ofRows
private theorem box19921_9_gram6_run0_eq : (box19921_9_gram4_right.bind (run row19921Orientation.signs 22 0x61a464b0605250b1b07361522130321070b3b073b2532130321070b8a1b721b5b25365b2b051502121303210)) = box19921_9_gram6_run0 := by decide +kernel

private theorem box19921_9_gram6_run : box19921_9_gram4_right.bind (run row19921Orientation.signs 22 0x61a464b0605250b1b07361522130321070b3b073b2532130321070b8a1b721b5b25365b2b051502121303210) = box19921_9_gram6_run0 :=
  box19921_9_gram6_run0_eq

private def box19921_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram6_run0 0 0 1 11 (103152183758199) false).map Grid.toRows)
private def box19921_9_gram6_left : Option (Grid 12) := box19921_9_gram6_leftRows.map Grid.ofRows
private theorem box19921_9_gram6_left_eq : splitChild? row19921Orientation.signs box19921_9_gram6_run0 0 0 1 11 (103152183758199) false = box19921_9_gram6_left := by decide +kernel

private def box19921_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram6_run0 0 0 1 11 (103152183758199) true).map Grid.toRows)
private def box19921_9_gram6_right : Option (Grid 12) := box19921_9_gram6_rightRows.map Grid.ofRows
private theorem box19921_9_gram6_right_eq : splitChild? row19921Orientation.signs box19921_9_gram6_run0 0 0 1 11 (103152183758199) true = box19921_9_gram6_right := by decide +kernel

private def box19921_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram6_left.bind (run row19921Orientation.signs 32 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3a263b253a25360b121306320321021b561a4b25364b160b12130321021b561a4b25361b264b1b4a1b25163b061b021303210a1b7a1b521b5605260b150b1b051))).map Grid.toRows)
private def box19921_9_gram7_run0 : Option (Grid 12) := box19921_9_gram7_run0Rows.map Grid.ofRows
private theorem box19921_9_gram7_run0_eq : (box19921_9_gram6_left.bind (run row19921Orientation.signs 32 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3a263b253a25360b121306320321021b561a4b25364b160b12130321021b561a4b25361b264b1b4a1b25163b061b021303210a1b7a1b521b5605260b150b1b051)) = box19921_9_gram7_run0 := by decide +kernel

private def box19921_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram7_run0.bind (run row19921Orientation.signs 22 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3))).map Grid.toRows)
private def box19921_9_gram7_run32 : Option (Grid 12) := box19921_9_gram7_run32Rows.map Grid.ofRows
private theorem box19921_9_gram7_run32_eq : (box19921_9_gram7_run0.bind (run row19921Orientation.signs 22 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3)) = box19921_9_gram7_run32 := by decide +kernel

private theorem box19921_9_gram7_run : box19921_9_gram6_left.bind (run row19921Orientation.signs 54 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3a263b253a25360b121306320321021b561a4b25364b160b12130321021b561a4b25361b264b1b4a1b25163b061b021303210a1b7a1b521b5605260b150b1b051) = box19921_9_gram7_run32 :=
  run_from_eq row19921Orientation.signs 32 22 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3a263b253a25360b121306320321021b561a4b25364b160b12130321021b561a4b25361b264b1b4a1b25163b061b021303210a1b7a1b521b5605260b150b1b051 box19921_9_gram7_run0_eq (box19921_9_gram7_run32_eq)

def box19921_9_gram7 : Tree 12 := .close 54 0xa241423143212130321043baa1b742a6a1b421a4a263a25371424271b421724021306320321042a621b572b3a263b253a25360b121306320321021b561a4b25364b160b12130321021b561a4b25361b264b1b4a1b25163b061b021303210a1b7a1b521b5605260b150b1b051
private theorem box19921_9_gram7_checked : box19921_9_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram7_run (by decide +kernel)

private def box19921_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram6_right.bind (run row19921Orientation.signs 7 0x60b161a464b0a1b7605250b1b051))).map Grid.toRows)
private def box19921_9_gram8_run0 : Option (Grid 12) := box19921_9_gram8_run0Rows.map Grid.ofRows
private theorem box19921_9_gram8_run0_eq : (box19921_9_gram6_right.bind (run row19921Orientation.signs 7 0x60b161a464b0a1b7605250b1b051)) = box19921_9_gram8_run0 := by decide +kernel

private theorem box19921_9_gram8_run : box19921_9_gram6_right.bind (run row19921Orientation.signs 7 0x60b161a464b0a1b7605250b1b051) = box19921_9_gram8_run0 :=
  box19921_9_gram8_run0_eq

private def box19921_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram8_run0 0 0 3 11 (-93999993730629) false).map Grid.toRows)
private def box19921_9_gram8_left : Option (Grid 12) := box19921_9_gram8_leftRows.map Grid.ofRows
private theorem box19921_9_gram8_left_eq : splitChild? row19921Orientation.signs box19921_9_gram8_run0 0 0 3 11 (-93999993730629) false = box19921_9_gram8_left := by decide +kernel

private def box19921_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram8_run0 0 0 3 11 (-93999993730629) true).map Grid.toRows)
private def box19921_9_gram8_right : Option (Grid 12) := box19921_9_gram8_rightRows.map Grid.ofRows
private theorem box19921_9_gram8_right_eq : splitChild? row19921Orientation.signs box19921_9_gram8_run0 0 0 3 11 (-93999993730629) true = box19921_9_gram8_right := by decide +kernel

private def box19921_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram8_left.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b370b3b0738073b25361b264b1847163b021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b370b3b25361b2a3b7b3a761b021303210a3b721b5b073b253))).map Grid.toRows)
private def box19921_9_gram9_run0 : Option (Grid 12) := box19921_9_gram9_run0Rows.map Grid.ofRows
private theorem box19921_9_gram9_run0_eq : (box19921_9_gram8_left.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b370b3b0738073b25361b264b1847163b021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b370b3b25361b2a3b7b3a761b021303210a3b721b5b073b253)) = box19921_9_gram9_run0 := by decide +kernel

private def box19921_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_run0.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3))).map Grid.toRows)
private def box19921_9_gram9_run32 : Option (Grid 12) := box19921_9_gram9_run32Rows.map Grid.ofRows
private theorem box19921_9_gram9_run32_eq : (box19921_9_gram9_run0.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3)) = box19921_9_gram9_run32 := by decide +kernel

private def box19921_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_run32.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a7))).map Grid.toRows)
private def box19921_9_gram9_run64 : Option (Grid 12) := box19921_9_gram9_run64Rows.map Grid.ofRows
private theorem box19921_9_gram9_run64_eq : (box19921_9_gram9_run32.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a7)) = box19921_9_gram9_run64 := by decide +kernel

private def box19921_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_run64.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5))).map Grid.toRows)
private def box19921_9_gram9_run96 : Option (Grid 12) := box19921_9_gram9_run96Rows.map Grid.ofRows
private theorem box19921_9_gram9_run96_eq : (box19921_9_gram9_run64.bind (run row19921Orientation.signs 32 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5)) = box19921_9_gram9_run96 := by decide +kernel

private def box19921_9_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_run96.bind (run row19921Orientation.signs 22 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b17240213063203210))).map Grid.toRows)
private def box19921_9_gram9_run128 : Option (Grid 12) := box19921_9_gram9_run128Rows.map Grid.ofRows
private theorem box19921_9_gram9_run128_eq : (box19921_9_gram9_run96.bind (run row19921Orientation.signs 22 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b17240213063203210)) = box19921_9_gram9_run128 := by decide +kernel

private theorem box19921_9_gram9_run : box19921_9_gram8_left.bind (run row19921Orientation.signs 150 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b370b3b0738073b25361b264b1847163b021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b370b3b25361b2a3b7b3a761b021303210a3b721b5b073b253) = box19921_9_gram9_run128 :=
  run_from_eq row19921Orientation.signs 32 118 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b370b3b0738073b25361b264b1847163b021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b370b3b25361b2a3b7b3a761b021303210a3b721b5b073b253 box19921_9_gram9_run0_eq (run_from_eq row19921Orientation.signs 32 86 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3 box19921_9_gram9_run32_eq (run_from_eq row19921Orientation.signs 32 54 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a7 box19921_9_gram9_run64_eq (run_from_eq row19921Orientation.signs 32 22 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5 box19921_9_gram9_run96_eq (box19921_9_gram9_run128_eq))))

private def box19921_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram9_run128 0 0 1 11 (108854667822219) false).map Grid.toRows)
private def box19921_9_gram9_left : Option (Grid 12) := box19921_9_gram9_leftRows.map Grid.ofRows
private theorem box19921_9_gram9_left_eq : splitChild? row19921Orientation.signs box19921_9_gram9_run128 0 0 1 11 (108854667822219) false = box19921_9_gram9_left := by decide +kernel

private def box19921_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram9_run128 0 0 1 11 (108854667822219) true).map Grid.toRows)
private def box19921_9_gram9_right : Option (Grid 12) := box19921_9_gram9_rightRows.map Grid.ofRows
private theorem box19921_9_gram9_right_eq : splitChild? row19921Orientation.signs box19921_9_gram9_run128 0 0 1 11 (108854667822219) true = box19921_9_gram9_right := by decide +kernel

private def box19921_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_left.bind (run row19921Orientation.signs 5 0xa5435432432121303210))).map Grid.toRows)
private def box19921_9_gram10_run0 : Option (Grid 12) := box19921_9_gram10_run0Rows.map Grid.ofRows
private theorem box19921_9_gram10_run0_eq : (box19921_9_gram9_left.bind (run row19921Orientation.signs 5 0xa5435432432121303210)) = box19921_9_gram10_run0 := by decide +kernel

private theorem box19921_9_gram10_run : box19921_9_gram9_left.bind (run row19921Orientation.signs 5 0xa5435432432121303210) = box19921_9_gram10_run0 :=
  box19921_9_gram10_run0_eq

def box19921_9_gram10 : Tree 12 := .close 5 0xa5435432432121303210
private theorem box19921_9_gram10_checked : box19921_9_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram10_run (by decide +kernel)

private def box19921_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram9_right.bind (run row19921Orientation.signs 5 0xa5435432432121303210))).map Grid.toRows)
private def box19921_9_gram11_run0 : Option (Grid 12) := box19921_9_gram11_run0Rows.map Grid.ofRows
private theorem box19921_9_gram11_run0_eq : (box19921_9_gram9_right.bind (run row19921Orientation.signs 5 0xa5435432432121303210)) = box19921_9_gram11_run0 := by decide +kernel

private theorem box19921_9_gram11_run : box19921_9_gram9_right.bind (run row19921Orientation.signs 5 0xa5435432432121303210) = box19921_9_gram11_run0 :=
  box19921_9_gram11_run0_eq

def box19921_9_gram11 : Tree 12 := .close 5 0xa5435432432121303210
private theorem box19921_9_gram11_checked : box19921_9_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram11_run (by decide +kernel)

def box19921_9_gram9 : Tree 12 := .split 150 0x42a6217472b3a263b253a253724021306320321042a6217472b3a263b253a25364b160b1724021306320321043a742a661a42174a5b372b3a263b253a25361b264b160b1b480724021303210b3a742a661a4217472b3a1b3b0738073a263b253a25361b26320321042a6a1b5217487b3a5b3a263b253a25364b160b17240213063203210a3b7b3a742a621b561a4a5b372b3a1b3a263b253a25361b264b160b1b480213063203210a3b7b3a761a461b264b160b18471b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b3b0738073b25361b264b1b48021303210a3b7b3a7a1b521b561a487b3a5b3a1b370b3b0738073b25361b264b1847163b021303210a3b7b3a7a1b521b561a487b3a5b3a1b381b370b3b25361b2a3b7b3a761b021303210a3b721b5b073b253 1 11 (108854667822219) box19921_9_gram10 box19921_9_gram11
private theorem box19921_9_gram9_checked : box19921_9_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram9_run box19921_9_gram9_left_eq box19921_9_gram9_right_eq box19921_9_gram10_checked box19921_9_gram11_checked

private def box19921_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram8_right.bind (run row19921Orientation.signs 32 0x21b52174b27372414231742172402130321021b642a661a472b3a263b253a25364b1b261423121306320321021b561a4b25361b260b164b02130321021b543a561a4a5b3605250b1547164b063b061b0a3b7a1b5a5b375b3b073b253))).map Grid.toRows)
private def box19921_9_gram12_run0 : Option (Grid 12) := box19921_9_gram12_run0Rows.map Grid.ofRows
private theorem box19921_9_gram12_run0_eq : (box19921_9_gram8_right.bind (run row19921Orientation.signs 32 0x21b52174b27372414231742172402130321021b642a661a472b3a263b253a25364b1b261423121306320321021b561a4b25361b260b164b02130321021b543a561a4a5b3605250b1547164b063b061b0a3b7a1b5a5b375b3b073b253)) = box19921_9_gram12_run0 := by decide +kernel

private def box19921_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram12_run0.bind (run row19921Orientation.signs 14 0x21b52174b27372414231742172402130321021b642a661a472b3a263))).map Grid.toRows)
private def box19921_9_gram12_run32 : Option (Grid 12) := box19921_9_gram12_run32Rows.map Grid.ofRows
private theorem box19921_9_gram12_run32_eq : (box19921_9_gram12_run0.bind (run row19921Orientation.signs 14 0x21b52174b27372414231742172402130321021b642a661a472b3a263)) = box19921_9_gram12_run32 := by decide +kernel

private theorem box19921_9_gram12_run : box19921_9_gram8_right.bind (run row19921Orientation.signs 46 0x21b52174b27372414231742172402130321021b642a661a472b3a263b253a25364b1b261423121306320321021b561a4b25361b260b164b02130321021b543a561a4a5b3605250b1547164b063b061b0a3b7a1b5a5b375b3b073b253) = box19921_9_gram12_run32 :=
  run_from_eq row19921Orientation.signs 32 14 0x21b52174b27372414231742172402130321021b642a661a472b3a263b253a25364b1b261423121306320321021b561a4b25361b260b164b02130321021b543a561a4a5b3605250b1547164b063b061b0a3b7a1b5a5b375b3b073b253 box19921_9_gram12_run0_eq (box19921_9_gram12_run32_eq)

def box19921_9_gram12 : Tree 12 := .close 46 0x21b52174b27372414231742172402130321021b642a661a472b3a263b253a25364b1b261423121306320321021b561a4b25361b260b164b02130321021b543a561a4a5b3605250b1547164b063b061b0a3b7a1b5a5b375b3b073b253
private theorem box19921_9_gram12_checked : box19921_9_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram12_run (by decide +kernel)

def box19921_9_gram8 : Tree 12 := .split 7 0x60b161a464b0a1b7605250b1b051 3 11 (-93999993730629) box19921_9_gram9 box19921_9_gram12
private theorem box19921_9_gram8_checked : box19921_9_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram8_run box19921_9_gram8_left_eq box19921_9_gram8_right_eq box19921_9_gram9_checked box19921_9_gram12_checked

def box19921_9_gram6 : Tree 12 := .split 22 0x61a464b0605250b1b07361522130321070b3b073b2532130321070b8a1b721b5b25365b2b051502121303210 1 11 (103152183758199) box19921_9_gram7 box19921_9_gram8
private theorem box19921_9_gram6_checked : box19921_9_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram6_run box19921_9_gram6_left_eq box19921_9_gram6_right_eq box19921_9_gram7_checked box19921_9_gram8_checked

def box19921_9_gram4 : Tree 12 := .split 21 0xa1b521b587b3a5b3b3a7a3b7b3a7a3b7b3a7b073b253423163baa3b7b3a743a5a5b3a3b7b3a772a3a3b7 1 11 (91747215630158) box19921_9_gram5 box19921_9_gram6
private theorem box19921_9_gram4_checked : box19921_9_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram4_run box19921_9_gram4_left_eq box19921_9_gram4_right_eq box19921_9_gram5_checked box19921_9_gram6_checked

private def box19921_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram3_right.bind (run row19921Orientation.signs 28 0xb05121303210b3a8a8b7a1b521b561a464b161a487b3a5b376a3b25363b261b261522130321063b864a8b3a8a1b521b5a8b3a5b3b083b253))).map Grid.toRows)
private def box19921_9_gram13_run0 : Option (Grid 12) := box19921_9_gram13_run0Rows.map Grid.ofRows
private theorem box19921_9_gram13_run0_eq : (box19921_9_gram3_right.bind (run row19921Orientation.signs 28 0xb05121303210b3a8a8b7a1b521b561a464b161a487b3a5b376a3b25363b261b261522130321063b864a8b3a8a1b521b5a8b3a5b3b083b253)) = box19921_9_gram13_run0 := by decide +kernel

private theorem box19921_9_gram13_run : box19921_9_gram3_right.bind (run row19921Orientation.signs 28 0xb05121303210b3a8a8b7a1b521b561a464b161a487b3a5b376a3b25363b261b261522130321063b864a8b3a8a1b521b5a8b3a5b3b083b253) = box19921_9_gram13_run0 :=
  box19921_9_gram13_run0_eq

private def box19921_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram13_run0 0 0 1 11 (94118638430090) false).map Grid.toRows)
private def box19921_9_gram13_left : Option (Grid 12) := box19921_9_gram13_leftRows.map Grid.ofRows
private theorem box19921_9_gram13_left_eq : splitChild? row19921Orientation.signs box19921_9_gram13_run0 0 0 1 11 (94118638430090) false = box19921_9_gram13_left := by decide +kernel

private def box19921_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram13_run0 0 0 1 11 (94118638430090) true).map Grid.toRows)
private def box19921_9_gram13_right : Option (Grid 12) := box19921_9_gram13_rightRows.map Grid.ofRows
private theorem box19921_9_gram13_right_eq : splitChild? row19921Orientation.signs box19921_9_gram13_run0 0 0 1 11 (94118638430090) true = box19921_9_gram13_right := by decide +kernel

private def box19921_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram13_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram14_run0 : Option (Grid 12) := box19921_9_gram14_run0Rows.map Grid.ofRows
private theorem box19921_9_gram14_run0_eq : (box19921_9_gram13_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram14_run0 := by decide +kernel

private theorem box19921_9_gram14_run : box19921_9_gram13_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram14_run0 :=
  box19921_9_gram14_run0_eq

def box19921_9_gram14 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram14_checked : box19921_9_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram14_run (by decide +kernel)

private def box19921_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram13_right.bind (run row19921Orientation.signs 14 0xb1622130321021b661a4b2536471b26121303210a1b761a461b26471))).map Grid.toRows)
private def box19921_9_gram15_run0 : Option (Grid 12) := box19921_9_gram15_run0Rows.map Grid.ofRows
private theorem box19921_9_gram15_run0_eq : (box19921_9_gram13_right.bind (run row19921Orientation.signs 14 0xb1622130321021b661a4b2536471b26121303210a1b761a461b26471)) = box19921_9_gram15_run0 := by decide +kernel

private theorem box19921_9_gram15_run : box19921_9_gram13_right.bind (run row19921Orientation.signs 14 0xb1622130321021b661a4b2536471b26121303210a1b761a461b26471) = box19921_9_gram15_run0 :=
  box19921_9_gram15_run0_eq

def box19921_9_gram15 : Tree 12 := .close 14 0xb1622130321021b661a4b2536471b26121303210a1b761a461b26471
private theorem box19921_9_gram15_checked : box19921_9_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram15_run (by decide +kernel)

def box19921_9_gram13 : Tree 12 := .split 28 0xb05121303210b3a8a8b7a1b521b561a464b161a487b3a5b376a3b25363b261b261522130321063b864a8b3a8a1b521b5a8b3a5b3b083b253 1 11 (94118638430090) box19921_9_gram14 box19921_9_gram15
private theorem box19921_9_gram13_checked : box19921_9_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram13_run box19921_9_gram13_left_eq box19921_9_gram13_right_eq box19921_9_gram14_checked box19921_9_gram15_checked

def box19921_9_gram3 : Tree 12 := .split 1 0xa1b7 3 11 (-84542385757396) box19921_9_gram4 box19921_9_gram13
private theorem box19921_9_gram3_checked : box19921_9_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram3_run box19921_9_gram3_left_eq box19921_9_gram3_right_eq box19921_9_gram4_checked box19921_9_gram13_checked

def box19921_9_gram1 : Tree 12 := .split 15 0x21303210215321303210b25321303210215321303210215365b2b4513210 1 11 (68937279374077) box19921_9_gram2 box19921_9_gram3
theorem box19921_9_gram1_checked : box19921_9_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram1_run box19921_9_gram1_left_eq box19921_9_gram1_right_eq box19921_9_gram2_checked box19921_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
