module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19921_8_start : Option (Grid 12) := box19921_8_startRows.map Grid.ofRows
private theorem box19921_8_start_eq : (some (angleStart row19921Pattern row19921Cuts (206743370393976, 207112806300908))) = box19921_8_start := by decide +kernel

private def box19921_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265a3b7b3a77051502121303210a3b7215321303210b3a821535471))).map Grid.toRows)
private def box19921_8_gram0_run0 : Option (Grid 12) := box19921_8_gram0_run0Rows.map Grid.ofRows
private theorem box19921_8_gram0_run0_eq : (box19921_8_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265a3b7b3a77051502121303210a3b7215321303210b3a821535471)) = box19921_8_gram0_run0 := by decide +kernel

private theorem box19921_8_gram0_run : box19921_8_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265a3b7b3a77051502121303210a3b7215321303210b3a821535471) = box19921_8_gram0_run0 :=
  box19921_8_gram0_run0_eq

private def box19921_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram0_run0 0 0 1 11 (114310876403838) false).map Grid.toRows)
private def box19921_8_gram0_left : Option (Grid 12) := box19921_8_gram0_leftRows.map Grid.ofRows
private theorem box19921_8_gram0_left_eq : splitChild? row19921Orientation.signs box19921_8_gram0_run0 0 0 1 11 (114310876403838) false = box19921_8_gram0_left := by decide +kernel

private def box19921_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram0_run0 0 0 1 11 (114310876403838) true).map Grid.toRows)
private def box19921_8_gram0_right : Option (Grid 12) := box19921_8_gram0_rightRows.map Grid.ofRows
private theorem box19921_8_gram0_right_eq : splitChild? row19921Orientation.signs box19921_8_gram0_run0 0 0 1 11 (114310876403838) true = box19921_8_gram0_right := by decide +kernel

private def box19921_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram0_left.bind (run row19921Orientation.signs 12 0x21303210215321303210b253215321303210215365b2b451))).map Grid.toRows)
private def box19921_8_gram1_run0 : Option (Grid 12) := box19921_8_gram1_run0Rows.map Grid.ofRows
private theorem box19921_8_gram1_run0_eq : (box19921_8_gram0_left.bind (run row19921Orientation.signs 12 0x21303210215321303210b253215321303210215365b2b451)) = box19921_8_gram1_run0 := by decide +kernel

private theorem box19921_8_gram1_run : box19921_8_gram0_left.bind (run row19921Orientation.signs 12 0x21303210215321303210b253215321303210215365b2b451) = box19921_8_gram1_run0 :=
  box19921_8_gram1_run0_eq

private def box19921_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram1_run0 0 0 1 11 (68270955400965) false).map Grid.toRows)
private def box19921_8_gram1_left : Option (Grid 12) := box19921_8_gram1_leftRows.map Grid.ofRows
private theorem box19921_8_gram1_left_eq : splitChild? row19921Orientation.signs box19921_8_gram1_run0 0 0 1 11 (68270955400965) false = box19921_8_gram1_left := by decide +kernel

private def box19921_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram1_run0 0 0 1 11 (68270955400965) true).map Grid.toRows)
private def box19921_8_gram1_right : Option (Grid 12) := box19921_8_gram1_rightRows.map Grid.ofRows
private theorem box19921_8_gram1_right_eq : splitChild? row19921Orientation.signs box19921_8_gram1_run0 0 0 1 11 (68270955400965) true = box19921_8_gram1_right := by decide +kernel

private def box19921_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram1_left.bind (run row19921Orientation.signs 8 0x103232b1b2312130321021b5b253b321))).map Grid.toRows)
private def box19921_8_gram2_run0 : Option (Grid 12) := box19921_8_gram2_run0Rows.map Grid.ofRows
private theorem box19921_8_gram2_run0_eq : (box19921_8_gram1_left.bind (run row19921Orientation.signs 8 0x103232b1b2312130321021b5b253b321)) = box19921_8_gram2_run0 := by decide +kernel

private theorem box19921_8_gram2_run : box19921_8_gram1_left.bind (run row19921Orientation.signs 8 0x103232b1b2312130321021b5b253b321) = box19921_8_gram2_run0 :=
  box19921_8_gram2_run0_eq

def box19921_8_gram2 : Tree 12 := .close 8 0x103232b1b2312130321021b5b253b321
private theorem box19921_8_gram2_checked : box19921_8_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram2_run (by decide +kernel)

private def box19921_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_8_gram3_run0 : Option (Grid 12) := box19921_8_gram3_run0Rows.map Grid.ofRows
private theorem box19921_8_gram3_run0_eq : (box19921_8_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_8_gram3_run0 := by decide +kernel

private theorem box19921_8_gram3_run : box19921_8_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_8_gram3_run0 :=
  box19921_8_gram3_run0_eq

private def box19921_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram3_run0 0 0 3 11 (-83741766721148) false).map Grid.toRows)
private def box19921_8_gram3_left : Option (Grid 12) := box19921_8_gram3_leftRows.map Grid.ofRows
private theorem box19921_8_gram3_left_eq : splitChild? row19921Orientation.signs box19921_8_gram3_run0 0 0 3 11 (-83741766721148) false = box19921_8_gram3_left := by decide +kernel

private def box19921_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram3_run0 0 0 3 11 (-83741766721148) true).map Grid.toRows)
private def box19921_8_gram3_right : Option (Grid 12) := box19921_8_gram3_rightRows.map Grid.ofRows
private theorem box19921_8_gram3_right_eq : splitChild? row19921Orientation.signs box19921_8_gram3_run0 0 0 3 11 (-83741766721148) true = box19921_8_gram3_right := by decide +kernel

private def box19921_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram3_left.bind (run row19921Orientation.signs 10 0x63bab3a7a1b5a5b3b073a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box19921_8_gram4_run0 : Option (Grid 12) := box19921_8_gram4_run0Rows.map Grid.ofRows
private theorem box19921_8_gram4_run0_eq : (box19921_8_gram3_left.bind (run row19921Orientation.signs 10 0x63bab3a7a1b5a5b3b073a3b7b3a7a3b7b3a7a3b7)) = box19921_8_gram4_run0 := by decide +kernel

private theorem box19921_8_gram4_run : box19921_8_gram3_left.bind (run row19921Orientation.signs 10 0x63bab3a7a1b5a5b3b073a3b7b3a7a3b7b3a7a3b7) = box19921_8_gram4_run0 :=
  box19921_8_gram4_run0_eq

private def box19921_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram4_run0 0 0 1 11 (91290915902401) false).map Grid.toRows)
private def box19921_8_gram4_left : Option (Grid 12) := box19921_8_gram4_leftRows.map Grid.ofRows
private theorem box19921_8_gram4_left_eq : splitChild? row19921Orientation.signs box19921_8_gram4_run0 0 0 1 11 (91290915902401) false = box19921_8_gram4_left := by decide +kernel

private def box19921_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram4_run0 0 0 1 11 (91290915902401) true).map Grid.toRows)
private def box19921_8_gram4_right : Option (Grid 12) := box19921_8_gram4_rightRows.map Grid.ofRows
private theorem box19921_8_gram4_right_eq : splitChild? row19921Orientation.signs box19921_8_gram4_run0 0 0 1 11 (91290915902401) true = box19921_8_gram4_right := by decide +kernel

private def box19921_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19921_8_gram5_run0 : Option (Grid 12) := box19921_8_gram5_run0Rows.map Grid.ofRows
private theorem box19921_8_gram5_run0_eq : (box19921_8_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031)) = box19921_8_gram5_run0 := by decide +kernel

private theorem box19921_8_gram5_run : box19921_8_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031) = box19921_8_gram5_run0 :=
  box19921_8_gram5_run0_eq

def box19921_8_gram5 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19921_8_gram5_checked : box19921_8_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram5_run (by decide +kernel)

private def box19921_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram4_right.bind (run row19921Orientation.signs 15 0x60b161a464b06152605250b12130321021b5b073a1b770b3b25365b2b051))).map Grid.toRows)
private def box19921_8_gram6_run0 : Option (Grid 12) := box19921_8_gram6_run0Rows.map Grid.ofRows
private theorem box19921_8_gram6_run0_eq : (box19921_8_gram4_right.bind (run row19921Orientation.signs 15 0x60b161a464b06152605250b12130321021b5b073a1b770b3b25365b2b051)) = box19921_8_gram6_run0 := by decide +kernel

private theorem box19921_8_gram6_run : box19921_8_gram4_right.bind (run row19921Orientation.signs 15 0x60b161a464b06152605250b12130321021b5b073a1b770b3b25365b2b051) = box19921_8_gram6_run0 :=
  box19921_8_gram6_run0_eq

private def box19921_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram6_run0 0 0 1 11 (102800896153119) false).map Grid.toRows)
private def box19921_8_gram6_left : Option (Grid 12) := box19921_8_gram6_leftRows.map Grid.ofRows
private theorem box19921_8_gram6_left_eq : splitChild? row19921Orientation.signs box19921_8_gram6_run0 0 0 1 11 (102800896153119) false = box19921_8_gram6_left := by decide +kernel

private def box19921_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram6_run0 0 0 1 11 (102800896153119) true).map Grid.toRows)
private def box19921_8_gram6_right : Option (Grid 12) := box19921_8_gram6_rightRows.map Grid.ofRows
private theorem box19921_8_gram6_right_eq : splitChild? row19921Orientation.signs box19921_8_gram6_run0 0 0 1 11 (102800896153119) true = box19921_8_gram6_right := by decide +kernel

private def box19921_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram6_left.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a263a253b42163b06320321021b642a6a2b360b1b26142312130321042a621b543a561a4b253a25361b2a5b164b1b4a121303210a1b7a1b521b561b0))).map Grid.toRows)
private def box19921_8_gram7_run0 : Option (Grid 12) := box19921_8_gram7_run0Rows.map Grid.ofRows
private theorem box19921_8_gram7_run0_eq : (box19921_8_gram6_left.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a263a253b42163b06320321021b642a6a2b360b1b26142312130321042a621b543a561a4b253a25361b2a5b164b1b4a121303210a1b7a1b521b561b0)) = box19921_8_gram7_run0 := by decide +kernel

private def box19921_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram7_run0.bind (run row19921Orientation.signs 4 0x43212130321043ba))).map Grid.toRows)
private def box19921_8_gram7_run32 : Option (Grid 12) := box19921_8_gram7_run32Rows.map Grid.ofRows
private theorem box19921_8_gram7_run32_eq : (box19921_8_gram7_run0.bind (run row19921Orientation.signs 4 0x43212130321043ba)) = box19921_8_gram7_run32 := by decide +kernel

private theorem box19921_8_gram7_run : box19921_8_gram6_left.bind (run row19921Orientation.signs 36 0x43212130321043ba42a621a4a263a253b42163b06320321021b642a6a2b360b1b26142312130321042a621b543a561a4b253a25361b2a5b164b1b4a121303210a1b7a1b521b561b0) = box19921_8_gram7_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0x43212130321043ba42a621a4a263a253b42163b06320321021b642a6a2b360b1b26142312130321042a621b543a561a4b253a25361b2a5b164b1b4a121303210a1b7a1b521b561b0 box19921_8_gram7_run0_eq (box19921_8_gram7_run32_eq)

def box19921_8_gram7 : Tree 12 := .close 36 0x43212130321043ba42a621a4a263a253b42163b06320321021b642a6a2b360b1b26142312130321042a621b543a561a4b253a25361b2a5b164b1b4a121303210a1b7a1b521b561b0
private theorem box19921_8_gram7_checked : box19921_8_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram7_run (by decide +kernel)

private def box19921_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram6_right.bind (run row19921Orientation.signs 10 0x64b161b263b061b06120a1b7605260b150b1b051))).map Grid.toRows)
private def box19921_8_gram8_run0 : Option (Grid 12) := box19921_8_gram8_run0Rows.map Grid.ofRows
private theorem box19921_8_gram8_run0_eq : (box19921_8_gram6_right.bind (run row19921Orientation.signs 10 0x64b161b263b061b06120a1b7605260b150b1b051)) = box19921_8_gram8_run0 := by decide +kernel

private theorem box19921_8_gram8_run : box19921_8_gram6_right.bind (run row19921Orientation.signs 10 0x64b161b263b061b06120a1b7605260b150b1b051) = box19921_8_gram8_run0 :=
  box19921_8_gram8_run0_eq

private def box19921_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram8_run0 0 0 3 11 (-93244885882154) false).map Grid.toRows)
private def box19921_8_gram8_left : Option (Grid 12) := box19921_8_gram8_leftRows.map Grid.ofRows
private theorem box19921_8_gram8_left_eq : splitChild? row19921Orientation.signs box19921_8_gram8_run0 0 0 3 11 (-93244885882154) false = box19921_8_gram8_left := by decide +kernel

private def box19921_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram8_run0 0 0 3 11 (-93244885882154) true).map Grid.toRows)
private def box19921_8_gram8_right : Option (Grid 12) := box19921_8_gram8_rightRows.map Grid.ofRows
private theorem box19921_8_gram8_right_eq : splitChild? row19921Orientation.signs box19921_8_gram8_run0 0 0 3 11 (-93244885882154) true = box19921_8_gram8_right := by decide +kernel

private def box19921_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram8_left.bind (run row19921Orientation.signs 32 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b48021303210a3b7b3a742a6a1b521b543a561a487b3a5b3a1b381b3b073b253a25361b264b1a3b7b3a761a48073b25361b2847121303210a3b721b587b381b3b253))).map Grid.toRows)
private def box19921_8_gram9_run0 : Option (Grid 12) := box19921_8_gram9_run0Rows.map Grid.ofRows
private theorem box19921_8_gram9_run0_eq : (box19921_8_gram8_left.bind (run row19921Orientation.signs 32 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b48021303210a3b7b3a742a6a1b521b543a561a487b3a5b3a1b381b3b073b253a25361b264b1a3b7b3a761a48073b25361b2847121303210a3b721b587b381b3b253)) = box19921_8_gram9_run0 := by decide +kernel

private def box19921_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram9_run0.bind (run row19921Orientation.signs 32 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b480))).map Grid.toRows)
private def box19921_8_gram9_run32 : Option (Grid 12) := box19921_8_gram9_run32Rows.map Grid.ofRows
private theorem box19921_8_gram9_run32_eq : (box19921_8_gram9_run0.bind (run row19921Orientation.signs 32 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b480)) = box19921_8_gram9_run32 := by decide +kernel

private def box19921_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram9_run32.bind (run row19921Orientation.signs 11 0x724174212130321042a6217472b3a263b253a2537240))).map Grid.toRows)
private def box19921_8_gram9_run64 : Option (Grid 12) := box19921_8_gram9_run64Rows.map Grid.ofRows
private theorem box19921_8_gram9_run64_eq : (box19921_8_gram9_run32.bind (run row19921Orientation.signs 11 0x724174212130321042a6217472b3a263b253a2537240)) = box19921_8_gram9_run64 := by decide +kernel

private theorem box19921_8_gram9_run : box19921_8_gram8_left.bind (run row19921Orientation.signs 75 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b48021303210a3b7b3a742a6a1b521b543a561a487b3a5b3a1b381b3b073b253a25361b264b1a3b7b3a761a48073b25361b2847121303210a3b721b587b381b3b253) = box19921_8_gram9_run64 :=
  run_from_eq row19921Orientation.signs 32 43 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b48021303210a3b7b3a742a6a1b521b543a561a487b3a5b3a1b381b3b073b253a25361b264b1a3b7b3a761a48073b25361b2847121303210a3b721b587b381b3b253 box19921_8_gram9_run0_eq (run_from_eq row19921Orientation.signs 32 11 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b480 box19921_8_gram9_run32_eq (box19921_8_gram9_run64_eq))

def box19921_8_gram9 : Tree 12 := .close 75 0x724174212130321042a6217472b3a263b253a2537240213063203210a3b7b3a742a62174a5b372b3b253a25364b160b1b480724021303210a3b7b3a742a661a4a5b372b3a1b3b0738073a25361b264b184714231b48021303210a3b7b3a742a6a1b521b543a561a487b3a5b3a1b381b3b073b253a25361b264b1a3b7b3a761a48073b25361b2847121303210a3b721b587b381b3b253
private theorem box19921_8_gram9_checked : box19921_8_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram9_run (by decide +kernel)

private def box19921_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram8_right.bind (run row19921Orientation.signs 13 0xb162b2612130321021b661a4b25321303210a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_8_gram10_run0 : Option (Grid 12) := box19921_8_gram10_run0Rows.map Grid.ofRows
private theorem box19921_8_gram10_run0_eq : (box19921_8_gram8_right.bind (run row19921Orientation.signs 13 0xb162b2612130321021b661a4b25321303210a1b521b5a5b3b253)) = box19921_8_gram10_run0 := by decide +kernel

private theorem box19921_8_gram10_run : box19921_8_gram8_right.bind (run row19921Orientation.signs 13 0xb162b2612130321021b661a4b25321303210a1b521b5a5b3b253) = box19921_8_gram10_run0 :=
  box19921_8_gram10_run0_eq

def box19921_8_gram10 : Tree 12 := .close 13 0xb162b2612130321021b661a4b25321303210a1b521b5a5b3b253
private theorem box19921_8_gram10_checked : box19921_8_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram10_run (by decide +kernel)

def box19921_8_gram8 : Tree 12 := .split 10 0x64b161b263b061b06120a1b7605260b150b1b051 3 11 (-93244885882154) box19921_8_gram9 box19921_8_gram10
private theorem box19921_8_gram8_checked : box19921_8_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box19921_8_gram8_run box19921_8_gram8_left_eq box19921_8_gram8_right_eq box19921_8_gram9_checked box19921_8_gram10_checked

def box19921_8_gram6 : Tree 12 := .split 15 0x60b161a464b06152605250b12130321021b5b073a1b770b3b25365b2b051 1 11 (102800896153119) box19921_8_gram7 box19921_8_gram8
private theorem box19921_8_gram6_checked : box19921_8_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_8_gram6_run box19921_8_gram6_left_eq box19921_8_gram6_right_eq box19921_8_gram7_checked box19921_8_gram8_checked

def box19921_8_gram4 : Tree 12 := .split 10 0x63bab3a7a1b5a5b3b073a3b7b3a7a3b7b3a7a3b7 1 11 (91290915902401) box19921_8_gram5 box19921_8_gram6
private theorem box19921_8_gram4_checked : box19921_8_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram4_run box19921_8_gram4_left_eq box19921_8_gram4_right_eq box19921_8_gram5_checked box19921_8_gram6_checked

private def box19921_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram3_right.bind (run row19921Orientation.signs 31 0x21b3b162b132b2612130321021b561a4b253647164b061a476a363b261b260b26152605250212130321063b864a8b3a8a3b7a1b521b5a8b3a5b3b083b253))).map Grid.toRows)
private def box19921_8_gram11_run0 : Option (Grid 12) := box19921_8_gram11_run0Rows.map Grid.ofRows
private theorem box19921_8_gram11_run0_eq : (box19921_8_gram3_right.bind (run row19921Orientation.signs 31 0x21b3b162b132b2612130321021b561a4b253647164b061a476a363b261b260b26152605250212130321063b864a8b3a8a3b7a1b521b5a8b3a5b3b083b253)) = box19921_8_gram11_run0 := by decide +kernel

private theorem box19921_8_gram11_run : box19921_8_gram3_right.bind (run row19921Orientation.signs 31 0x21b3b162b132b2612130321021b561a4b253647164b061a476a363b261b260b26152605250212130321063b864a8b3a8a3b7a1b521b5a8b3a5b3b083b253) = box19921_8_gram11_run0 :=
  box19921_8_gram11_run0_eq

def box19921_8_gram11 : Tree 12 := .close 31 0x21b3b162b132b2612130321021b561a4b253647164b061a476a363b261b260b26152605250212130321063b864a8b3a8a3b7a1b521b5a8b3a5b3b083b253
private theorem box19921_8_gram11_checked : box19921_8_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram11_run (by decide +kernel)

def box19921_8_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-83741766721148) box19921_8_gram4 box19921_8_gram11
private theorem box19921_8_gram3_checked : box19921_8_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_8_gram3_run box19921_8_gram3_left_eq box19921_8_gram3_right_eq box19921_8_gram4_checked box19921_8_gram11_checked

def box19921_8_gram1 : Tree 12 := .split 12 0x21303210215321303210b253215321303210215365b2b451 1 11 (68270955400965) box19921_8_gram2 box19921_8_gram3
private theorem box19921_8_gram1_checked : box19921_8_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram1_run box19921_8_gram1_left_eq box19921_8_gram1_right_eq box19921_8_gram2_checked box19921_8_gram3_checked

private def box19921_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram0_right.bind (run row19921Orientation.signs 12 0x213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box19921_8_gram12_run0 : Option (Grid 12) := box19921_8_gram12_run0Rows.map Grid.ofRows
private theorem box19921_8_gram12_run0_eq : (box19921_8_gram0_right.bind (run row19921Orientation.signs 12 0x213032102153213032102153213032102153213032102153)) = box19921_8_gram12_run0 := by decide +kernel

private theorem box19921_8_gram12_run : box19921_8_gram0_right.bind (run row19921Orientation.signs 12 0x213032102153213032102153213032102153213032102153) = box19921_8_gram12_run0 :=
  box19921_8_gram12_run0_eq

private def box19921_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram12_run0 0 0 1 11 (160350797406711) false).map Grid.toRows)
private def box19921_8_gram12_left : Option (Grid 12) := box19921_8_gram12_leftRows.map Grid.ofRows
private theorem box19921_8_gram12_left_eq : splitChild? row19921Orientation.signs box19921_8_gram12_run0 0 0 1 11 (160350797406711) false = box19921_8_gram12_left := by decide +kernel

private def box19921_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram12_run0 0 0 1 11 (160350797406711) true).map Grid.toRows)
private def box19921_8_gram12_right : Option (Grid 12) := box19921_8_gram12_rightRows.map Grid.ofRows
private theorem box19921_8_gram12_right_eq : splitChild? row19921Orientation.signs box19921_8_gram12_run0 0 0 1 11 (160350797406711) true = box19921_8_gram12_right := by decide +kernel

private theorem box19921_8_gram13_run : box19921_8_gram12_left.bind (run row19921Orientation.signs 0 0x0) = box19921_8_gram12_left :=
  run_from_zero row19921Orientation.signs 0 box19921_8_gram12_left

private def box19921_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram12_left 0 0 3 11 (-83741766721148) false).map Grid.toRows)
private def box19921_8_gram13_left : Option (Grid 12) := box19921_8_gram13_leftRows.map Grid.ofRows
private theorem box19921_8_gram13_left_eq : splitChild? row19921Orientation.signs box19921_8_gram12_left 0 0 3 11 (-83741766721148) false = box19921_8_gram13_left := by decide +kernel

private def box19921_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram12_left 0 0 3 11 (-83741766721148) true).map Grid.toRows)
private def box19921_8_gram13_right : Option (Grid 12) := box19921_8_gram13_rightRows.map Grid.ofRows
private theorem box19921_8_gram13_right_eq : splitChild? row19921Orientation.signs box19921_8_gram12_left 0 0 3 11 (-83741766721148) true = box19921_8_gram13_right := by decide +kernel

private def box19921_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram13_left.bind (run row19921Orientation.signs 4 0xb07365b2b3a7a3b7))).map Grid.toRows)
private def box19921_8_gram14_run0 : Option (Grid 12) := box19921_8_gram14_run0Rows.map Grid.ofRows
private theorem box19921_8_gram14_run0_eq : (box19921_8_gram13_left.bind (run row19921Orientation.signs 4 0xb07365b2b3a7a3b7)) = box19921_8_gram14_run0 := by decide +kernel

private theorem box19921_8_gram14_run : box19921_8_gram13_left.bind (run row19921Orientation.signs 4 0xb07365b2b3a7a3b7) = box19921_8_gram14_run0 :=
  box19921_8_gram14_run0_eq

private def box19921_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram14_run0 0 0 1 11 (137330836905274) false).map Grid.toRows)
private def box19921_8_gram14_left : Option (Grid 12) := box19921_8_gram14_leftRows.map Grid.ofRows
private theorem box19921_8_gram14_left_eq : splitChild? row19921Orientation.signs box19921_8_gram14_run0 0 0 1 11 (137330836905274) false = box19921_8_gram14_left := by decide +kernel

private def box19921_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram14_run0 0 0 1 11 (137330836905274) true).map Grid.toRows)
private def box19921_8_gram14_right : Option (Grid 12) := box19921_8_gram14_rightRows.map Grid.ofRows
private theorem box19921_8_gram14_right_eq : splitChild? row19921Orientation.signs box19921_8_gram14_run0 0 0 1 11 (137330836905274) true = box19921_8_gram14_right := by decide +kernel

private theorem box19921_8_gram15_run : box19921_8_gram14_left.bind (run row19921Orientation.signs 0 0x0) = box19921_8_gram14_left :=
  run_from_zero row19921Orientation.signs 0 box19921_8_gram14_left

private def box19921_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram14_left 0 0 1 11 (125820856654556) false).map Grid.toRows)
private def box19921_8_gram15_left : Option (Grid 12) := box19921_8_gram15_leftRows.map Grid.ofRows
private theorem box19921_8_gram15_left_eq : splitChild? row19921Orientation.signs box19921_8_gram14_left 0 0 1 11 (125820856654556) false = box19921_8_gram15_left := by decide +kernel

private def box19921_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram14_left 0 0 1 11 (125820856654556) true).map Grid.toRows)
private def box19921_8_gram15_right : Option (Grid 12) := box19921_8_gram15_rightRows.map Grid.ofRows
private theorem box19921_8_gram15_right_eq : splitChild? row19921Orientation.signs box19921_8_gram14_left 0 0 1 11 (125820856654556) true = box19921_8_gram15_right := by decide +kernel

private def box19921_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram15_left.bind (run row19921Orientation.signs 2 0x70b3b051))).map Grid.toRows)
private def box19921_8_gram16_run0 : Option (Grid 12) := box19921_8_gram16_run0Rows.map Grid.ofRows
private theorem box19921_8_gram16_run0_eq : (box19921_8_gram15_left.bind (run row19921Orientation.signs 2 0x70b3b051)) = box19921_8_gram16_run0 := by decide +kernel

private theorem box19921_8_gram16_run : box19921_8_gram15_left.bind (run row19921Orientation.signs 2 0x70b3b051) = box19921_8_gram16_run0 :=
  box19921_8_gram16_run0_eq

private def box19921_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram16_run0 0 0 3 11 (-93244885882154) false).map Grid.toRows)
private def box19921_8_gram16_left : Option (Grid 12) := box19921_8_gram16_leftRows.map Grid.ofRows
private theorem box19921_8_gram16_left_eq : splitChild? row19921Orientation.signs box19921_8_gram16_run0 0 0 3 11 (-93244885882154) false = box19921_8_gram16_left := by decide +kernel

private def box19921_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram16_run0 0 0 3 11 (-93244885882154) true).map Grid.toRows)
private def box19921_8_gram16_right : Option (Grid 12) := box19921_8_gram16_rightRows.map Grid.ofRows
private theorem box19921_8_gram16_right_eq : splitChild? row19921Orientation.signs box19921_8_gram16_run0 0 0 3 11 (-93244885882154) true = box19921_8_gram16_right := by decide +kernel

private def box19921_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram16_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_8_gram17_run0 : Option (Grid 12) := box19921_8_gram17_run0Rows.map Grid.ofRows
private theorem box19921_8_gram17_run0_eq : (box19921_8_gram16_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_8_gram17_run0 := by decide +kernel

private theorem box19921_8_gram17_run : box19921_8_gram16_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_8_gram17_run0 :=
  box19921_8_gram17_run0_eq

def box19921_8_gram17 : Tree 12 := .close 1 0xb031
private theorem box19921_8_gram17_checked : box19921_8_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram17_run (by decide +kernel)

private def box19921_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram16_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b16081b26142312130321021b642a661a461b264b0b480618086b9b9a8a1b38073a25360b26152605250b18471a3b7a1b543a5a8b387b3a5b381b370b3b073b253))).map Grid.toRows)
private def box19921_8_gram18_run0 : Option (Grid 12) := box19921_8_gram18_run0Rows.map Grid.ofRows
private theorem box19921_8_gram18_run0_eq : (box19921_8_gram16_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b16081b26142312130321021b642a661a461b264b0b480618086b9b9a8a1b38073a25360b26152605250b18471a3b7a1b543a5a8b387b3a5b381b370b3b073b253)) = box19921_8_gram18_run0 := by decide +kernel

private def box19921_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram18_run0.bind (run row19921Orientation.signs 24 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b1))).map Grid.toRows)
private def box19921_8_gram18_run32 : Option (Grid 12) := box19921_8_gram18_run32Rows.map Grid.ofRows
private theorem box19921_8_gram18_run32_eq : (box19921_8_gram18_run0.bind (run row19921Orientation.signs 24 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b1)) = box19921_8_gram18_run32 := by decide +kernel

private theorem box19921_8_gram18_run : box19921_8_gram16_right.bind (run row19921Orientation.signs 56 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b16081b26142312130321021b642a661a461b264b0b480618086b9b9a8a1b38073a25360b26152605250b18471a3b7a1b543a5a8b387b3a5b381b370b3b073b253) = box19921_8_gram18_run32 :=
  run_from_eq row19921Orientation.signs 32 24 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b16081b26142312130321021b642a661a461b264b0b480618086b9b9a8a1b38073a25360b26152605250b18471a3b7a1b543a5a8b387b3a5b381b370b3b073b253 box19921_8_gram18_run0_eq (box19921_8_gram18_run32_eq)

def box19921_8_gram18 : Tree 12 := .close 56 0x43212130321043ba42a6217472b3a263b421b46072402130b4206320321021b642a6a2b372b3b253a253605265b164b16081b26142312130321021b642a661a461b264b0b480618086b9b9a8a1b38073a25360b26152605250b18471a3b7a1b543a5a8b387b3a5b381b370b3b073b253
private theorem box19921_8_gram18_checked : box19921_8_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram18_run (by decide +kernel)

def box19921_8_gram16 : Tree 12 := .split 2 0x70b3b051 3 11 (-93244885882154) box19921_8_gram17 box19921_8_gram18
private theorem box19921_8_gram16_checked : box19921_8_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram16_run box19921_8_gram16_left_eq box19921_8_gram16_right_eq box19921_8_gram17_checked box19921_8_gram18_checked

private def box19921_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram15_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_8_gram19_run0 : Option (Grid 12) := box19921_8_gram19_run0Rows.map Grid.ofRows
private theorem box19921_8_gram19_run0_eq : (box19921_8_gram15_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_8_gram19_run0 := by decide +kernel

private theorem box19921_8_gram19_run : box19921_8_gram15_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_8_gram19_run0 :=
  box19921_8_gram19_run0_eq

def box19921_8_gram19 : Tree 12 := .close 1 0xb031
private theorem box19921_8_gram19_checked : box19921_8_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram19_run (by decide +kernel)

def box19921_8_gram15 : Tree 12 := .split 0 0x0 1 11 (125820856654556) box19921_8_gram16 box19921_8_gram19
private theorem box19921_8_gram15_checked : box19921_8_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram15_run box19921_8_gram15_left_eq box19921_8_gram15_right_eq box19921_8_gram16_checked box19921_8_gram19_checked

private def box19921_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram14_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_8_gram20_run0 : Option (Grid 12) := box19921_8_gram20_run0Rows.map Grid.ofRows
private theorem box19921_8_gram20_run0_eq : (box19921_8_gram14_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_8_gram20_run0 := by decide +kernel

private theorem box19921_8_gram20_run : box19921_8_gram14_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_8_gram20_run0 :=
  box19921_8_gram20_run0_eq

def box19921_8_gram20 : Tree 12 := .close 1 0xb031
private theorem box19921_8_gram20_checked : box19921_8_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram20_run (by decide +kernel)

def box19921_8_gram14 : Tree 12 := .split 4 0xb07365b2b3a7a3b7 1 11 (137330836905274) box19921_8_gram15 box19921_8_gram20
private theorem box19921_8_gram14_checked : box19921_8_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram14_run box19921_8_gram14_left_eq box19921_8_gram14_right_eq box19921_8_gram15_checked box19921_8_gram20_checked

private def box19921_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram13_right.bind (run row19921Orientation.signs 22 0x603285a3a15365b263b2b3a8a8b7a3b781b587b3a5b385a372a3b253a25386b963b8b3a8a8b7a3b787b3a5b3))).map Grid.toRows)
private def box19921_8_gram21_run0 : Option (Grid 12) := box19921_8_gram21_run0Rows.map Grid.ofRows
private theorem box19921_8_gram21_run0_eq : (box19921_8_gram13_right.bind (run row19921Orientation.signs 22 0x603285a3a15365b263b2b3a8a8b7a3b781b587b3a5b385a372a3b253a25386b963b8b3a8a8b7a3b787b3a5b3)) = box19921_8_gram21_run0 := by decide +kernel

private theorem box19921_8_gram21_run : box19921_8_gram13_right.bind (run row19921Orientation.signs 22 0x603285a3a15365b263b2b3a8a8b7a3b781b587b3a5b385a372a3b253a25386b963b8b3a8a8b7a3b787b3a5b3) = box19921_8_gram21_run0 :=
  box19921_8_gram21_run0_eq

private def box19921_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram21_run0 0 0 1 11 (137330836905274) false).map Grid.toRows)
private def box19921_8_gram21_left : Option (Grid 12) := box19921_8_gram21_leftRows.map Grid.ofRows
private theorem box19921_8_gram21_left_eq : splitChild? row19921Orientation.signs box19921_8_gram21_run0 0 0 1 11 (137330836905274) false = box19921_8_gram21_left := by decide +kernel

private def box19921_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram21_run0 0 0 1 11 (137330836905274) true).map Grid.toRows)
private def box19921_8_gram21_right : Option (Grid 12) := box19921_8_gram21_rightRows.map Grid.ofRows
private theorem box19921_8_gram21_right_eq : splitChild? row19921Orientation.signs box19921_8_gram21_run0 0 0 1 11 (137330836905274) true = box19921_8_gram21_right := by decide +kernel

private def box19921_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram21_left.bind (run row19921Orientation.signs 2 0x70b8b051))).map Grid.toRows)
private def box19921_8_gram22_run0 : Option (Grid 12) := box19921_8_gram22_run0Rows.map Grid.ofRows
private theorem box19921_8_gram22_run0_eq : (box19921_8_gram21_left.bind (run row19921Orientation.signs 2 0x70b8b051)) = box19921_8_gram22_run0 := by decide +kernel

private theorem box19921_8_gram22_run : box19921_8_gram21_left.bind (run row19921Orientation.signs 2 0x70b8b051) = box19921_8_gram22_run0 :=
  box19921_8_gram22_run0_eq

private def box19921_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram22_run0 0 0 3 11 (-69223831545501) false).map Grid.toRows)
private def box19921_8_gram22_left : Option (Grid 12) := box19921_8_gram22_leftRows.map Grid.ofRows
private theorem box19921_8_gram22_left_eq : splitChild? row19921Orientation.signs box19921_8_gram22_run0 0 0 3 11 (-69223831545501) false = box19921_8_gram22_left := by decide +kernel

private def box19921_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram22_run0 0 0 3 11 (-69223831545501) true).map Grid.toRows)
private def box19921_8_gram22_right : Option (Grid 12) := box19921_8_gram22_rightRows.map Grid.ofRows
private theorem box19921_8_gram22_right_eq : splitChild? row19921Orientation.signs box19921_8_gram22_run0 0 0 3 11 (-69223831545501) true = box19921_8_gram22_right := by decide +kernel

private def box19921_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram22_left.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b260816471423161b261802130321086b9b9a842a681b521b543a561a4a8b3a5b376a385a3a173b25363b260b2615264b021303210a3b7a1b521b5a8b387b3a5b370b3b073b253))).map Grid.toRows)
private def box19921_8_gram23_run0 : Option (Grid 12) := box19921_8_gram23_run0Rows.map Grid.ofRows
private theorem box19921_8_gram23_run0_eq : (box19921_8_gram22_left.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b260816471423161b261802130321086b9b9a842a681b521b543a561a4a8b3a5b376a385a3a173b25363b260b2615264b021303210a3b7a1b521b5a8b387b3a5b370b3b073b253)) = box19921_8_gram23_run0 := by decide +kernel

private def box19921_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_run0.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b2608164714231))).map Grid.toRows)
private def box19921_8_gram23_run32 : Option (Grid 12) := box19921_8_gram23_run32Rows.map Grid.ofRows
private theorem box19921_8_gram23_run32_eq : (box19921_8_gram23_run0.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b2608164714231)) = box19921_8_gram23_run32 := by decide +kernel

private def box19921_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_run32.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253))).map Grid.toRows)
private def box19921_8_gram23_run64 : Option (Grid 12) := box19921_8_gram23_run64Rows.map Grid.ofRows
private theorem box19921_8_gram23_run64_eq : (box19921_8_gram23_run32.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253)) = box19921_8_gram23_run64 := by decide +kernel

private def box19921_8_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_run64.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b2))).map Grid.toRows)
private def box19921_8_gram23_run96 : Option (Grid 12) := box19921_8_gram23_run96Rows.map Grid.ofRows
private theorem box19921_8_gram23_run96_eq : (box19921_8_gram23_run64.bind (run row19921Orientation.signs 32 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b2)) = box19921_8_gram23_run96 := by decide +kernel

private def box19921_8_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_run96.bind (run row19921Orientation.signs 17 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3))).map Grid.toRows)
private def box19921_8_gram23_run128 : Option (Grid 12) := box19921_8_gram23_run128Rows.map Grid.ofRows
private theorem box19921_8_gram23_run128_eq : (box19921_8_gram23_run96.bind (run row19921Orientation.signs 17 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3)) = box19921_8_gram23_run128 := by decide +kernel

private theorem box19921_8_gram23_run : box19921_8_gram22_left.bind (run row19921Orientation.signs 145 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b260816471423161b261802130321086b9b9a842a681b521b543a561a4a8b3a5b376a385a3a173b25363b260b2615264b021303210a3b7a1b521b5a8b387b3a5b370b3b073b253) = box19921_8_gram23_run128 :=
  run_from_eq row19921Orientation.signs 32 113 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b260816471423161b261802130321086b9b9a842a681b521b543a561a4a8b3a5b376a385a3a173b25363b260b2615264b021303210a3b7a1b521b5a8b387b3a5b370b3b073b253 box19921_8_gram23_run0_eq (run_from_eq row19921Orientation.signs 32 81 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b2608164714231 box19921_8_gram23_run32_eq (run_from_eq row19921Orientation.signs 32 49 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253 box19921_8_gram23_run64_eq (run_from_eq row19921Orientation.signs 32 17 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b2 box19921_8_gram23_run96_eq (box19921_8_gram23_run128_eq))))

private def box19921_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram23_run128 0 0 1 11 (125820856654556) false).map Grid.toRows)
private def box19921_8_gram23_left : Option (Grid 12) := box19921_8_gram23_leftRows.map Grid.ofRows
private theorem box19921_8_gram23_left_eq : splitChild? row19921Orientation.signs box19921_8_gram23_run128 0 0 1 11 (125820856654556) false = box19921_8_gram23_left := by decide +kernel

private def box19921_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_8_gram23_run128 0 0 1 11 (125820856654556) true).map Grid.toRows)
private def box19921_8_gram23_right : Option (Grid 12) := box19921_8_gram23_rightRows.map Grid.ofRows
private theorem box19921_8_gram23_right_eq : splitChild? row19921Orientation.signs box19921_8_gram23_run128 0 0 1 11 (125820856654556) true = box19921_8_gram23_right := by decide +kernel

private def box19921_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_left.bind (run row19921Orientation.signs 32 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3b253a25363b261b26081647172402130321021b642a661a4a2b376a3b253a25363b261b264b1213063203210a1b7a1b581b5217472b3b25361b2b45121303210))).map Grid.toRows)
private def box19921_8_gram24_run0 : Option (Grid 12) := box19921_8_gram24_run0Rows.map Grid.ofRows
private theorem box19921_8_gram24_run0_eq : (box19921_8_gram23_left.bind (run row19921Orientation.signs 32 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3b253a25363b261b26081647172402130321021b642a661a4a2b376a3b253a25363b261b264b1213063203210a1b7a1b581b5217472b3b25361b2b45121303210)) = box19921_8_gram24_run0 := by decide +kernel

private def box19921_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram24_run0.bind (run row19921Orientation.signs 32 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3))).map Grid.toRows)
private def box19921_8_gram24_run32 : Option (Grid 12) := box19921_8_gram24_run32Rows.map Grid.ofRows
private theorem box19921_8_gram24_run32_eq : (box19921_8_gram24_run0.bind (run row19921Orientation.signs 32 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3)) = box19921_8_gram24_run32 := by decide +kernel

private def box19921_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram24_run32.bind (run row19921Orientation.signs 31 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b4203210))).map Grid.toRows)
private def box19921_8_gram24_run64 : Option (Grid 12) := box19921_8_gram24_run64Rows.map Grid.ofRows
private theorem box19921_8_gram24_run64_eq : (box19921_8_gram24_run32.bind (run row19921Orientation.signs 31 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b4203210)) = box19921_8_gram24_run64 := by decide +kernel

private theorem box19921_8_gram24_run : box19921_8_gram23_left.bind (run row19921Orientation.signs 95 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3b253a25363b261b26081647172402130321021b642a661a4a2b376a3b253a25363b261b264b1213063203210a1b7a1b581b5217472b3b25361b2b45121303210) = box19921_8_gram24_run64 :=
  run_from_eq row19921Orientation.signs 32 63 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3b253a25363b261b26081647172402130321021b642a661a4a2b376a3b253a25363b261b264b1213063203210a1b7a1b581b5217472b3b25361b2b45121303210 box19921_8_gram24_run0_eq (run_from_eq row19921Orientation.signs 32 31 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3 box19921_8_gram24_run32_eq (box19921_8_gram24_run64_eq))

def box19921_8_gram24 : Tree 12 := .close 95 0x7062764270426042743264b172413241423140317421432172402130321074ba43ba42a62174a2b372b3b253a25361b264b1b261b42172402130b420321042a62174a2b372b3b253a25361b26471b26172402130321042a62174a2b372b376a3b253a25363b261b26471b261724021306320321042a62174a2b372b376a3b253a25363b261b26081647172402130321021b642a661a4a2b376a3b253a25363b261b264b1213063203210a1b7a1b581b5217472b3b25361b2b45121303210
private theorem box19921_8_gram24_checked : box19921_8_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box19921_8_gram24_run (by decide +kernel)

private def box19921_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram23_right.bind (run row19921Orientation.signs 32 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b38073b253a25361b25062605265b160816471b961b261502186b02130321021b681b561a4a1b370b376a3b25363b261b260b264b1b471b051b031213063203210))).map Grid.toRows)
private def box19921_8_gram25_run0 : Option (Grid 12) := box19921_8_gram25_run0Rows.map Grid.ofRows
private theorem box19921_8_gram25_run0_eq : (box19921_8_gram23_right.bind (run row19921Orientation.signs 32 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b38073b253a25361b25062605265b160816471b961b261502186b02130321021b681b561a4a1b370b376a3b25363b261b260b264b1b471b051b031213063203210)) = box19921_8_gram25_run0 := by decide +kernel

private def box19921_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram25_run0.bind (run row19921Orientation.signs 29 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b3))).map Grid.toRows)
private def box19921_8_gram25_run32 : Option (Grid 12) := box19921_8_gram25_run32Rows.map Grid.ofRows
private theorem box19921_8_gram25_run32_eq : (box19921_8_gram25_run0.bind (run row19921Orientation.signs 29 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b3)) = box19921_8_gram25_run32 := by decide +kernel

private theorem box19921_8_gram25_run : box19921_8_gram23_right.bind (run row19921Orientation.signs 61 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b38073b253a25361b25062605265b160816471b961b261502186b02130321021b681b561a4a1b370b376a3b25363b261b260b264b1b471b051b031213063203210) = box19921_8_gram25_run32 :=
  run_from_eq row19921Orientation.signs 32 29 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b38073b253a25361b25062605265b160816471b961b261502186b02130321021b681b561a4a1b370b376a3b25363b261b260b264b1b471b051b031213063203210 box19921_8_gram25_run0_eq (box19921_8_gram25_run32_eq)

def box19921_8_gram25 : Tree 12 := .close 61 0x602121306120321021a6a1b461a4a184a2b3a25361b2605265b184b16081b261b621b421502186b0b480b4602130321086b921b642a661a4a2b38073b253a25361b25062605265b160816471b961b261502186b02130321021b681b561a4a1b370b376a3b25363b261b260b264b1b471b051b031213063203210
private theorem box19921_8_gram25_checked : box19921_8_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram25_run (by decide +kernel)

def box19921_8_gram23 : Tree 12 := .split 145 0x42a661a4217472b3b25361b26081647172402130321042a661a42174a2b372b376a3b253a25363b261b2647172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b26081647186b0724021306320321061a4217442a6a2b372b376a3b253a25363b261b260b26081647186b072402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25360816471724021306320321042a661a4a2b372b376a3a25363b260816471423161b261802130321086b9b9a842a681b521b543a561a4a8b3a5b376a385a3a173b25363b260b2615264b021303210a3b7a1b521b5a8b387b3a5b370b3b073b253 1 11 (125820856654556) box19921_8_gram24 box19921_8_gram25
private theorem box19921_8_gram23_checked : box19921_8_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram23_run box19921_8_gram23_left_eq box19921_8_gram23_right_eq box19921_8_gram24_checked box19921_8_gram25_checked

private def box19921_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram22_right.bind (run row19921Orientation.signs 30 0x7631762163212130321021b661a472b3a173b25363b261b2615264b021303210a3b8b4a8b3a8a8b784b7a3b7b387a1b521b5b4a587b3a5b3b083b253))).map Grid.toRows)
private def box19921_8_gram26_run0 : Option (Grid 12) := box19921_8_gram26_run0Rows.map Grid.ofRows
private theorem box19921_8_gram26_run0_eq : (box19921_8_gram22_right.bind (run row19921Orientation.signs 30 0x7631762163212130321021b661a472b3a173b25363b261b2615264b021303210a3b8b4a8b3a8a8b784b7a3b7b387a1b521b5b4a587b3a5b3b083b253)) = box19921_8_gram26_run0 := by decide +kernel

private theorem box19921_8_gram26_run : box19921_8_gram22_right.bind (run row19921Orientation.signs 30 0x7631762163212130321021b661a472b3a173b25363b261b2615264b021303210a3b8b4a8b3a8a8b784b7a3b7b387a1b521b5b4a587b3a5b3b083b253) = box19921_8_gram26_run0 :=
  box19921_8_gram26_run0_eq

def box19921_8_gram26 : Tree 12 := .close 30 0x7631762163212130321021b661a472b3a173b25363b261b2615264b021303210a3b8b4a8b3a8a8b784b7a3b7b387a1b521b5b4a587b3a5b3b083b253
private theorem box19921_8_gram26_checked : box19921_8_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram26_run (by decide +kernel)

def box19921_8_gram22 : Tree 12 := .split 2 0x70b8b051 3 11 (-69223831545501) box19921_8_gram23 box19921_8_gram26
private theorem box19921_8_gram22_checked : box19921_8_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram22_run box19921_8_gram22_left_eq box19921_8_gram22_right_eq box19921_8_gram23_checked box19921_8_gram26_checked

private def box19921_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram21_right.bind (run row19921Orientation.signs 32 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081647121306320321086b921b661a476a3b253a25363b261b263a16081b96186b064b02130321021b661a460b2b08164b06180a1b881b561b360b2b081b471b051))).map Grid.toRows)
private def box19921_8_gram27_run0 : Option (Grid 12) := box19921_8_gram27_run0Rows.map Grid.ofRows
private theorem box19921_8_gram27_run0_eq : (box19921_8_gram21_right.bind (run row19921Orientation.signs 32 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081647121306320321086b921b661a476a3b253a25363b261b263a16081b96186b064b02130321021b661a460b2b08164b06180a1b881b561b360b2b081b471b051)) = box19921_8_gram27_run0 := by decide +kernel

private def box19921_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram27_run0.bind (run row19921Orientation.signs 32 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081))).map Grid.toRows)
private def box19921_8_gram27_run32 : Option (Grid 12) := box19921_8_gram27_run32Rows.map Grid.ofRows
private theorem box19921_8_gram27_run32_eq : (box19921_8_gram27_run0.bind (run row19921Orientation.signs 32 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081)) = box19921_8_gram27_run32 := by decide +kernel

private def box19921_8_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram27_run32.bind (run row19921Orientation.signs 9 0x6021612021b621b561a4b253605265b16471))).map Grid.toRows)
private def box19921_8_gram27_run64 : Option (Grid 12) := box19921_8_gram27_run64Rows.map Grid.ofRows
private theorem box19921_8_gram27_run64_eq : (box19921_8_gram27_run32.bind (run row19921Orientation.signs 9 0x6021612021b621b561a4b253605265b16471)) = box19921_8_gram27_run64 := by decide +kernel

private theorem box19921_8_gram27_run : box19921_8_gram21_right.bind (run row19921Orientation.signs 73 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081647121306320321086b921b661a476a3b253a25363b261b263a16081b96186b064b02130321021b661a460b2b08164b06180a1b881b561b360b2b081b471b051) = box19921_8_gram27_run64 :=
  run_from_eq row19921Orientation.signs 32 41 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081647121306320321086b921b661a476a3b253a25363b261b263a16081b96186b064b02130321021b661a460b2b08164b06180a1b881b561b360b2b081b471b051 box19921_8_gram27_run0_eq (run_from_eq row19921Orientation.signs 32 9 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081 box19921_8_gram27_run32_eq (box19921_8_gram27_run64_eq))

def box19921_8_gram27 : Tree 12 := .close 73 0x6021612021b621b561a4b253605265b16471b261b6215021a1802130321021b621b576a561a461b2a0625062653265b160816471b261a18021306320321021b661a486a376a3b253a25363b261b2a0626081647121306320321086b921b661a476a3b253a25363b261b263a16081b96186b064b02130321021b661a460b2b08164b06180a1b881b561b360b2b081b471b051
private theorem box19921_8_gram27_checked : box19921_8_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram27_run (by decide +kernel)

def box19921_8_gram21 : Tree 12 := .split 22 0x603285a3a15365b263b2b3a8a8b7a3b781b587b3a5b385a372a3b253a25386b963b8b3a8a8b7a3b787b3a5b3 1 11 (137330836905274) box19921_8_gram22 box19921_8_gram27
private theorem box19921_8_gram21_checked : box19921_8_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box19921_8_gram21_run box19921_8_gram21_left_eq box19921_8_gram21_right_eq box19921_8_gram22_checked box19921_8_gram27_checked

def box19921_8_gram13 : Tree 12 := .split 0 0x0 3 11 (-83741766721148) box19921_8_gram14 box19921_8_gram21
private theorem box19921_8_gram13_checked : box19921_8_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box19921_8_gram13_run box19921_8_gram13_left_eq box19921_8_gram13_right_eq box19921_8_gram14_checked box19921_8_gram21_checked

private def box19921_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_8_gram12_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_8_gram28_run0 : Option (Grid 12) := box19921_8_gram28_run0Rows.map Grid.ofRows
private theorem box19921_8_gram28_run0_eq : (box19921_8_gram12_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_8_gram28_run0 := by decide +kernel

private theorem box19921_8_gram28_run : box19921_8_gram12_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_8_gram28_run0 :=
  box19921_8_gram28_run0_eq

def box19921_8_gram28 : Tree 12 := .close 1 0xb031
private theorem box19921_8_gram28_checked : box19921_8_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box19921_8_gram28_run (by decide +kernel)

def box19921_8_gram12 : Tree 12 := .split 12 0x213032102153213032102153213032102153213032102153 1 11 (160350797406711) box19921_8_gram13 box19921_8_gram28
private theorem box19921_8_gram12_checked : box19921_8_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_8_gram12_run box19921_8_gram12_left_eq box19921_8_gram12_right_eq box19921_8_gram13_checked box19921_8_gram28_checked

def box19921_8_gram0 : Tree 12 := .split 17 0xb3a7a3b7b3a7b265a3b7b3a77051502121303210a3b7215321303210b3a821535471 1 11 (114310876403838) box19921_8_gram1 box19921_8_gram12
private theorem box19921_8_gram0_checked : box19921_8_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_8_start = true :=
  Tree.checkToFrom_split_eq box19921_8_gram0_run box19921_8_gram0_left_eq box19921_8_gram0_right_eq box19921_8_gram1_checked box19921_8_gram12_checked

def box19921_8 : CoherenceTree 12 := .box box19921_8_gram0

theorem box19921_8_checked : box19921_8.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19921_8_gram0)
    box19921_8_start_eq box19921_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
