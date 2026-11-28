module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19921_6_start : Option (Grid 12) := box19921_6_startRows.map Grid.ofRows
private theorem box19921_6_start_eq : (some (angleStart row19921Pattern row19921Cuts (206004498580110, 206373934487043))) = box19921_6_start := by decide +kernel

private def box19921_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_start.bind (run row19921Orientation.signs 16 0xb3a7a3b7b3a7b26521537051502121303210a3b7215321303210b3a821535471))).map Grid.toRows)
private def box19921_6_gram0_run0 : Option (Grid 12) := box19921_6_gram0_run0Rows.map Grid.ofRows
private theorem box19921_6_gram0_run0_eq : (box19921_6_start.bind (run row19921Orientation.signs 16 0xb3a7a3b7b3a7b26521537051502121303210a3b7215321303210b3a821535471)) = box19921_6_gram0_run0 := by decide +kernel

private theorem box19921_6_gram0_run : box19921_6_start.bind (run row19921Orientation.signs 16 0xb3a7a3b7b3a7b26521537051502121303210a3b7215321303210b3a821535471) = box19921_6_gram0_run0 :=
  box19921_6_gram0_run0_eq

private def box19921_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram0_run0 0 0 1 11 (113219021286510) false).map Grid.toRows)
private def box19921_6_gram0_left : Option (Grid 12) := box19921_6_gram0_leftRows.map Grid.ofRows
private theorem box19921_6_gram0_left_eq : splitChild? row19921Orientation.signs box19921_6_gram0_run0 0 0 1 11 (113219021286510) false = box19921_6_gram0_left := by decide +kernel

private def box19921_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram0_run0 0 0 1 11 (113219021286510) true).map Grid.toRows)
private def box19921_6_gram0_right : Option (Grid 12) := box19921_6_gram0_rightRows.map Grid.ofRows
private theorem box19921_6_gram0_right_eq : splitChild? row19921Orientation.signs box19921_6_gram0_run0 0 0 1 11 (113219021286510) true = box19921_6_gram0_right := by decide +kernel

private def box19921_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram0_left.bind (run row19921Orientation.signs 13 0x6052502121303210b253215321303210215365b2b45121303210))).map Grid.toRows)
private def box19921_6_gram1_run0 : Option (Grid 12) := box19921_6_gram1_run0Rows.map Grid.ofRows
private theorem box19921_6_gram1_run0_eq : (box19921_6_gram0_left.bind (run row19921Orientation.signs 13 0x6052502121303210b253215321303210215365b2b45121303210)) = box19921_6_gram1_run0 := by decide +kernel

private theorem box19921_6_gram1_run : box19921_6_gram0_left.bind (run row19921Orientation.signs 13 0x6052502121303210b253215321303210215365b2b45121303210) = box19921_6_gram1_run0 :=
  box19921_6_gram1_run0_eq

private def box19921_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram1_run0 0 0 1 11 (66641564686244) false).map Grid.toRows)
private def box19921_6_gram1_left : Option (Grid 12) := box19921_6_gram1_leftRows.map Grid.ofRows
private theorem box19921_6_gram1_left_eq : splitChild? row19921Orientation.signs box19921_6_gram1_run0 0 0 1 11 (66641564686244) false = box19921_6_gram1_left := by decide +kernel

private def box19921_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram1_run0 0 0 1 11 (66641564686244) true).map Grid.toRows)
private def box19921_6_gram1_right : Option (Grid 12) := box19921_6_gram1_rightRows.map Grid.ofRows
private theorem box19921_6_gram1_right_eq : splitChild? row19921Orientation.signs box19921_6_gram1_run0 0 0 1 11 (66641564686244) true = box19921_6_gram1_right := by decide +kernel

private def box19921_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231))).map Grid.toRows)
private def box19921_6_gram2_run0 : Option (Grid 12) := box19921_6_gram2_run0Rows.map Grid.ofRows
private theorem box19921_6_gram2_run0_eq : (box19921_6_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231)) = box19921_6_gram2_run0 := by decide +kernel

private theorem box19921_6_gram2_run : box19921_6_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231) = box19921_6_gram2_run0 :=
  box19921_6_gram2_run0_eq

def box19921_6_gram2 : Tree 12 := .close 4 0x312021b532b1b231
private theorem box19921_6_gram2_checked : box19921_6_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_6_gram2_run (by decide +kernel)

private def box19921_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_6_gram3_run0 : Option (Grid 12) := box19921_6_gram3_run0Rows.map Grid.ofRows
private theorem box19921_6_gram3_run0_eq : (box19921_6_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_6_gram3_run0 := by decide +kernel

private theorem box19921_6_gram3_run : box19921_6_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_6_gram3_run0 :=
  box19921_6_gram3_run0_eq

private def box19921_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram3_run0 0 0 3 11 (-82145859989784) false).map Grid.toRows)
private def box19921_6_gram3_left : Option (Grid 12) := box19921_6_gram3_leftRows.map Grid.ofRows
private theorem box19921_6_gram3_left_eq : splitChild? row19921Orientation.signs box19921_6_gram3_run0 0 0 3 11 (-82145859989784) false = box19921_6_gram3_left := by decide +kernel

private def box19921_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram3_run0 0 0 3 11 (-82145859989784) true).map Grid.toRows)
private def box19921_6_gram3_right : Option (Grid 12) := box19921_6_gram3_rightRows.map Grid.ofRows
private theorem box19921_6_gram3_right_eq : splitChild? row19921Orientation.signs box19921_6_gram3_run0 0 0 3 11 (-82145859989784) true = box19921_6_gram3_right := by decide +kernel

private def box19921_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram3_left.bind (run row19921Orientation.signs 32 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b543a5a5b3b25360b2605260b121303210a3b7b3a721b561a470b3b073b2536152502164b021303210a3b7b3a7a1b521b5a5b3b073b253a3b7b3a765b2a3b7b253))).map Grid.toRows)
private def box19921_6_gram4_run0 : Option (Grid 12) := box19921_6_gram4_run0Rows.map Grid.ofRows
private theorem box19921_6_gram4_run0_eq : (box19921_6_gram3_left.bind (run row19921Orientation.signs 32 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b543a5a5b3b25360b2605260b121303210a3b7b3a721b561a470b3b073b2536152502164b021303210a3b7b3a7a1b521b5a5b3b073b253a3b7b3a765b2a3b7b253)) = box19921_6_gram4_run0 := by decide +kernel

private def box19921_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram4_run0.bind (run row19921Orientation.signs 24 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b5))).map Grid.toRows)
private def box19921_6_gram4_run32 : Option (Grid 12) := box19921_6_gram4_run32Rows.map Grid.ofRows
private theorem box19921_6_gram4_run32_eq : (box19921_6_gram4_run0.bind (run row19921Orientation.signs 24 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b5)) = box19921_6_gram4_run32 := by decide +kernel

private theorem box19921_6_gram4_run : box19921_6_gram3_left.bind (run row19921Orientation.signs 56 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b543a5a5b3b25360b2605260b121303210a3b7b3a721b561a470b3b073b2536152502164b021303210a3b7b3a7a1b521b5a5b3b073b253a3b7b3a765b2a3b7b253) = box19921_6_gram4_run32 :=
  run_from_eq row19921Orientation.signs 32 24 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b543a5a5b3b25360b2605260b121303210a3b7b3a721b561a470b3b073b2536152502164b021303210a3b7b3a7a1b521b5a5b3b073b253a3b7b3a765b2a3b7b253 box19921_6_gram4_run0_eq (box19921_6_gram4_run32_eq)

private def box19921_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram4_run32 0 0 1 11 (89930292986377) false).map Grid.toRows)
private def box19921_6_gram4_left : Option (Grid 12) := box19921_6_gram4_leftRows.map Grid.ofRows
private theorem box19921_6_gram4_left_eq : splitChild? row19921Orientation.signs box19921_6_gram4_run32 0 0 1 11 (89930292986377) false = box19921_6_gram4_left := by decide +kernel

private def box19921_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram4_run32 0 0 1 11 (89930292986377) true).map Grid.toRows)
private def box19921_6_gram4_right : Option (Grid 12) := box19921_6_gram4_rightRows.map Grid.ofRows
private theorem box19921_6_gram4_right_eq : splitChild? row19921Orientation.signs box19921_6_gram4_run32 0 0 1 11 (89930292986377) true = box19921_6_gram4_right := by decide +kernel

private def box19921_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram4_left.bind (run row19921Orientation.signs 5 0x506260b150b1b051b031))).map Grid.toRows)
private def box19921_6_gram5_run0 : Option (Grid 12) := box19921_6_gram5_run0Rows.map Grid.ofRows
private theorem box19921_6_gram5_run0_eq : (box19921_6_gram4_left.bind (run row19921Orientation.signs 5 0x506260b150b1b051b031)) = box19921_6_gram5_run0 := by decide +kernel

private theorem box19921_6_gram5_run : box19921_6_gram4_left.bind (run row19921Orientation.signs 5 0x506260b150b1b051b031) = box19921_6_gram5_run0 :=
  box19921_6_gram5_run0_eq

def box19921_6_gram5 : Tree 12 := .close 5 0x506260b150b1b051b031
private theorem box19921_6_gram5_checked : box19921_6_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_6_gram5_run (by decide +kernel)

private def box19921_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram4_right.bind (run row19921Orientation.signs 32 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320321021b642a661a4a2b372b3b253a25361b264b160b1b26142312130321021b642a661a461b264b121303210a1b721b561a470b3b25361b264b1b05121303210))).map Grid.toRows)
private def box19921_6_gram6_run0 : Option (Grid 12) := box19921_6_gram6_run0Rows.map Grid.ofRows
private theorem box19921_6_gram6_run0_eq : (box19921_6_gram4_right.bind (run row19921Orientation.signs 32 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320321021b642a661a4a2b372b3b253a25361b264b160b1b26142312130321021b642a661a461b264b121303210a1b721b561a470b3b25361b264b1b05121303210)) = box19921_6_gram6_run0 := by decide +kernel

private def box19921_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram6_run0.bind (run row19921Orientation.signs 21 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320))).map Grid.toRows)
private def box19921_6_gram6_run32 : Option (Grid 12) := box19921_6_gram6_run32Rows.map Grid.ofRows
private theorem box19921_6_gram6_run32_eq : (box19921_6_gram6_run0.bind (run row19921Orientation.signs 21 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320)) = box19921_6_gram6_run32 := by decide +kernel

private theorem box19921_6_gram6_run : box19921_6_gram4_right.bind (run row19921Orientation.signs 53 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320321021b642a661a4a2b372b3b253a25361b264b160b1b26142312130321021b642a661a461b264b121303210a1b721b561a470b3b25361b264b1b05121303210) = box19921_6_gram6_run32 :=
  run_from_eq row19921Orientation.signs 32 21 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320321021b642a661a4a2b372b3b253a25361b264b160b1b26142312130321021b642a661a461b264b121303210a1b721b561a470b3b25361b264b1b05121303210 box19921_6_gram6_run0_eq (box19921_6_gram6_run32_eq)

def box19921_6_gram6 : Tree 12 := .close 53 0x43727452743242717241742143212130321042a6217472b3a263b253a25363b264b1b261724021306320321021b642a661a4a2b372b3b253a25361b264b160b1b26142312130321021b642a661a461b264b121303210a1b721b561a470b3b25361b264b1b05121303210
private theorem box19921_6_gram6_checked : box19921_6_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram6_run (by decide +kernel)

def box19921_6_gram4 : Tree 12 := .split 56 0x63a0a1b5a5b3a0b361b260b2a06260b121303210b3a721b561a4b073b253a25364b0213061203210a3b7b3a7a1b521b543a5a5b3b25360b2605260b121303210a3b7b3a721b561a470b3b073b2536152502164b021303210a3b7b3a7a1b521b5a5b3b073b253a3b7b3a765b2a3b7b253 1 11 (89930292986377) box19921_6_gram5 box19921_6_gram6
private theorem box19921_6_gram4_checked : box19921_6_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram4_run box19921_6_gram4_left_eq box19921_6_gram4_right_eq box19921_6_gram5_checked box19921_6_gram6_checked

private def box19921_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram3_right.bind (run row19921Orientation.signs 16 0xb261b231213061a461b26152b13232b164b021303210a1b521b5a5b3b083b253))).map Grid.toRows)
private def box19921_6_gram7_run0 : Option (Grid 12) := box19921_6_gram7_run0Rows.map Grid.ofRows
private theorem box19921_6_gram7_run0_eq : (box19921_6_gram3_right.bind (run row19921Orientation.signs 16 0xb261b231213061a461b26152b13232b164b021303210a1b521b5a5b3b083b253)) = box19921_6_gram7_run0 := by decide +kernel

private theorem box19921_6_gram7_run : box19921_6_gram3_right.bind (run row19921Orientation.signs 16 0xb261b231213061a461b26152b13232b164b021303210a1b521b5a5b3b083b253) = box19921_6_gram7_run0 :=
  box19921_6_gram7_run0_eq

def box19921_6_gram7 : Tree 12 := .close 16 0xb261b231213061a461b26152b13232b164b021303210a1b521b5a5b3b083b253
private theorem box19921_6_gram7_checked : box19921_6_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram7_run (by decide +kernel)

def box19921_6_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-82145859989784) box19921_6_gram4 box19921_6_gram7
private theorem box19921_6_gram3_checked : box19921_6_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_6_gram3_run box19921_6_gram3_left_eq box19921_6_gram3_right_eq box19921_6_gram4_checked box19921_6_gram7_checked

def box19921_6_gram1 : Tree 12 := .split 13 0x6052502121303210b253215321303210215365b2b45121303210 1 11 (66641564686244) box19921_6_gram2 box19921_6_gram3
private theorem box19921_6_gram1_checked : box19921_6_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram1_run box19921_6_gram1_left_eq box19921_6_gram1_right_eq box19921_6_gram2_checked box19921_6_gram3_checked

private def box19921_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram0_right.bind (run row19921Orientation.signs 16 0x6052502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19921_6_gram8_run0 : Option (Grid 12) := box19921_6_gram8_run0Rows.map Grid.ofRows
private theorem box19921_6_gram8_run0_eq : (box19921_6_gram0_right.bind (run row19921Orientation.signs 16 0x6052502121303210215321303210215321303210215321303210215321303210)) = box19921_6_gram8_run0 := by decide +kernel

private theorem box19921_6_gram8_run : box19921_6_gram0_right.bind (run row19921Orientation.signs 16 0x6052502121303210215321303210215321303210215321303210215321303210) = box19921_6_gram8_run0 :=
  box19921_6_gram8_run0_eq

private def box19921_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram8_run0 0 0 1 11 (159796477886776) false).map Grid.toRows)
private def box19921_6_gram8_left : Option (Grid 12) := box19921_6_gram8_leftRows.map Grid.ofRows
private theorem box19921_6_gram8_left_eq : splitChild? row19921Orientation.signs box19921_6_gram8_run0 0 0 1 11 (159796477886776) false = box19921_6_gram8_left := by decide +kernel

private def box19921_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram8_run0 0 0 1 11 (159796477886776) true).map Grid.toRows)
private def box19921_6_gram8_right : Option (Grid 12) := box19921_6_gram8_rightRows.map Grid.ofRows
private theorem box19921_6_gram8_right_eq : splitChild? row19921Orientation.signs box19921_6_gram8_run0 0 0 1 11 (159796477886776) true = box19921_6_gram8_right := by decide +kernel

private def box19921_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram8_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_6_gram9_run0 : Option (Grid 12) := box19921_6_gram9_run0Rows.map Grid.ofRows
private theorem box19921_6_gram9_run0_eq : (box19921_6_gram8_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_6_gram9_run0 := by decide +kernel

private theorem box19921_6_gram9_run : box19921_6_gram8_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_6_gram9_run0 :=
  box19921_6_gram9_run0_eq

private def box19921_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram9_run0 0 0 3 11 (-82145859989784) false).map Grid.toRows)
private def box19921_6_gram9_left : Option (Grid 12) := box19921_6_gram9_leftRows.map Grid.ofRows
private theorem box19921_6_gram9_left_eq : splitChild? row19921Orientation.signs box19921_6_gram9_run0 0 0 3 11 (-82145859989784) false = box19921_6_gram9_left := by decide +kernel

private def box19921_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram9_run0 0 0 3 11 (-82145859989784) true).map Grid.toRows)
private def box19921_6_gram9_right : Option (Grid 12) := box19921_6_gram9_rightRows.map Grid.ofRows
private theorem box19921_6_gram9_right_eq : splitChild? row19921Orientation.signs box19921_6_gram9_run0 0 0 3 11 (-82145859989784) true = box19921_6_gram9_right := by decide +kernel

private def box19921_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram9_left.bind (run row19921Orientation.signs 32 0x60b261528471a5b3a1b385a3b0738073b253a253a15365b2a3b7b3a743a5a8b387b3a5b370b3a3b7b3a7a3b7b3a7b073b253725363baa3b7b3a772a3a3b781b3))).map Grid.toRows)
private def box19921_6_gram10_run0 : Option (Grid 12) := box19921_6_gram10_run0Rows.map Grid.ofRows
private theorem box19921_6_gram10_run0_eq : (box19921_6_gram9_left.bind (run row19921Orientation.signs 32 0x60b261528471a5b3a1b385a3b0738073b253a253a15365b2a3b7b3a743a5a8b387b3a5b370b3a3b7b3a7a3b7b3a7b073b253725363baa3b7b3a772a3a3b781b3)) = box19921_6_gram10_run0 := by decide +kernel

private theorem box19921_6_gram10_run : box19921_6_gram9_left.bind (run row19921Orientation.signs 32 0x60b261528471a5b3a1b385a3b0738073b253a253a15365b2a3b7b3a743a5a8b387b3a5b370b3a3b7b3a7a3b7b3a7b073b253725363baa3b7b3a772a3a3b781b3) = box19921_6_gram10_run0 :=
  box19921_6_gram10_run0_eq

private def box19921_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram10_run0 0 0 1 11 (136507749586643) false).map Grid.toRows)
private def box19921_6_gram10_left : Option (Grid 12) := box19921_6_gram10_leftRows.map Grid.ofRows
private theorem box19921_6_gram10_left_eq : splitChild? row19921Orientation.signs box19921_6_gram10_run0 0 0 1 11 (136507749586643) false = box19921_6_gram10_left := by decide +kernel

private def box19921_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram10_run0 0 0 1 11 (136507749586643) true).map Grid.toRows)
private def box19921_6_gram10_right : Option (Grid 12) := box19921_6_gram10_rightRows.map Grid.ofRows
private theorem box19921_6_gram10_right_eq : splitChild? row19921Orientation.signs box19921_6_gram10_run0 0 0 1 11 (136507749586643) true = box19921_6_gram10_right := by decide +kernel

private def box19921_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram10_left.bind (run row19921Orientation.signs 15 0x618061206081612061a4608164b0b48086b961a4847164b0b48081b5b051))).map Grid.toRows)
private def box19921_6_gram11_run0 : Option (Grid 12) := box19921_6_gram11_run0Rows.map Grid.ofRows
private theorem box19921_6_gram11_run0_eq : (box19921_6_gram10_left.bind (run row19921Orientation.signs 15 0x618061206081612061a4608164b0b48086b961a4847164b0b48081b5b051)) = box19921_6_gram11_run0 := by decide +kernel

private theorem box19921_6_gram11_run : box19921_6_gram10_left.bind (run row19921Orientation.signs 15 0x618061206081612061a4608164b0b48086b961a4847164b0b48081b5b051) = box19921_6_gram11_run0 :=
  box19921_6_gram11_run0_eq

private def box19921_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram11_run0 0 0 1 11 (124863385436576) false).map Grid.toRows)
private def box19921_6_gram11_left : Option (Grid 12) := box19921_6_gram11_leftRows.map Grid.ofRows
private theorem box19921_6_gram11_left_eq : splitChild? row19921Orientation.signs box19921_6_gram11_run0 0 0 1 11 (124863385436576) false = box19921_6_gram11_left := by decide +kernel

private def box19921_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram11_run0 0 0 1 11 (124863385436576) true).map Grid.toRows)
private def box19921_6_gram11_right : Option (Grid 12) := box19921_6_gram11_rightRows.map Grid.ofRows
private theorem box19921_6_gram11_right_eq : splitChild? row19921Orientation.signs box19921_6_gram11_run0 0 0 1 11 (124863385436576) true = box19921_6_gram11_right := by decide +kernel

private def box19921_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram11_left.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b221303210217472b3724042a6a25364b14231b480321042a661a464b18471a1b581b570b361b2b051))).map Grid.toRows)
private def box19921_6_gram12_run0 : Option (Grid 12) := box19921_6_gram12_run0Rows.map Grid.ofRows
private theorem box19921_6_gram12_run0_eq : (box19921_6_gram11_left.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b221303210217472b3724042a6a25364b14231b480321042a661a464b18471a1b581b570b361b2b051)) = box19921_6_gram12_run0 := by decide +kernel

private def box19921_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram12_run0.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a253))).map Grid.toRows)
private def box19921_6_gram12_run32 : Option (Grid 12) := box19921_6_gram12_run32Rows.map Grid.ofRows
private theorem box19921_6_gram12_run32_eq : (box19921_6_gram12_run0.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a253)) = box19921_6_gram12_run32 := by decide +kernel

private def box19921_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram12_run32.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a253))).map Grid.toRows)
private def box19921_6_gram12_run64 : Option (Grid 12) := box19921_6_gram12_run64Rows.map Grid.ofRows
private theorem box19921_6_gram12_run64_eq : (box19921_6_gram12_run32.bind (run row19921Orientation.signs 32 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a253)) = box19921_6_gram12_run64 := by decide +kernel

private def box19921_6_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram12_run64.bind (run row19921Orientation.signs 13 0x86b942a6b98661a4217472b3b253a25364b186b0724021303210))).map Grid.toRows)
private def box19921_6_gram12_run96 : Option (Grid 12) := box19921_6_gram12_run96Rows.map Grid.ofRows
private theorem box19921_6_gram12_run96_eq : (box19921_6_gram12_run64.bind (run row19921Orientation.signs 13 0x86b942a6b98661a4217472b3b253a25364b186b0724021303210)) = box19921_6_gram12_run96 := by decide +kernel

private theorem box19921_6_gram12_run : box19921_6_gram11_left.bind (run row19921Orientation.signs 109 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b221303210217472b3724042a6a25364b14231b480321042a661a464b18471a1b581b570b361b2b051) = box19921_6_gram12_run96 :=
  run_from_eq row19921Orientation.signs 32 77 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b221303210217472b3724042a6a25364b14231b480321042a661a464b18471a1b581b570b361b2b051 box19921_6_gram12_run0_eq (run_from_eq row19921Orientation.signs 32 45 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a253 box19921_6_gram12_run32_eq (run_from_eq row19921Orientation.signs 32 13 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a253 box19921_6_gram12_run64_eq (box19921_6_gram12_run96_eq)))

private def box19921_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram12_run96 0 0 3 11 (-91740181736808) false).map Grid.toRows)
private def box19921_6_gram12_left : Option (Grid 12) := box19921_6_gram12_leftRows.map Grid.ofRows
private theorem box19921_6_gram12_left_eq : splitChild? row19921Orientation.signs box19921_6_gram12_run96 0 0 3 11 (-91740181736808) false = box19921_6_gram12_left := by decide +kernel

private def box19921_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram12_run96 0 0 3 11 (-91740181736808) true).map Grid.toRows)
private def box19921_6_gram12_right : Option (Grid 12) := box19921_6_gram12_rightRows.map Grid.ofRows
private theorem box19921_6_gram12_right_eq : splitChild? row19921Orientation.signs box19921_6_gram12_run96 0 0 3 11 (-91740181736808) true = box19921_6_gram12_right := by decide +kernel

private def box19921_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram12_left.bind (run row19921Orientation.signs 10 0x724142312130321021b642a661a4a1b3a26363b1))).map Grid.toRows)
private def box19921_6_gram13_run0 : Option (Grid 12) := box19921_6_gram13_run0Rows.map Grid.ofRows
private theorem box19921_6_gram13_run0_eq : (box19921_6_gram12_left.bind (run row19921Orientation.signs 10 0x724142312130321021b642a661a4a1b3a26363b1)) = box19921_6_gram13_run0 := by decide +kernel

private theorem box19921_6_gram13_run : box19921_6_gram12_left.bind (run row19921Orientation.signs 10 0x724142312130321021b642a661a4a1b3a26363b1) = box19921_6_gram13_run0 :=
  box19921_6_gram13_run0_eq

def box19921_6_gram13 : Tree 12 := .close 10 0x724142312130321021b642a661a4a1b3a26363b1
private theorem box19921_6_gram13_checked : box19921_6_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box19921_6_gram13_run (by decide +kernel)

private def box19921_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram12_right.bind (run row19921Orientation.signs 32 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3a1b376a3b253a25363b261b264b15471b4802130b42063203210a3b742a6a1b543a561a42174a5b375b3a2b372b3a1b3b073b25361b264b16081724021303210))).map Grid.toRows)
private def box19921_6_gram14_run0 : Option (Grid 12) := box19921_6_gram14_run0Rows.map Grid.ofRows
private theorem box19921_6_gram14_run0_eq : (box19921_6_gram12_right.bind (run row19921Orientation.signs 32 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3a1b376a3b253a25363b261b264b15471b4802130b42063203210a3b742a6a1b543a561a42174a5b375b3a2b372b3a1b3b073b25361b264b16081724021303210)) = box19921_6_gram14_run0 := by decide +kernel

private def box19921_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram14_run0.bind (run row19921Orientation.signs 20 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3))).map Grid.toRows)
private def box19921_6_gram14_run32 : Option (Grid 12) := box19921_6_gram14_run32Rows.map Grid.ofRows
private theorem box19921_6_gram14_run32_eq : (box19921_6_gram14_run0.bind (run row19921Orientation.signs 20 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3)) = box19921_6_gram14_run32 := by decide +kernel

private theorem box19921_6_gram14_run : box19921_6_gram12_right.bind (run row19921Orientation.signs 52 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3a1b376a3b253a25363b261b264b15471b4802130b42063203210a3b742a6a1b543a561a42174a5b375b3a2b372b3a1b3b073b25361b264b16081724021303210) = box19921_6_gram14_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3a1b376a3b253a25363b261b264b15471b4802130b42063203210a3b742a6a1b543a561a42174a5b375b3a2b372b3a1b3b073b25361b264b16081724021303210 box19921_6_gram14_run0_eq (box19921_6_gram14_run32_eq)

def box19921_6_gram14 : Tree 12 := .close 52 0x765276427532653265b163b1534172414231b6217421432172402130321021b642a661a4a2b372b3a1b376a3b253a25363b261b264b15471b4802130b42063203210a3b742a6a1b543a561a42174a5b375b3a2b372b3a1b3b073b25361b264b16081724021303210
private theorem box19921_6_gram14_checked : box19921_6_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram14_run (by decide +kernel)

def box19921_6_gram12 : Tree 12 := .split 109 0x86b942a6b98661a4217472b3b253a25364b186b072402130321086b942a6b98661a4217472b3b253a25361b260b264b186b072402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b264b172402130321042a6217472b3b253a25361b264b172402130321042a661a4217472b3b253a25361b221303210217472b3724042a6a25364b14231b480321042a661a464b18471a1b581b570b361b2b051 3 11 (-91740181736808) box19921_6_gram13 box19921_6_gram14
private theorem box19921_6_gram12_checked : box19921_6_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram12_run box19921_6_gram12_left_eq box19921_6_gram12_right_eq box19921_6_gram13_checked box19921_6_gram14_checked

private def box19921_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram11_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_6_gram15_run0 : Option (Grid 12) := box19921_6_gram15_run0Rows.map Grid.ofRows
private theorem box19921_6_gram15_run0_eq : (box19921_6_gram11_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_6_gram15_run0 := by decide +kernel

private theorem box19921_6_gram15_run : box19921_6_gram11_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_6_gram15_run0 :=
  box19921_6_gram15_run0_eq

def box19921_6_gram15 : Tree 12 := .close 1 0xb031
private theorem box19921_6_gram15_checked : box19921_6_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram15_run (by decide +kernel)

def box19921_6_gram11 : Tree 12 := .split 15 0x618061206081612061a4608164b0b48086b961a4847164b0b48081b5b051 1 11 (124863385436576) box19921_6_gram12 box19921_6_gram15
private theorem box19921_6_gram11_checked : box19921_6_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram11_run box19921_6_gram11_left_eq box19921_6_gram11_right_eq box19921_6_gram12_checked box19921_6_gram15_checked

private def box19921_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram10_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_6_gram16_run0 : Option (Grid 12) := box19921_6_gram16_run0Rows.map Grid.ofRows
private theorem box19921_6_gram16_run0_eq : (box19921_6_gram10_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_6_gram16_run0 := by decide +kernel

private theorem box19921_6_gram16_run : box19921_6_gram10_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_6_gram16_run0 :=
  box19921_6_gram16_run0_eq

def box19921_6_gram16 : Tree 12 := .close 1 0xb031
private theorem box19921_6_gram16_checked : box19921_6_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram16_run (by decide +kernel)

def box19921_6_gram10 : Tree 12 := .split 32 0x60b261528471a5b3a1b385a3b0738073b253a253a15365b2a3b7b3a743a5a8b387b3a5b370b3a3b7b3a7a3b7b3a7b073b253725363baa3b7b3a772a3a3b781b3 1 11 (136507749586643) box19921_6_gram11 box19921_6_gram16
private theorem box19921_6_gram10_checked : box19921_6_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram10_run box19921_6_gram10_left_eq box19921_6_gram10_right_eq box19921_6_gram11_checked box19921_6_gram16_checked

private def box19921_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram9_right.bind (run row19921Orientation.signs 26 0x6152603286b985a3a15365b263b2a3b781b543a5b9a8b3a8a8b787b3a5b385a3b25363b8b3a8a8b7a3b772b587b3a5b3b083b253))).map Grid.toRows)
private def box19921_6_gram17_run0 : Option (Grid 12) := box19921_6_gram17_run0Rows.map Grid.ofRows
private theorem box19921_6_gram17_run0_eq : (box19921_6_gram9_right.bind (run row19921Orientation.signs 26 0x6152603286b985a3a15365b263b2a3b781b543a5b9a8b3a8a8b787b3a5b385a3b25363b8b3a8a8b7a3b772b587b3a5b3b083b253)) = box19921_6_gram17_run0 := by decide +kernel

private theorem box19921_6_gram17_run : box19921_6_gram9_right.bind (run row19921Orientation.signs 26 0x6152603286b985a3a15365b263b2a3b781b543a5b9a8b3a8a8b787b3a5b385a3b25363b8b3a8a8b7a3b772b587b3a5b3b083b253) = box19921_6_gram17_run0 :=
  box19921_6_gram17_run0_eq

private def box19921_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram17_run0 0 0 1 11 (136507749586643) false).map Grid.toRows)
private def box19921_6_gram17_left : Option (Grid 12) := box19921_6_gram17_leftRows.map Grid.ofRows
private theorem box19921_6_gram17_left_eq : splitChild? row19921Orientation.signs box19921_6_gram17_run0 0 0 1 11 (136507749586643) false = box19921_6_gram17_left := by decide +kernel

private def box19921_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram17_run0 0 0 1 11 (136507749586643) true).map Grid.toRows)
private def box19921_6_gram17_right : Option (Grid 12) := box19921_6_gram17_rightRows.map Grid.ofRows
private theorem box19921_6_gram17_right_eq : splitChild? row19921Orientation.signs box19921_6_gram17_run0 0 0 1 11 (136507749586643) true = box19921_6_gram17_right := by decide +kernel

private def box19921_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram17_left.bind (run row19921Orientation.signs 13 0x423142a661a476a3a253725361b264b06180a1b8a1b581b5b051))).map Grid.toRows)
private def box19921_6_gram18_run0 : Option (Grid 12) := box19921_6_gram18_run0Rows.map Grid.ofRows
private theorem box19921_6_gram18_run0_eq : (box19921_6_gram17_left.bind (run row19921Orientation.signs 13 0x423142a661a476a3a253725361b264b06180a1b8a1b581b5b051)) = box19921_6_gram18_run0 := by decide +kernel

private theorem box19921_6_gram18_run : box19921_6_gram17_left.bind (run row19921Orientation.signs 13 0x423142a661a476a3a253725361b264b06180a1b8a1b581b5b051) = box19921_6_gram18_run0 :=
  box19921_6_gram18_run0_eq

private def box19921_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram18_run0 0 0 3 11 (-67451929144790) false).map Grid.toRows)
private def box19921_6_gram18_left : Option (Grid 12) := box19921_6_gram18_leftRows.map Grid.ofRows
private theorem box19921_6_gram18_left_eq : splitChild? row19921Orientation.signs box19921_6_gram18_run0 0 0 3 11 (-67451929144790) false = box19921_6_gram18_left := by decide +kernel

private def box19921_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_6_gram18_run0 0 0 3 11 (-67451929144790) true).map Grid.toRows)
private def box19921_6_gram18_right : Option (Grid 12) := box19921_6_gram18_rightRows.map Grid.ofRows
private theorem box19921_6_gram18_right_eq : splitChild? row19921Orientation.signs box19921_6_gram18_run0 0 0 3 11 (-67451929144790) true = box19921_6_gram18_right := by decide +kernel

private def box19921_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram18_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3a25363b261b2647172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b2724021303210a3b742a6a1b521b5a5b3a2b370b3b073b2536471))).map Grid.toRows)
private def box19921_6_gram19_run0 : Option (Grid 12) := box19921_6_gram19_run0Rows.map Grid.ofRows
private theorem box19921_6_gram19_run0_eq : (box19921_6_gram18_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3a25363b261b2647172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b2724021303210a3b742a6a1b521b5a5b3a2b370b3b073b2536471)) = box19921_6_gram19_run0 := by decide +kernel

private def box19921_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram19_run0.bind (run row19921Orientation.signs 29 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3))).map Grid.toRows)
private def box19921_6_gram19_run32 : Option (Grid 12) := box19921_6_gram19_run32Rows.map Grid.ofRows
private theorem box19921_6_gram19_run32_eq : (box19921_6_gram19_run0.bind (run row19921Orientation.signs 29 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3)) = box19921_6_gram19_run32 := by decide +kernel

private theorem box19921_6_gram19_run : box19921_6_gram18_left.bind (run row19921Orientation.signs 61 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3a25363b261b2647172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b2724021303210a3b742a6a1b521b5a5b3a2b370b3b073b2536471) = box19921_6_gram19_run32 :=
  run_from_eq row19921Orientation.signs 32 29 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3a25363b261b2647172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b2724021303210a3b742a6a1b521b5a5b3a2b370b3b073b2536471 box19921_6_gram19_run0_eq (box19921_6_gram19_run32_eq)

def box19921_6_gram19 : Tree 12 := .close 61 0x743272413241423143212130321043ba42a62174a2b372b3b253a253714264714231b421742172402130b420321042a661a42174a2b372b376a3a25363b261b2647172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b2724021303210a3b742a6a1b521b5a5b3a2b370b3b073b2536471
private theorem box19921_6_gram19_checked : box19921_6_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box19921_6_gram19_run (by decide +kernel)

private def box19921_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram18_right.bind (run row19921Orientation.signs 23 0x43212130321021b642a643a561a4a5b3a2b3a173b253a25321303210a3b8b3a8a8b7a1b521b587b3a5b3b2536471))).map Grid.toRows)
private def box19921_6_gram20_run0 : Option (Grid 12) := box19921_6_gram20_run0Rows.map Grid.ofRows
private theorem box19921_6_gram20_run0_eq : (box19921_6_gram18_right.bind (run row19921Orientation.signs 23 0x43212130321021b642a643a561a4a5b3a2b3a173b253a25321303210a3b8b3a8a8b7a1b521b587b3a5b3b2536471)) = box19921_6_gram20_run0 := by decide +kernel

private theorem box19921_6_gram20_run : box19921_6_gram18_right.bind (run row19921Orientation.signs 23 0x43212130321021b642a643a561a4a5b3a2b3a173b253a25321303210a3b8b3a8a8b7a1b521b587b3a5b3b2536471) = box19921_6_gram20_run0 :=
  box19921_6_gram20_run0_eq

def box19921_6_gram20 : Tree 12 := .close 23 0x43212130321021b642a643a561a4a5b3a2b3a173b253a25321303210a3b8b3a8a8b7a1b521b587b3a5b3b2536471
private theorem box19921_6_gram20_checked : box19921_6_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram20_run (by decide +kernel)

def box19921_6_gram18 : Tree 12 := .split 13 0x423142a661a476a3a253725361b264b06180a1b8a1b581b5b051 3 11 (-67451929144790) box19921_6_gram19 box19921_6_gram20
private theorem box19921_6_gram18_checked : box19921_6_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram18_run box19921_6_gram18_left_eq box19921_6_gram18_right_eq box19921_6_gram19_checked box19921_6_gram20_checked

private def box19921_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram17_right.bind (run row19921Orientation.signs 23 0x502121b621b5506265b16081b261b6212130321086b921b6b98661a461b286b064b06180a1b881b560b2b081b051))).map Grid.toRows)
private def box19921_6_gram21_run0 : Option (Grid 12) := box19921_6_gram21_run0Rows.map Grid.ofRows
private theorem box19921_6_gram21_run0_eq : (box19921_6_gram17_right.bind (run row19921Orientation.signs 23 0x502121b621b5506265b16081b261b6212130321086b921b6b98661a461b286b064b06180a1b881b560b2b081b051)) = box19921_6_gram21_run0 := by decide +kernel

private theorem box19921_6_gram21_run : box19921_6_gram17_right.bind (run row19921Orientation.signs 23 0x502121b621b5506265b16081b261b6212130321086b921b6b98661a461b286b064b06180a1b881b560b2b081b051) = box19921_6_gram21_run0 :=
  box19921_6_gram21_run0_eq

def box19921_6_gram21 : Tree 12 := .close 23 0x502121b621b5506265b16081b261b6212130321086b921b6b98661a461b286b064b06180a1b881b560b2b081b051
private theorem box19921_6_gram21_checked : box19921_6_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram21_run (by decide +kernel)

def box19921_6_gram17 : Tree 12 := .split 26 0x6152603286b985a3a15365b263b2a3b781b543a5b9a8b3a8a8b787b3a5b385a3b25363b8b3a8a8b7a3b772b587b3a5b3b083b253 1 11 (136507749586643) box19921_6_gram18 box19921_6_gram21
private theorem box19921_6_gram17_checked : box19921_6_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box19921_6_gram17_run box19921_6_gram17_left_eq box19921_6_gram17_right_eq box19921_6_gram18_checked box19921_6_gram21_checked

def box19921_6_gram9 : Tree 12 := .split 1 0xb051 3 11 (-82145859989784) box19921_6_gram10 box19921_6_gram17
private theorem box19921_6_gram9_checked : box19921_6_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box19921_6_gram9_run box19921_6_gram9_left_eq box19921_6_gram9_right_eq box19921_6_gram10_checked box19921_6_gram17_checked

private def box19921_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_6_gram8_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_6_gram22_run0 : Option (Grid 12) := box19921_6_gram22_run0Rows.map Grid.ofRows
private theorem box19921_6_gram22_run0_eq : (box19921_6_gram8_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_6_gram22_run0 := by decide +kernel

private theorem box19921_6_gram22_run : box19921_6_gram8_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_6_gram22_run0 :=
  box19921_6_gram22_run0_eq

def box19921_6_gram22 : Tree 12 := .close 1 0xb031
private theorem box19921_6_gram22_checked : box19921_6_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box19921_6_gram22_run (by decide +kernel)

def box19921_6_gram8 : Tree 12 := .split 16 0x6052502121303210215321303210215321303210215321303210215321303210 1 11 (159796477886776) box19921_6_gram9 box19921_6_gram22
private theorem box19921_6_gram8_checked : box19921_6_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_6_gram8_run box19921_6_gram8_left_eq box19921_6_gram8_right_eq box19921_6_gram9_checked box19921_6_gram22_checked

def box19921_6_gram0 : Tree 12 := .split 16 0xb3a7a3b7b3a7b26521537051502121303210a3b7215321303210b3a821535471 1 11 (113219021286510) box19921_6_gram1 box19921_6_gram8
private theorem box19921_6_gram0_checked : box19921_6_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_6_start = true :=
  Tree.checkToFrom_split_eq box19921_6_gram0_run box19921_6_gram0_left_eq box19921_6_gram0_right_eq box19921_6_gram1_checked box19921_6_gram8_checked

def box19921_6 : CoherenceTree 12 := .box box19921_6_gram0

theorem box19921_6_checked : box19921_6.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19921_6_gram0)
    box19921_6_start_eq box19921_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
