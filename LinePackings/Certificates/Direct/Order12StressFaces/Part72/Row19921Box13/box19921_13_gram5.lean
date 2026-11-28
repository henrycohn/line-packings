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
private def box19921_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram4_left.bind (run row19921Orientation.signs 27 0x61a464b02130321021b5b073b2536152605250212130321021b570a3b25365b2b2512130321021b5a0b3b253a051a1b7a1b5b451b051))).map Grid.toRows)
private def box19921_13_gram5_run0 : Option (Grid 12) := box19921_13_gram5_run0Rows.map Grid.ofRows
private theorem box19921_13_gram5_run0_eq : (box19921_13_gram4_left.bind (run row19921Orientation.signs 27 0x61a464b02130321021b5b073b2536152605250212130321021b570a3b25365b2b2512130321021b5a0b3b253a051a1b7a1b5b451b051)) = box19921_13_gram5_run0 := by decide +kernel

private theorem box19921_13_gram5_run : box19921_13_gram4_left.bind (run row19921Orientation.signs 27 0x61a464b02130321021b5b073b2536152605250212130321021b570a3b25365b2b2512130321021b5a0b3b253a051a1b7a1b5b451b051) = box19921_13_gram5_run0 :=
  box19921_13_gram5_run0_eq

private def box19921_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram5_run0 0 0 1 11 (82387224324215) false).map Grid.toRows)
private def box19921_13_gram5_left : Option (Grid 12) := box19921_13_gram5_leftRows.map Grid.ofRows
private theorem box19921_13_gram5_left_eq : splitChild? row19921Orientation.signs box19921_13_gram5_run0 0 0 1 11 (82387224324215) false = box19921_13_gram5_left := by decide +kernel

private def box19921_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram5_run0 0 0 1 11 (82387224324215) true).map Grid.toRows)
private def box19921_13_gram5_right : Option (Grid 12) := box19921_13_gram5_rightRows.map Grid.ofRows
private theorem box19921_13_gram5_right_eq : splitChild? row19921Orientation.signs box19921_13_gram5_run0 0 0 1 11 (82387224324215) true = box19921_13_gram5_right := by decide +kernel

private def box19921_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram5_left.bind (run row19921Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19921_13_gram6_run0 : Option (Grid 12) := box19921_13_gram6_run0Rows.map Grid.ofRows
private theorem box19921_13_gram6_run0_eq : (box19921_13_gram5_left.bind (run row19921Orientation.signs 4 0x105353b150b1b031)) = box19921_13_gram6_run0 := by decide +kernel

private theorem box19921_13_gram6_run : box19921_13_gram5_left.bind (run row19921Orientation.signs 4 0x105353b150b1b031) = box19921_13_gram6_run0 :=
  box19921_13_gram6_run0_eq

def box19921_13_gram6 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19921_13_gram6_checked : box19921_13_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram6_run (by decide +kernel)

private def box19921_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram5_right.bind (run row19921Orientation.signs 21 0x6152653263b063a7605276b160b150b161a4b07364b161a470a361526532b4a1a1b763a7a0b376b1b051))).map Grid.toRows)
private def box19921_13_gram7_run0 : Option (Grid 12) := box19921_13_gram7_run0Rows.map Grid.ofRows
private theorem box19921_13_gram7_run0_eq : (box19921_13_gram5_right.bind (run row19921Orientation.signs 21 0x6152653263b063a7605276b160b150b161a4b07364b161a470a361526532b4a1a1b763a7a0b376b1b051)) = box19921_13_gram7_run0 := by decide +kernel

private theorem box19921_13_gram7_run : box19921_13_gram5_right.bind (run row19921Orientation.signs 21 0x6152653263b063a7605276b160b150b161a4b07364b161a470a361526532b4a1a1b763a7a0b376b1b051) = box19921_13_gram7_run0 :=
  box19921_13_gram7_run0_eq

private def box19921_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram7_run0 0 0 3 11 (-97038818072758) false).map Grid.toRows)
private def box19921_13_gram7_left : Option (Grid 12) := box19921_13_gram7_leftRows.map Grid.ofRows
private theorem box19921_13_gram7_left_eq : splitChild? row19921Orientation.signs box19921_13_gram7_run0 0 0 3 11 (-97038818072758) false = box19921_13_gram7_left := by decide +kernel

private def box19921_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram7_run0 0 0 3 11 (-97038818072758) true).map Grid.toRows)
private def box19921_13_gram7_right : Option (Grid 12) := box19921_13_gram7_rightRows.map Grid.ofRows
private theorem box19921_13_gram7_right_eq : splitChild? row19921Orientation.signs box19921_13_gram7_run0 0 0 3 11 (-97038818072758) true = box19921_13_gram7_right := by decide +kernel

private def box19921_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram7_left.bind (run row19921Orientation.signs 32 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7b3a742a6a1b521b561a4a5b371b3a263b253a25321303210a3b7b3a763a721b5b253605276b164b150b1b4a121303210a3b7a1b521b561a4a5b3b073b25364b1))).map Grid.toRows)
private def box19921_13_gram8_run0 : Option (Grid 12) := box19921_13_gram8_run0Rows.map Grid.ofRows
private theorem box19921_13_gram8_run0_eq : (box19921_13_gram7_left.bind (run row19921Orientation.signs 32 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7b3a742a6a1b521b561a4a5b371b3a263b253a25321303210a3b7b3a763a721b5b253605276b164b150b1b4a121303210a3b7a1b521b561a4a5b3b073b25364b1)) = box19921_13_gram8_run0 := by decide +kernel

private def box19921_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram8_run0.bind (run row19921Orientation.signs 18 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7))).map Grid.toRows)
private def box19921_13_gram8_run32 : Option (Grid 12) := box19921_13_gram8_run32Rows.map Grid.ofRows
private theorem box19921_13_gram8_run32_eq : (box19921_13_gram8_run0.bind (run row19921Orientation.signs 18 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7)) = box19921_13_gram8_run32 := by decide +kernel

private theorem box19921_13_gram8_run : box19921_13_gram7_left.bind (run row19921Orientation.signs 50 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7b3a742a6a1b521b561a4a5b371b3a263b253a25321303210a3b7b3a763a721b5b253605276b164b150b1b4a121303210a3b7a1b521b561a4a5b3b073b25364b1) = box19921_13_gram8_run32 :=
  run_from_eq row19921Orientation.signs 32 18 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7b3a742a6a1b521b561a4a5b371b3a263b253a25321303210a3b7b3a763a721b5b253605276b164b150b1b4a121303210a3b7a1b521b561a4a5b3b073b25364b1 box19921_13_gram8_run0_eq (box19921_13_gram8_run32_eq)

def box19921_13_gram8 : Tree 12 := .close 50 0xa2412130321042a6a1b521a4a5b3a1b3a263a25342b1b4a163a163b021303210a3b7a1b7b3a742a6a1b521b561a4a5b371b3a263b253a25321303210a3b7b3a763a721b5b253605276b164b150b1b4a121303210a3b7a1b521b561a4a5b3b073b25364b1
private theorem box19921_13_gram8_checked : box19921_13_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram8_run (by decide +kernel)

private def box19921_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram7_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_13_gram9_run0 : Option (Grid 12) := box19921_13_gram9_run0Rows.map Grid.ofRows
private theorem box19921_13_gram9_run0_eq : (box19921_13_gram7_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_13_gram9_run0 := by decide +kernel

private theorem box19921_13_gram9_run : box19921_13_gram7_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_13_gram9_run0 :=
  box19921_13_gram9_run0_eq

def box19921_13_gram9 : Tree 12 := .close 1 0xb031
private theorem box19921_13_gram9_checked : box19921_13_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram9_run (by decide +kernel)

def box19921_13_gram7 : Tree 12 := .split 21 0x6152653263b063a7605276b160b150b161a4b07364b161a470a361526532b4a1a1b763a7a0b376b1b051 3 11 (-97038818072758) box19921_13_gram8 box19921_13_gram9
private theorem box19921_13_gram7_checked : box19921_13_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram7_run box19921_13_gram7_left_eq box19921_13_gram7_right_eq box19921_13_gram8_checked box19921_13_gram9_checked

def box19921_13_gram5 : Tree 12 := .split 27 0x61a464b02130321021b5b073b2536152605250212130321021b570a3b25365b2b2512130321021b5a0b3b253a051a1b7a1b5b451b051 1 11 (82387224324215) box19921_13_gram6 box19921_13_gram7
theorem box19921_13_gram5_checked : box19921_13_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram5_run box19921_13_gram5_left_eq box19921_13_gram5_right_eq box19921_13_gram6_checked box19921_13_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
