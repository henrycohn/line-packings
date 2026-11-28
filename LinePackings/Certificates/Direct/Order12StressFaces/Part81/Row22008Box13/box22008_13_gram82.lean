module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram50_right.bind (run row22008Orientation.signs 20 0x213032102153a5b1b7813210a1b781b72153b78121303210a1b881b72153a7b1b781537171b871b5))).map Grid.toRows)
private def box22008_13_gram82_run0 : Option (Grid 12) := box22008_13_gram82_run0Rows.map Grid.ofRows
private theorem box22008_13_gram82_run0_eq : (box22008_13_gram50_right.bind (run row22008Orientation.signs 20 0x213032102153a5b1b7813210a1b781b72153b78121303210a1b881b72153a7b1b781537171b871b5)) = box22008_13_gram82_run0 := by decide +kernel

private theorem box22008_13_gram82_run : box22008_13_gram50_right.bind (run row22008Orientation.signs 20 0x213032102153a5b1b7813210a1b781b72153b78121303210a1b881b72153a7b1b781537171b871b5) = box22008_13_gram82_run0 :=
  box22008_13_gram82_run0_eq

private def box22008_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram82_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box22008_13_gram82_left : Option (Grid 12) := box22008_13_gram82_leftRows.map Grid.ofRows
private theorem box22008_13_gram82_left_eq : splitChild? row22008Orientation.signs box22008_13_gram82_run0 0 0 3 11 (-117705448095290) false = box22008_13_gram82_left := by decide +kernel

private def box22008_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram82_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box22008_13_gram82_right : Option (Grid 12) := box22008_13_gram82_rightRows.map Grid.ofRows
private theorem box22008_13_gram82_right_eq : splitChild? row22008Orientation.signs box22008_13_gram82_run0 0 0 3 11 (-117705448095290) true = box22008_13_gram82_right := by decide +kernel

private def box22008_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram82_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram83_run0 : Option (Grid 12) := box22008_13_gram83_run0Rows.map Grid.ofRows
private theorem box22008_13_gram83_run0_eq : (box22008_13_gram82_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram83_run0 := by decide +kernel

private theorem box22008_13_gram83_run : box22008_13_gram82_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram83_run0 :=
  box22008_13_gram83_run0_eq

def box22008_13_gram83 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram83_checked : box22008_13_gram83.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram83_run (by decide +kernel)

private def box22008_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram82_right.bind (run row22008Orientation.signs 32 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b5b273a273a2532153a532321021b5b273a273a2532153321021b5a5b3b273a27321535371321073b9a3b873b8215321303210))).map Grid.toRows)
private def box22008_13_gram84_run0 : Option (Grid 12) := box22008_13_gram84_run0Rows.map Grid.ofRows
private theorem box22008_13_gram84_run0_eq : (box22008_13_gram82_right.bind (run row22008Orientation.signs 32 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b5b273a273a2532153a532321021b5b273a273a2532153321021b5a5b3b273a27321535371321073b9a3b873b8215321303210)) = box22008_13_gram84_run0 := by decide +kernel

private def box22008_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram84_run0.bind (run row22008Orientation.signs 32 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4))).map Grid.toRows)
private def box22008_13_gram84_run32 : Option (Grid 12) := box22008_13_gram84_run32Rows.map Grid.ofRows
private theorem box22008_13_gram84_run32_eq : (box22008_13_gram84_run0.bind (run row22008Orientation.signs 32 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4)) = box22008_13_gram84_run32 := by decide +kernel

private def box22008_13_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram84_run32.bind (run row22008Orientation.signs 27 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4))).map Grid.toRows)
private def box22008_13_gram84_run64 : Option (Grid 12) := box22008_13_gram84_run64Rows.map Grid.ofRows
private theorem box22008_13_gram84_run64_eq : (box22008_13_gram84_run32.bind (run row22008Orientation.signs 27 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4)) = box22008_13_gram84_run64 := by decide +kernel

private theorem box22008_13_gram84_run : box22008_13_gram82_right.bind (run row22008Orientation.signs 91 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b5b273a273a2532153a532321021b5b273a273a2532153321021b5a5b3b273a27321535371321073b9a3b873b8215321303210) = box22008_13_gram84_run64 :=
  run_from_eq row22008Orientation.signs 32 59 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b5b273a273a2532153a532321021b5b273a273a2532153321021b5a5b3b273a27321535371321073b9a3b873b8215321303210 box22008_13_gram84_run0_eq (run_from_eq row22008Orientation.signs 32 27 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4 box22008_13_gram84_run32_eq (box22008_13_gram84_run64_eq))

private def box22008_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram84_run64 0 0 1 11 (101402139132052) false).map Grid.toRows)
private def box22008_13_gram84_left : Option (Grid 12) := box22008_13_gram84_leftRows.map Grid.ofRows
private theorem box22008_13_gram84_left_eq : splitChild? row22008Orientation.signs box22008_13_gram84_run64 0 0 1 11 (101402139132052) false = box22008_13_gram84_left := by decide +kernel

private def box22008_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram84_run64 0 0 1 11 (101402139132052) true).map Grid.toRows)
private def box22008_13_gram84_right : Option (Grid 12) := box22008_13_gram84_rightRows.map Grid.ofRows
private theorem box22008_13_gram84_right_eq : splitChild? row22008Orientation.signs box22008_13_gram84_run64 0 0 1 11 (101402139132052) true = box22008_13_gram84_right := by decide +kernel

private def box22008_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram84_left.bind (run row22008Orientation.signs 32 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b521b521a4b273a273a25343a2a532321073b9a1b521b521a4a5b3b273a273a253a532b7815371321073b981b7a1b521b521a4b273a273a253a53275b1b7813210))).map Grid.toRows)
private def box22008_13_gram85_run0 : Option (Grid 12) := box22008_13_gram85_run0Rows.map Grid.ofRows
private theorem box22008_13_gram85_run0_eq : (box22008_13_gram84_left.bind (run row22008Orientation.signs 32 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b521b521a4b273a273a25343a2a532321073b9a1b521b521a4a5b3b273a273a253a532b7815371321073b981b7a1b521b521a4b273a273a253a53275b1b7813210)) = box22008_13_gram85_run0 := by decide +kernel

private def box22008_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram85_run0.bind (run row22008Orientation.signs 17 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b5))).map Grid.toRows)
private def box22008_13_gram85_run32 : Option (Grid 12) := box22008_13_gram85_run32Rows.map Grid.ofRows
private theorem box22008_13_gram85_run32_eq : (box22008_13_gram85_run0.bind (run row22008Orientation.signs 17 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b5)) = box22008_13_gram85_run32 := by decide +kernel

private theorem box22008_13_gram85_run : box22008_13_gram84_left.bind (run row22008Orientation.signs 49 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b521b521a4b273a273a25343a2a532321073b9a1b521b521a4a5b3b273a273a253a532b7815371321073b981b7a1b521b521a4b273a273a253a53275b1b7813210) = box22008_13_gram85_run32 :=
  run_from_eq row22008Orientation.signs 32 17 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b521b521a4b273a273a25343a2a532321073b9a1b521b521a4a5b3b273a273a253a532b7815371321073b981b7a1b521b521a4b273a273a253a53275b1b7813210 box22008_13_gram85_run0_eq (box22008_13_gram85_run32_eq)

def box22008_13_gram85 : Tree 12 := .close 49 0x43a2437274627432a24142313210a1b521b521a4b2a3a24343a2a53243213210a1b521b521a4b273a273a25343a2a532321073b9a1b521b521a4a5b3b273a273a253a532b7815371321073b981b7a1b521b521a4b273a273a253a53275b1b7813210
private theorem box22008_13_gram85_checked : box22008_13_gram85.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram85_run (by decide +kernel)

private def box22008_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram84_right.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram86_run0 : Option (Grid 12) := box22008_13_gram86_run0Rows.map Grid.ofRows
private theorem box22008_13_gram86_run0_eq : (box22008_13_gram84_right.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram86_run0 := by decide +kernel

private theorem box22008_13_gram86_run : box22008_13_gram84_right.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram86_run0 :=
  box22008_13_gram86_run0_eq

def box22008_13_gram86 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram86_checked : box22008_13_gram86.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram86_run (by decide +kernel)

def box22008_13_gram84 : Tree 12 := .split 91 0xa1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b521a4b273a273a253a5323210a1b521b5b273a273a2532153a532321021b5b273a273a2532153321021b5a5b3b273a27321535371321073b9a3b873b8215321303210 1 11 (101402139132052) box22008_13_gram85 box22008_13_gram86
private theorem box22008_13_gram84_checked : box22008_13_gram84.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram84_run box22008_13_gram84_left_eq box22008_13_gram84_right_eq box22008_13_gram85_checked box22008_13_gram86_checked

def box22008_13_gram82 : Tree 12 := .split 20 0x213032102153a5b1b7813210a1b781b72153b78121303210a1b881b72153a7b1b781537171b871b5 3 11 (-117705448095290) box22008_13_gram83 box22008_13_gram84
theorem box22008_13_gram82_checked : box22008_13_gram82.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram82_run box22008_13_gram82_left_eq box22008_13_gram82_right_eq box22008_13_gram83_checked box22008_13_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
