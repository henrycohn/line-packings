module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4))).map Grid.toRows)
private def box30336_13_gram1_run0 : Option (Grid 12) := box30336_13_gram1_run0Rows.map Grid.ofRows
private theorem box30336_13_gram1_run0_eq : (box30336_13_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4)) = box30336_13_gram1_run0 := by decide +kernel

private theorem box30336_13_gram1_run : box30336_13_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4) = box30336_13_gram1_run0 :=
  box30336_13_gram1_run0_eq

private def box30336_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram1_run0 0 0 7 8 (82973834839626) false).map Grid.toRows)
private def box30336_13_gram1_left : Option (Grid 12) := box30336_13_gram1_leftRows.map Grid.ofRows
private theorem box30336_13_gram1_left_eq : splitChild? row30336Orientation.signs box30336_13_gram1_run0 0 0 7 8 (82973834839626) false = box30336_13_gram1_left := by decide +kernel

private def box30336_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram1_run0 0 0 7 8 (82973834839626) true).map Grid.toRows)
private def box30336_13_gram1_right : Option (Grid 12) := box30336_13_gram1_rightRows.map Grid.ofRows
private theorem box30336_13_gram1_right_eq : splitChild? row30336Orientation.signs box30336_13_gram1_run0 0 0 7 8 (82973834839626) true = box30336_13_gram1_right := by decide +kernel

private theorem box30336_13_gram2_run : box30336_13_gram1_left.bind (run row30336Orientation.signs 0 0x0) = box30336_13_gram1_left :=
  run_from_zero row30336Orientation.signs 0 box30336_13_gram1_left

private def box30336_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram1_left 0 0 4 7 (-157407278728454) false).map Grid.toRows)
private def box30336_13_gram2_left : Option (Grid 12) := box30336_13_gram2_leftRows.map Grid.ofRows
private theorem box30336_13_gram2_left_eq : splitChild? row30336Orientation.signs box30336_13_gram1_left 0 0 4 7 (-157407278728454) false = box30336_13_gram2_left := by decide +kernel

private def box30336_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram1_left 0 0 4 7 (-157407278728454) true).map Grid.toRows)
private def box30336_13_gram2_right : Option (Grid 12) := box30336_13_gram2_rightRows.map Grid.ofRows
private theorem box30336_13_gram2_right_eq : splitChild? row30336Orientation.signs box30336_13_gram1_left 0 0 4 7 (-157407278728454) true = box30336_13_gram2_right := by decide +kernel

private def box30336_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_13_gram3_run0 : Option (Grid 12) := box30336_13_gram3_run0Rows.map Grid.ofRows
private theorem box30336_13_gram3_run0_eq : (box30336_13_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_13_gram3_run0 := by decide +kernel

private theorem box30336_13_gram3_run : box30336_13_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_13_gram3_run0 :=
  box30336_13_gram3_run0_eq

def box30336_13_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_13_gram3_checked : box30336_13_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram3_run (by decide +kernel)

private def box30336_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram2_right.bind (run row30336Orientation.signs 15 0xa194a971a941a19791b471b491a471a4a97474b1b47171a4a19771a4a974))).map Grid.toRows)
private def box30336_13_gram4_run0 : Option (Grid 12) := box30336_13_gram4_run0Rows.map Grid.ofRows
private theorem box30336_13_gram4_run0_eq : (box30336_13_gram2_right.bind (run row30336Orientation.signs 15 0xa194a971a941a19791b471b491a471a4a97474b1b47171a4a19771a4a974)) = box30336_13_gram4_run0 := by decide +kernel

private theorem box30336_13_gram4_run : box30336_13_gram2_right.bind (run row30336Orientation.signs 15 0xa194a971a941a19791b471b491a471a4a97474b1b47171a4a19771a4a974) = box30336_13_gram4_run0 :=
  box30336_13_gram4_run0_eq

def box30336_13_gram4 : Tree 12 := .close 15 0xa194a971a941a19791b471b491a471a4a97474b1b47171a4a19771a4a974
private theorem box30336_13_gram4_checked : box30336_13_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram4_run (by decide +kernel)

def box30336_13_gram2 : Tree 12 := .split 0 0x0 4 7 (-157407278728454) box30336_13_gram3 box30336_13_gram4
private theorem box30336_13_gram2_checked : box30336_13_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram2_run box30336_13_gram2_left_eq box30336_13_gram2_right_eq box30336_13_gram3_checked box30336_13_gram4_checked

private def box30336_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram1_right.bind (run row30336Orientation.signs 31 0xa19791b471b491a471a4a97474b1b471a941a19791b491a471a4a97474b1b47171a47496a17671a4a69476946194a9846184986474a8a687648781949874))).map Grid.toRows)
private def box30336_13_gram5_run0 : Option (Grid 12) := box30336_13_gram5_run0Rows.map Grid.ofRows
private theorem box30336_13_gram5_run0_eq : (box30336_13_gram1_right.bind (run row30336Orientation.signs 31 0xa19791b471b491a471a4a97474b1b471a941a19791b491a471a4a97474b1b47171a47496a17671a4a69476946194a9846184986474a8a687648781949874)) = box30336_13_gram5_run0 := by decide +kernel

private theorem box30336_13_gram5_run : box30336_13_gram1_right.bind (run row30336Orientation.signs 31 0xa19791b471b491a471a4a97474b1b471a941a19791b491a471a4a97474b1b47171a47496a17671a4a69476946194a9846184986474a8a687648781949874) = box30336_13_gram5_run0 :=
  box30336_13_gram5_run0_eq

def box30336_13_gram5 : Tree 12 := .close 31 0xa19791b471b491a471a4a97474b1b471a941a19791b491a471a4a97474b1b47171a47496a17671a4a69476946194a9846184986474a8a687648781949874
private theorem box30336_13_gram5_checked : box30336_13_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram5_run (by decide +kernel)

def box30336_13_gram1 : Tree 12 := .split 2 0x71b487a4 7 8 (82973834839626) box30336_13_gram2 box30336_13_gram5
theorem box30336_13_gram1_checked : box30336_13_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram1_run box30336_13_gram1_left_eq box30336_13_gram1_right_eq box30336_13_gram2_checked box30336_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
