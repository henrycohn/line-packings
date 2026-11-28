module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a471a4))).map Grid.toRows)
private def box30336_15_gram1_run0 : Option (Grid 12) := box30336_15_gram1_run0Rows.map Grid.ofRows
private theorem box30336_15_gram1_run0_eq : (box30336_15_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a471a4)) = box30336_15_gram1_run0 := by decide +kernel

private theorem box30336_15_gram1_run : box30336_15_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a471a4) = box30336_15_gram1_run0 :=
  box30336_15_gram1_run0_eq

private def box30336_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram1_run0 0 0 7 8 (83700501587022) false).map Grid.toRows)
private def box30336_15_gram1_left : Option (Grid 12) := box30336_15_gram1_leftRows.map Grid.ofRows
private theorem box30336_15_gram1_left_eq : splitChild? row30336Orientation.signs box30336_15_gram1_run0 0 0 7 8 (83700501587022) false = box30336_15_gram1_left := by decide +kernel

private def box30336_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram1_run0 0 0 7 8 (83700501587022) true).map Grid.toRows)
private def box30336_15_gram1_right : Option (Grid 12) := box30336_15_gram1_rightRows.map Grid.ofRows
private theorem box30336_15_gram1_right_eq : splitChild? row30336Orientation.signs box30336_15_gram1_run0 0 0 7 8 (83700501587022) true = box30336_15_gram1_right := by decide +kernel

private def box30336_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram1_left.bind (run row30336Orientation.signs 32 0xa471a19791b471b491a471a4a974a17474b1b47171a474b1a1b771a4ba8374b1a197b38771a487b374b171a474b1a1b471a4ba8374b1b387a1b471a487b3ba83b387a1b487b3ba83b387))).map Grid.toRows)
private def box30336_15_gram2_run0 : Option (Grid 12) := box30336_15_gram2_run0Rows.map Grid.ofRows
private theorem box30336_15_gram2_run0_eq : (box30336_15_gram1_left.bind (run row30336Orientation.signs 32 0xa471a19791b471b491a471a4a974a17474b1b47171a474b1a1b771a4ba8374b1a197b38771a487b374b171a474b1a1b471a4ba8374b1b387a1b471a487b3ba83b387a1b487b3ba83b387)) = box30336_15_gram2_run0 := by decide +kernel

private def box30336_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram2_run0.bind (run row30336Orientation.signs 5 0xa471a19791b471b491a4))).map Grid.toRows)
private def box30336_15_gram2_run32 : Option (Grid 12) := box30336_15_gram2_run32Rows.map Grid.ofRows
private theorem box30336_15_gram2_run32_eq : (box30336_15_gram2_run0.bind (run row30336Orientation.signs 5 0xa471a19791b471b491a4)) = box30336_15_gram2_run32 := by decide +kernel

private theorem box30336_15_gram2_run : box30336_15_gram1_left.bind (run row30336Orientation.signs 37 0xa471a19791b471b491a471a4a974a17474b1b47171a474b1a1b771a4ba8374b1a197b38771a487b374b171a474b1a1b471a4ba8374b1b387a1b471a487b3ba83b387a1b487b3ba83b387) = box30336_15_gram2_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0xa471a19791b471b491a471a4a974a17474b1b47171a474b1a1b771a4ba8374b1a197b38771a487b374b171a474b1a1b471a4ba8374b1b387a1b471a487b3ba83b387a1b487b3ba83b387 box30336_15_gram2_run0_eq (box30336_15_gram2_run32_eq)

def box30336_15_gram2 : Tree 12 := .close 37 0xa471a19791b471b491a471a4a974a17474b1b47171a474b1a1b771a4ba8374b1a197b38771a487b374b171a474b1a1b471a4ba8374b1b387a1b471a487b3ba83b387a1b487b3ba83b387
private theorem box30336_15_gram2_checked : box30336_15_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram2_run (by decide +kernel)

private def box30336_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram1_right.bind (run row30336Orientation.signs 24 0x964191a761a771b491a471a4a69476946184a9748174b471a941a197a987749671a487947694986474a8a197a9876487))).map Grid.toRows)
private def box30336_15_gram3_run0 : Option (Grid 12) := box30336_15_gram3_run0Rows.map Grid.ofRows
private theorem box30336_15_gram3_run0_eq : (box30336_15_gram1_right.bind (run row30336Orientation.signs 24 0x964191a761a771b491a471a4a69476946184a9748174b471a941a197a987749671a487947694986474a8a197a9876487)) = box30336_15_gram3_run0 := by decide +kernel

private theorem box30336_15_gram3_run : box30336_15_gram1_right.bind (run row30336Orientation.signs 24 0x964191a761a771b491a471a4a69476946184a9748174b471a941a197a987749671a487947694986474a8a197a9876487) = box30336_15_gram3_run0 :=
  box30336_15_gram3_run0_eq

def box30336_15_gram3 : Tree 12 := .close 24 0x964191a761a771b491a471a4a69476946184a9748174b471a941a197a987749671a487947694986474a8a197a9876487
private theorem box30336_15_gram3_checked : box30336_15_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram3_run (by decide +kernel)

def box30336_15_gram1 : Tree 12 := .split 3 0x71b487a471a4 7 8 (83700501587022) box30336_15_gram2 box30336_15_gram3
theorem box30336_15_gram1_checked : box30336_15_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram1_run box30336_15_gram1_left_eq box30336_15_gram1_right_eq box30336_15_gram2_checked box30336_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
