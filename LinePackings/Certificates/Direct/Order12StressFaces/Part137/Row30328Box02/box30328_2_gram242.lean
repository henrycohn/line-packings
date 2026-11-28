module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram206_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a6727230))).map Grid.toRows)
private def box30328_2_gram242_run0 : Option (Grid 12) := box30328_2_gram242_run0Rows.map Grid.ofRows
private theorem box30328_2_gram242_run0_eq : (box30328_2_gram206_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a6727230)) = box30328_2_gram242_run0 := by decide +kernel

private theorem box30328_2_gram242_run : box30328_2_gram206_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a6727230) = box30328_2_gram242_run0 :=
  box30328_2_gram242_run0_eq

private def box30328_2_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram242_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram242_left : Option (Grid 12) := box30328_2_gram242_leftRows.map Grid.ofRows
private theorem box30328_2_gram242_left_eq : splitChild? row30328Orientation.signs box30328_2_gram242_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram242_left := by decide +kernel

private def box30328_2_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram242_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram242_right : Option (Grid 12) := box30328_2_gram242_rightRows.map Grid.ofRows
private theorem box30328_2_gram242_right_eq : splitChild? row30328Orientation.signs box30328_2_gram242_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram242_right := by decide +kernel

private def box30328_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram242_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram243_run0 : Option (Grid 12) := box30328_2_gram243_run0Rows.map Grid.ofRows
private theorem box30328_2_gram243_run0_eq : (box30328_2_gram242_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram243_run0 := by decide +kernel

private theorem box30328_2_gram243_run : box30328_2_gram242_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram243_run0 :=
  box30328_2_gram243_run0_eq

def box30328_2_gram243 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram243_checked : box30328_2_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram243_run (by decide +kernel)

private def box30328_2_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram242_right.bind (run row30328Orientation.signs 5 0xba75a0736572a3723270))).map Grid.toRows)
private def box30328_2_gram244_run0 : Option (Grid 12) := box30328_2_gram244_run0Rows.map Grid.ofRows
private theorem box30328_2_gram244_run0_eq : (box30328_2_gram242_right.bind (run row30328Orientation.signs 5 0xba75a0736572a3723270)) = box30328_2_gram244_run0 := by decide +kernel

private theorem box30328_2_gram244_run : box30328_2_gram242_right.bind (run row30328Orientation.signs 5 0xba75a0736572a3723270) = box30328_2_gram244_run0 :=
  box30328_2_gram244_run0_eq

private def box30328_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram244_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram244_left : Option (Grid 12) := box30328_2_gram244_leftRows.map Grid.ofRows
private theorem box30328_2_gram244_left_eq : splitChild? row30328Orientation.signs box30328_2_gram244_run0 0 0 0 5 (133219048460435) false = box30328_2_gram244_left := by decide +kernel

private def box30328_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram244_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram244_right : Option (Grid 12) := box30328_2_gram244_rightRows.map Grid.ofRows
private theorem box30328_2_gram244_right_eq : splitChild? row30328Orientation.signs box30328_2_gram244_run0 0 0 0 5 (133219048460435) true = box30328_2_gram244_right := by decide +kernel

private theorem box30328_2_gram245_run : box30328_2_gram244_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram244_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram244_left

private def box30328_2_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram244_left 0 0 0 7 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram245_left : Option (Grid 12) := box30328_2_gram245_leftRows.map Grid.ofRows
private theorem box30328_2_gram245_left_eq : splitChild? row30328Orientation.signs box30328_2_gram244_left 0 0 0 7 (180634374152753) false = box30328_2_gram245_left := by decide +kernel

private def box30328_2_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram244_left 0 0 0 7 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram245_right : Option (Grid 12) := box30328_2_gram245_rightRows.map Grid.ofRows
private theorem box30328_2_gram245_right_eq : splitChild? row30328Orientation.signs box30328_2_gram244_left 0 0 0 7 (180634374152753) true = box30328_2_gram245_right := by decide +kernel

private def box30328_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram245_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_2_gram246_run0 : Option (Grid 12) := box30328_2_gram246_run0Rows.map Grid.ofRows
private theorem box30328_2_gram246_run0_eq : (box30328_2_gram245_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_2_gram246_run0 := by decide +kernel

private theorem box30328_2_gram246_run : box30328_2_gram245_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_2_gram246_run0 :=
  box30328_2_gram246_run0_eq

def box30328_2_gram246 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_2_gram246_checked : box30328_2_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram246_run (by decide +kernel)

private def box30328_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram245_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_2_gram247_run0 : Option (Grid 12) := box30328_2_gram247_run0Rows.map Grid.ofRows
private theorem box30328_2_gram247_run0_eq : (box30328_2_gram245_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_2_gram247_run0 := by decide +kernel

private theorem box30328_2_gram247_run : box30328_2_gram245_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_2_gram247_run0 :=
  box30328_2_gram247_run0_eq

def box30328_2_gram247 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_2_gram247_checked : box30328_2_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram247_run (by decide +kernel)

def box30328_2_gram245 : Tree 12 := .split 0 0x0 0 7 (180634374152753) box30328_2_gram246 box30328_2_gram247
private theorem box30328_2_gram245_checked : box30328_2_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram245_run box30328_2_gram245_left_eq box30328_2_gram245_right_eq box30328_2_gram246_checked box30328_2_gram247_checked

private def box30328_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram244_right.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b0766052b051))).map Grid.toRows)
private def box30328_2_gram248_run0 : Option (Grid 12) := box30328_2_gram248_run0Rows.map Grid.ofRows
private theorem box30328_2_gram248_run0_eq : (box30328_2_gram244_right.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b0766052b051)) = box30328_2_gram248_run0 := by decide +kernel

private theorem box30328_2_gram248_run : box30328_2_gram244_right.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b0766052b051) = box30328_2_gram248_run0 :=
  box30328_2_gram248_run0_eq

private def box30328_2_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram248_run0 0 0 0 7 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram248_left : Option (Grid 12) := box30328_2_gram248_leftRows.map Grid.ofRows
private theorem box30328_2_gram248_left_eq : splitChild? row30328Orientation.signs box30328_2_gram248_run0 0 0 0 7 (180634374152753) false = box30328_2_gram248_left := by decide +kernel

private def box30328_2_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram248_run0 0 0 0 7 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram248_right : Option (Grid 12) := box30328_2_gram248_rightRows.map Grid.ofRows
private theorem box30328_2_gram248_right_eq : splitChild? row30328Orientation.signs box30328_2_gram248_run0 0 0 0 7 (180634374152753) true = box30328_2_gram248_right := by decide +kernel

private def box30328_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram248_left.bind (run row30328Orientation.signs 7 0x723032a7a37272a0a27032707250))).map Grid.toRows)
private def box30328_2_gram249_run0 : Option (Grid 12) := box30328_2_gram249_run0Rows.map Grid.ofRows
private theorem box30328_2_gram249_run0_eq : (box30328_2_gram248_left.bind (run row30328Orientation.signs 7 0x723032a7a37272a0a27032707250)) = box30328_2_gram249_run0 := by decide +kernel

private theorem box30328_2_gram249_run : box30328_2_gram248_left.bind (run row30328Orientation.signs 7 0x723032a7a37272a0a27032707250) = box30328_2_gram249_run0 :=
  box30328_2_gram249_run0_eq

def box30328_2_gram249 : Tree 12 := .close 7 0x723032a7a37272a0a27032707250
private theorem box30328_2_gram249_checked : box30328_2_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram249_run (by decide +kernel)

private def box30328_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram248_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram250_run0 : Option (Grid 12) := box30328_2_gram250_run0Rows.map Grid.ofRows
private theorem box30328_2_gram250_run0_eq : (box30328_2_gram248_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram250_run0 := by decide +kernel

private theorem box30328_2_gram250_run : box30328_2_gram248_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram250_run0 :=
  box30328_2_gram250_run0_eq

def box30328_2_gram250 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram250_checked : box30328_2_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram250_run (by decide +kernel)

def box30328_2_gram248 : Tree 12 := .split 6 0xa0b5b0a5a0b5b0766052b051 0 7 (180634374152753) box30328_2_gram249 box30328_2_gram250
private theorem box30328_2_gram248_checked : box30328_2_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram248_run box30328_2_gram248_left_eq box30328_2_gram248_right_eq box30328_2_gram249_checked box30328_2_gram250_checked

def box30328_2_gram244 : Tree 12 := .split 5 0xba75a0736572a3723270 0 5 (133219048460435) box30328_2_gram245 box30328_2_gram248
private theorem box30328_2_gram244_checked : box30328_2_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram244_run box30328_2_gram244_left_eq box30328_2_gram244_right_eq box30328_2_gram245_checked box30328_2_gram248_checked

def box30328_2_gram242 : Tree 12 := .split 7 0x72a6a67272a6a67272a6a6727230 5 7 (-158296614247601) box30328_2_gram243 box30328_2_gram244
theorem box30328_2_gram242_checked : box30328_2_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram242_run box30328_2_gram242_left_eq box30328_2_gram242_right_eq box30328_2_gram243_checked box30328_2_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
