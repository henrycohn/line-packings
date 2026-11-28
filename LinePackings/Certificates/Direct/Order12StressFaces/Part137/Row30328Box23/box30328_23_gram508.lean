module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram508_run : box30328_23_gram507_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram507_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram507_left

private def box30328_23_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram507_left 0 0 0 5 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram508_left : Option (Grid 12) := box30328_23_gram508_leftRows.map Grid.ofRows
private theorem box30328_23_gram508_left_eq : splitChild? row30328Orientation.signs box30328_23_gram507_left 0 0 0 5 (139903880076989) false = box30328_23_gram508_left := by decide +kernel

private def box30328_23_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram507_left 0 0 0 5 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram508_right : Option (Grid 12) := box30328_23_gram508_rightRows.map Grid.ofRows
private theorem box30328_23_gram508_right_eq : splitChild? row30328Orientation.signs box30328_23_gram507_left 0 0 0 5 (139903880076989) true = box30328_23_gram508_right := by decide +kernel

private theorem box30328_23_gram509_run : box30328_23_gram508_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram508_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram508_left

private def box30328_23_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram508_left 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram509_left : Option (Grid 12) := box30328_23_gram509_leftRows.map Grid.ofRows
private theorem box30328_23_gram509_left_eq : splitChild? row30328Orientation.signs box30328_23_gram508_left 0 0 0 7 (139903880076989) false = box30328_23_gram509_left := by decide +kernel

private def box30328_23_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram508_left 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram509_right : Option (Grid 12) := box30328_23_gram509_rightRows.map Grid.ofRows
private theorem box30328_23_gram509_right_eq : splitChild? row30328Orientation.signs box30328_23_gram508_left 0 0 0 7 (139903880076989) true = box30328_23_gram509_right := by decide +kernel

private def box30328_23_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram509_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_23_gram510_run0 : Option (Grid 12) := box30328_23_gram510_run0Rows.map Grid.ofRows
private theorem box30328_23_gram510_run0_eq : (box30328_23_gram509_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_23_gram510_run0 := by decide +kernel

private theorem box30328_23_gram510_run : box30328_23_gram509_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_23_gram510_run0 :=
  box30328_23_gram510_run0_eq

private def box30328_23_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram510_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram510_left : Option (Grid 12) := box30328_23_gram510_leftRows.map Grid.ofRows
private theorem box30328_23_gram510_left_eq : splitChild? row30328Orientation.signs box30328_23_gram510_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram510_left := by decide +kernel

private def box30328_23_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram510_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram510_right : Option (Grid 12) := box30328_23_gram510_rightRows.map Grid.ofRows
private theorem box30328_23_gram510_right_eq : splitChild? row30328Orientation.signs box30328_23_gram510_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram510_right := by decide +kernel

private def box30328_23_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram510_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram511_run0 : Option (Grid 12) := box30328_23_gram511_run0Rows.map Grid.ofRows
private theorem box30328_23_gram511_run0_eq : (box30328_23_gram510_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram511_run0 := by decide +kernel

private theorem box30328_23_gram511_run : box30328_23_gram510_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram511_run0 :=
  box30328_23_gram511_run0_eq

def box30328_23_gram511 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram511_checked : box30328_23_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram510_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram511_run (by decide +kernel)

private def box30328_23_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram510_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram512_run0 : Option (Grid 12) := box30328_23_gram512_run0Rows.map Grid.ofRows
private theorem box30328_23_gram512_run0_eq : (box30328_23_gram510_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_23_gram512_run0 := by decide +kernel

private theorem box30328_23_gram512_run : box30328_23_gram510_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_23_gram512_run0 :=
  box30328_23_gram512_run0_eq

private def box30328_23_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram512_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram512_left : Option (Grid 12) := box30328_23_gram512_leftRows.map Grid.ofRows
private theorem box30328_23_gram512_left_eq : splitChild? row30328Orientation.signs box30328_23_gram512_run0 0 0 0 5 (128517674419536) false = box30328_23_gram512_left := by decide +kernel

private def box30328_23_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram512_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram512_right : Option (Grid 12) := box30328_23_gram512_rightRows.map Grid.ofRows
private theorem box30328_23_gram512_right_eq : splitChild? row30328Orientation.signs box30328_23_gram512_run0 0 0 0 5 (128517674419536) true = box30328_23_gram512_right := by decide +kernel

private def box30328_23_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram512_left.bind (run row30328Orientation.signs 32 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150))).map Grid.toRows)
private def box30328_23_gram513_run0 : Option (Grid 12) := box30328_23_gram513_run0Rows.map Grid.ofRows
private theorem box30328_23_gram513_run0_eq : (box30328_23_gram512_left.bind (run row30328Orientation.signs 32 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150)) = box30328_23_gram513_run0 := by decide +kernel

private def box30328_23_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram513_run0.bind (run row30328Orientation.signs 30 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5))).map Grid.toRows)
private def box30328_23_gram513_run32 : Option (Grid 12) := box30328_23_gram513_run32Rows.map Grid.ofRows
private theorem box30328_23_gram513_run32_eq : (box30328_23_gram513_run0.bind (run row30328Orientation.signs 30 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5)) = box30328_23_gram513_run32 := by decide +kernel

private theorem box30328_23_gram513_run : box30328_23_gram512_left.bind (run row30328Orientation.signs 62 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150) = box30328_23_gram513_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150 box30328_23_gram513_run0_eq (box30328_23_gram513_run32_eq)

private def box30328_23_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram513_run32 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram513_left : Option (Grid 12) := box30328_23_gram513_leftRows.map Grid.ofRows
private theorem box30328_23_gram513_left_eq : splitChild? row30328Orientation.signs box30328_23_gram513_run32 0 0 0 7 (128517674419536) false = box30328_23_gram513_left := by decide +kernel

private def box30328_23_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram513_run32 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram513_right : Option (Grid 12) := box30328_23_gram513_rightRows.map Grid.ofRows
private theorem box30328_23_gram513_right_eq : splitChild? row30328Orientation.signs box30328_23_gram513_run32 0 0 0 7 (128517674419536) true = box30328_23_gram513_right := by decide +kernel

private def box30328_23_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram513_left.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310321063b872b5807387536572317265b065a063708650b2505310321053b731b772b5b0736052a05165a0b3a0b25071a5b0736572a372a172a0726052b3a07120))).map Grid.toRows)
private def box30328_23_gram514_run0 : Option (Grid 12) := box30328_23_gram514_run0Rows.map Grid.ofRows
private theorem box30328_23_gram514_run0_eq : (box30328_23_gram513_left.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310321063b872b5807387536572317265b065a063708650b2505310321053b731b772b5b0736052a05165a0b3a0b25071a5b0736572a372a172a0726052b3a07120)) = box30328_23_gram514_run0 := by decide +kernel

private def box30328_23_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram514_run0.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310))).map Grid.toRows)
private def box30328_23_gram514_run32 : Option (Grid 12) := box30328_23_gram514_run32Rows.map Grid.ofRows
private theorem box30328_23_gram514_run32_eq : (box30328_23_gram514_run0.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310)) = box30328_23_gram514_run32 := by decide +kernel

private def box30328_23_gram514_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram514_run32.bind (run row30328Orientation.signs 1 0x8563))).map Grid.toRows)
private def box30328_23_gram514_run64 : Option (Grid 12) := box30328_23_gram514_run64Rows.map Grid.ofRows
private theorem box30328_23_gram514_run64_eq : (box30328_23_gram514_run32.bind (run row30328Orientation.signs 1 0x8563)) = box30328_23_gram514_run64 := by decide +kernel

private theorem box30328_23_gram514_run : box30328_23_gram513_left.bind (run row30328Orientation.signs 65 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310321063b872b5807387536572317265b065a063708650b2505310321053b731b772b5b0736052a05165a0b3a0b25071a5b0736572a372a172a0726052b3a07120) = box30328_23_gram514_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310321063b872b5807387536572317265b065a063708650b2505310321053b731b772b5b0736052a05165a0b3a0b25071a5b0736572a372a172a0726052b3a07120 box30328_23_gram514_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310 box30328_23_gram514_run32_eq (box30328_23_gram514_run64_eq))

def box30328_23_gram514 : Tree 12 := .close 65 0x8563538263703270726082507630652063b880b68276658380736073726386538732653287b032a063708730531063b882b680b68653a3723172a072605286505310321063b872b5807387536572317265b065a063708650b2505310321053b731b772b5b0736052a05165a0b3a0b25071a5b0736572a372a172a0726052b3a07120
private theorem box30328_23_gram514_checked : box30328_23_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram513_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram514_run (by decide +kernel)

private def box30328_23_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram513_right.bind (run row30328Orientation.signs 31 0x80b66085658380738653537287b065b032a0637063b853b780b6b073a372b0526052b3a032a08650b250b2a7b073a07380736572a0726072b3a072507230))).map Grid.toRows)
private def box30328_23_gram515_run0 : Option (Grid 12) := box30328_23_gram515_run0Rows.map Grid.ofRows
private theorem box30328_23_gram515_run0_eq : (box30328_23_gram513_right.bind (run row30328Orientation.signs 31 0x80b66085658380738653537287b065b032a0637063b853b780b6b073a372b0526052b3a032a08650b250b2a7b073a07380736572a0726072b3a072507230)) = box30328_23_gram515_run0 := by decide +kernel

private theorem box30328_23_gram515_run : box30328_23_gram513_right.bind (run row30328Orientation.signs 31 0x80b66085658380738653537287b065b032a0637063b853b780b6b073a372b0526052b3a032a08650b250b2a7b073a07380736572a0726072b3a072507230) = box30328_23_gram515_run0 :=
  box30328_23_gram515_run0_eq

def box30328_23_gram515 : Tree 12 := .close 31 0x80b66085658380738653537287b065b032a0637063b853b780b6b073a372b0526052b3a032a08650b250b2a7b073a07380736572a0726072b3a072507230
private theorem box30328_23_gram515_checked : box30328_23_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram513_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram515_run (by decide +kernel)

def box30328_23_gram513 : Tree 12 := .split 62 0x72b56572a372b052b21072b5a0b5b073b052b3a032a0b210a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150 0 7 (128517674419536) box30328_23_gram514 box30328_23_gram515
private theorem box30328_23_gram513_checked : box30328_23_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram512_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram513_run box30328_23_gram513_left_eq box30328_23_gram513_right_eq box30328_23_gram514_checked box30328_23_gram515_checked

private def box30328_23_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram512_right.bind (run row30328Orientation.signs 18 0x53b7b05265a0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250))).map Grid.toRows)
private def box30328_23_gram516_run0 : Option (Grid 12) := box30328_23_gram516_run0Rows.map Grid.ofRows
private theorem box30328_23_gram516_run0_eq : (box30328_23_gram512_right.bind (run row30328Orientation.signs 18 0x53b7b05265a0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250)) = box30328_23_gram516_run0 := by decide +kernel

private theorem box30328_23_gram516_run : box30328_23_gram512_right.bind (run row30328Orientation.signs 18 0x53b7b05265a0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250) = box30328_23_gram516_run0 :=
  box30328_23_gram516_run0_eq

private def box30328_23_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram516_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram516_left : Option (Grid 12) := box30328_23_gram516_leftRows.map Grid.ofRows
private theorem box30328_23_gram516_left_eq : splitChild? row30328Orientation.signs box30328_23_gram516_run0 0 0 0 7 (128517674419536) false = box30328_23_gram516_left := by decide +kernel

private def box30328_23_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram516_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram516_right : Option (Grid 12) := box30328_23_gram516_rightRows.map Grid.ofRows
private theorem box30328_23_gram516_right_eq : splitChild? row30328Orientation.signs box30328_23_gram516_run0 0 0 0 7 (128517674419536) true = box30328_23_gram516_right := by decide +kernel

private def box30328_23_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram516_left.bind (run row30328Orientation.signs 16 0x7063605263b8658386536370865063b853b765b0b3708650b073807387535370))).map Grid.toRows)
private def box30328_23_gram517_run0 : Option (Grid 12) := box30328_23_gram517_run0Rows.map Grid.ofRows
private theorem box30328_23_gram517_run0_eq : (box30328_23_gram516_left.bind (run row30328Orientation.signs 16 0x7063605263b8658386536370865063b853b765b0b3708650b073807387535370)) = box30328_23_gram517_run0 := by decide +kernel

private theorem box30328_23_gram517_run : box30328_23_gram516_left.bind (run row30328Orientation.signs 16 0x7063605263b8658386536370865063b853b765b0b3708650b073807387535370) = box30328_23_gram517_run0 :=
  box30328_23_gram517_run0_eq

def box30328_23_gram517 : Tree 12 := .close 16 0x7063605263b8658386536370865063b853b765b0b3708650b073807387535370
private theorem box30328_23_gram517_checked : box30328_23_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram516_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram517_run (by decide +kernel)

private def box30328_23_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram516_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram518_run0 : Option (Grid 12) := box30328_23_gram518_run0Rows.map Grid.ofRows
private theorem box30328_23_gram518_run0_eq : (box30328_23_gram516_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram518_run0 := by decide +kernel

private theorem box30328_23_gram518_run : box30328_23_gram516_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram518_run0 :=
  box30328_23_gram518_run0_eq

def box30328_23_gram518 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram518_checked : box30328_23_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram516_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram518_run (by decide +kernel)

def box30328_23_gram516 : Tree 12 := .split 18 0x53b7b05265a0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250 0 7 (128517674419536) box30328_23_gram517 box30328_23_gram518
private theorem box30328_23_gram516_checked : box30328_23_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram512_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram516_run box30328_23_gram516_left_eq box30328_23_gram516_right_eq box30328_23_gram517_checked box30328_23_gram518_checked

def box30328_23_gram512 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (128517674419536) box30328_23_gram513 box30328_23_gram516
private theorem box30328_23_gram512_checked : box30328_23_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram510_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram512_run box30328_23_gram512_left_eq box30328_23_gram512_right_eq box30328_23_gram513_checked box30328_23_gram516_checked

def box30328_23_gram510 : Tree 12 := .split 2 0x63723270 5 7 (-187456383755066) box30328_23_gram511 box30328_23_gram512
private theorem box30328_23_gram510_checked : box30328_23_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram509_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram510_run box30328_23_gram510_left_eq box30328_23_gram510_right_eq box30328_23_gram511_checked box30328_23_gram512_checked

private def box30328_23_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram509_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram519_run0 : Option (Grid 12) := box30328_23_gram519_run0Rows.map Grid.ofRows
private theorem box30328_23_gram519_run0_eq : (box30328_23_gram509_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram519_run0 := by decide +kernel

private theorem box30328_23_gram519_run : box30328_23_gram509_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram519_run0 :=
  box30328_23_gram519_run0_eq

def box30328_23_gram519 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram519_checked : box30328_23_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram509_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram519_run (by decide +kernel)

def box30328_23_gram509 : Tree 12 := .split 0 0x0 0 7 (139903880076989) box30328_23_gram510 box30328_23_gram519
private theorem box30328_23_gram509_checked : box30328_23_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram508_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram509_run box30328_23_gram509_left_eq box30328_23_gram509_right_eq box30328_23_gram510_checked box30328_23_gram519_checked

private def box30328_23_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram508_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram520_run0 : Option (Grid 12) := box30328_23_gram520_run0Rows.map Grid.ofRows
private theorem box30328_23_gram520_run0_eq : (box30328_23_gram508_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram520_run0 := by decide +kernel

private theorem box30328_23_gram520_run : box30328_23_gram508_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram520_run0 :=
  box30328_23_gram520_run0_eq

def box30328_23_gram520 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram520_checked : box30328_23_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram508_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram520_run (by decide +kernel)

def box30328_23_gram508 : Tree 12 := .split 0 0x0 0 5 (139903880076989) box30328_23_gram509 box30328_23_gram520
theorem box30328_23_gram508_checked : box30328_23_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram508_run box30328_23_gram508_left_eq box30328_23_gram508_right_eq box30328_23_gram509_checked box30328_23_gram520_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
