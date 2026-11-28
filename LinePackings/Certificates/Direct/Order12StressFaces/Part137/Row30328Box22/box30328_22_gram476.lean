module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram476_run : box30328_22_gram475_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram475_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram475_left

private def box30328_22_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram475_left 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram476_left : Option (Grid 12) := box30328_22_gram476_leftRows.map Grid.ofRows
private theorem box30328_22_gram476_left_eq : splitChild? row30328Orientation.signs box30328_22_gram475_left 0 0 0 5 (139583736444561) false = box30328_22_gram476_left := by decide +kernel

private def box30328_22_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram475_left 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram476_right : Option (Grid 12) := box30328_22_gram476_rightRows.map Grid.ofRows
private theorem box30328_22_gram476_right_eq : splitChild? row30328Orientation.signs box30328_22_gram475_left 0 0 0 5 (139583736444561) true = box30328_22_gram476_right := by decide +kernel

private theorem box30328_22_gram477_run : box30328_22_gram476_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram476_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram476_left

private def box30328_22_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram476_left 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram477_left : Option (Grid 12) := box30328_22_gram477_leftRows.map Grid.ofRows
private theorem box30328_22_gram477_left_eq : splitChild? row30328Orientation.signs box30328_22_gram476_left 0 0 0 7 (139583736444561) false = box30328_22_gram477_left := by decide +kernel

private def box30328_22_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram476_left 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram477_right : Option (Grid 12) := box30328_22_gram477_rightRows.map Grid.ofRows
private theorem box30328_22_gram477_right_eq : splitChild? row30328Orientation.signs box30328_22_gram476_left 0 0 0 7 (139583736444561) true = box30328_22_gram477_right := by decide +kernel

private def box30328_22_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram477_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_22_gram478_run0 : Option (Grid 12) := box30328_22_gram478_run0Rows.map Grid.ofRows
private theorem box30328_22_gram478_run0_eq : (box30328_22_gram477_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_22_gram478_run0 := by decide +kernel

private theorem box30328_22_gram478_run : box30328_22_gram477_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_22_gram478_run0 :=
  box30328_22_gram478_run0_eq

private def box30328_22_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram478_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram478_left : Option (Grid 12) := box30328_22_gram478_leftRows.map Grid.ofRows
private theorem box30328_22_gram478_left_eq : splitChild? row30328Orientation.signs box30328_22_gram478_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram478_left := by decide +kernel

private def box30328_22_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram478_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram478_right : Option (Grid 12) := box30328_22_gram478_rightRows.map Grid.ofRows
private theorem box30328_22_gram478_right_eq : splitChild? row30328Orientation.signs box30328_22_gram478_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram478_right := by decide +kernel

private def box30328_22_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram478_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram479_run0 : Option (Grid 12) := box30328_22_gram479_run0Rows.map Grid.ofRows
private theorem box30328_22_gram479_run0_eq : (box30328_22_gram478_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram479_run0 := by decide +kernel

private theorem box30328_22_gram479_run : box30328_22_gram478_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram479_run0 :=
  box30328_22_gram479_run0_eq

def box30328_22_gram479 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram479_checked : box30328_22_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram478_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram479_run (by decide +kernel)

private def box30328_22_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram478_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_22_gram480_run0 : Option (Grid 12) := box30328_22_gram480_run0Rows.map Grid.ofRows
private theorem box30328_22_gram480_run0_eq : (box30328_22_gram478_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_22_gram480_run0 := by decide +kernel

private theorem box30328_22_gram480_run : box30328_22_gram478_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_22_gram480_run0 :=
  box30328_22_gram480_run0_eq

private def box30328_22_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram480_run0 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram480_left : Option (Grid 12) := box30328_22_gram480_leftRows.map Grid.ofRows
private theorem box30328_22_gram480_left_eq : splitChild? row30328Orientation.signs box30328_22_gram480_run0 0 0 0 5 (128174959840615) false = box30328_22_gram480_left := by decide +kernel

private def box30328_22_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram480_run0 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram480_right : Option (Grid 12) := box30328_22_gram480_rightRows.map Grid.ofRows
private theorem box30328_22_gram480_right_eq : splitChild? row30328Orientation.signs box30328_22_gram480_run0 0 0 0 5 (128174959840615) true = box30328_22_gram480_right := by decide +kernel

private def box30328_22_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram480_left.bind (run row30328Orientation.signs 32 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a032a0b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150))).map Grid.toRows)
private def box30328_22_gram481_run0 : Option (Grid 12) := box30328_22_gram481_run0Rows.map Grid.ofRows
private theorem box30328_22_gram481_run0_eq : (box30328_22_gram480_left.bind (run row30328Orientation.signs 32 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a032a0b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150)) = box30328_22_gram481_run0 := by decide +kernel

private def box30328_22_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram481_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372))).map Grid.toRows)
private def box30328_22_gram481_run32 : Option (Grid 12) := box30328_22_gram481_run32Rows.map Grid.ofRows
private theorem box30328_22_gram481_run32_eq : (box30328_22_gram481_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372)) = box30328_22_gram481_run32 := by decide +kernel

private def box30328_22_gram481_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram481_run32.bind (run row30328Orientation.signs 4 0xb073a372a072b3a0))).map Grid.toRows)
private def box30328_22_gram481_run64 : Option (Grid 12) := box30328_22_gram481_run64Rows.map Grid.ofRows
private theorem box30328_22_gram481_run64_eq : (box30328_22_gram481_run32.bind (run row30328Orientation.signs 4 0xb073a372a072b3a0)) = box30328_22_gram481_run64 := by decide +kernel

private theorem box30328_22_gram481_run : box30328_22_gram480_left.bind (run row30328Orientation.signs 68 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a032a0b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150) = box30328_22_gram481_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a032a0b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150 box30328_22_gram481_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372 box30328_22_gram481_run32_eq (box30328_22_gram481_run64_eq))

private def box30328_22_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram481_run64 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram481_left : Option (Grid 12) := box30328_22_gram481_leftRows.map Grid.ofRows
private theorem box30328_22_gram481_left_eq : splitChild? row30328Orientation.signs box30328_22_gram481_run64 0 0 0 7 (128174959840615) false = box30328_22_gram481_left := by decide +kernel

private def box30328_22_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram481_run64 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram481_right : Option (Grid 12) := box30328_22_gram481_rightRows.map Grid.ofRows
private theorem box30328_22_gram481_right_eq : splitChild? row30328Orientation.signs box30328_22_gram481_run64 0 0 0 7 (128174959840615) true = box30328_22_gram481_right := by decide +kernel

private def box30328_22_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram481_left.bind (run row30328Orientation.signs 32 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b665838653317232a063708650531063b872b580738753a3723172a0726072605265b065a08650b250321053b731b772b5b073a0726052a051b370b25071a5b0736572a1727120))).map Grid.toRows)
private def box30328_22_gram482_run0 : Option (Grid 12) := box30328_22_gram482_run0Rows.map Grid.ofRows
private theorem box30328_22_gram482_run0_eq : (box30328_22_gram481_left.bind (run row30328Orientation.signs 32 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b665838653317232a063708650531063b872b580738753a3723172a0726072605265b065a08650b250321053b731b772b5b073a0726052a051b370b25071a5b0736572a1727120)) = box30328_22_gram482_run0 := by decide +kernel

private def box30328_22_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram482_run0.bind (run row30328Orientation.signs 29 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b6658386533172))).map Grid.toRows)
private def box30328_22_gram482_run32 : Option (Grid 12) := box30328_22_gram482_run32Rows.map Grid.ofRows
private theorem box30328_22_gram482_run32_eq : (box30328_22_gram482_run0.bind (run row30328Orientation.signs 29 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b6658386533172)) = box30328_22_gram482_run32 := by decide +kernel

private theorem box30328_22_gram482_run : box30328_22_gram481_left.bind (run row30328Orientation.signs 61 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b665838653317232a063708650531063b872b580738753a3723172a0726072605265b065a08650b250321053b731b772b5b073a0726052a051b370b25071a5b0736572a1727120) = box30328_22_gram482_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b665838653317232a063708650531063b872b580738753a3723172a0726072605265b065a08650b250321053b731b772b5b073a0726052a051b370b25071a5b0736572a1727120 box30328_22_gram482_run0_eq (box30328_22_gram482_run32_eq)

def box30328_22_gram482 : Tree 12 := .close 61 0x86535382853263703270726082507630652063b880b68276807360737263865360528732653287b087305310321063b882b680b665838653317232a063708650531063b872b580738753a3723172a0726072605265b065a08650b250321053b731b772b5b073a0726052a051b370b25071a5b0736572a1727120
private theorem box30328_22_gram482_checked : box30328_22_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram481_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram482_run (by decide +kernel)

private def box30328_22_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram481_right.bind (run row30328Orientation.signs 32 0x80b6608565838073537287b086b065b086a032a06370a83063b853b780b672b5b0738073a8538753a3725372b0526052b3a032a08650b25053b7b2a7b073a07380736572a372a0726072b3a0327072507230))).map Grid.toRows)
private def box30328_22_gram483_run0 : Option (Grid 12) := box30328_22_gram483_run0Rows.map Grid.ofRows
private theorem box30328_22_gram483_run0_eq : (box30328_22_gram481_right.bind (run row30328Orientation.signs 32 0x80b6608565838073537287b086b065b086a032a06370a83063b853b780b672b5b0738073a8538753a3725372b0526052b3a032a08650b25053b7b2a7b073a07380736572a372a0726072b3a0327072507230)) = box30328_22_gram483_run0 := by decide +kernel

private def box30328_22_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram483_run0.bind (run row30328Orientation.signs 9 0x80b6608565838073537287b086b065b086a0))).map Grid.toRows)
private def box30328_22_gram483_run32 : Option (Grid 12) := box30328_22_gram483_run32Rows.map Grid.ofRows
private theorem box30328_22_gram483_run32_eq : (box30328_22_gram483_run0.bind (run row30328Orientation.signs 9 0x80b6608565838073537287b086b065b086a0)) = box30328_22_gram483_run32 := by decide +kernel

private theorem box30328_22_gram483_run : box30328_22_gram481_right.bind (run row30328Orientation.signs 41 0x80b6608565838073537287b086b065b086a032a06370a83063b853b780b672b5b0738073a8538753a3725372b0526052b3a032a08650b25053b7b2a7b073a07380736572a372a0726072b3a0327072507230) = box30328_22_gram483_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x80b6608565838073537287b086b065b086a032a06370a83063b853b780b672b5b0738073a8538753a3725372b0526052b3a032a08650b25053b7b2a7b073a07380736572a372a0726072b3a0327072507230 box30328_22_gram483_run0_eq (box30328_22_gram483_run32_eq)

def box30328_22_gram483 : Tree 12 := .close 41 0x80b6608565838073537287b086b065b086a032a06370a83063b853b780b672b5b0738073a8538753a3725372b0526052b3a032a08650b25053b7b2a7b073a07380736572a372a0726072b3a0327072507230
private theorem box30328_22_gram483_checked : box30328_22_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram481_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram483_run (by decide +kernel)

def box30328_22_gram481 : Tree 12 := .split 68 0xb073a372a072b3a032a072b5a3723270b25072b5a0b5b073b052b3a0b250b210a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a03120b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a032a0b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0a372a072b052327072502150 0 7 (128174959840615) box30328_22_gram482 box30328_22_gram483
private theorem box30328_22_gram481_checked : box30328_22_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram480_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram481_run box30328_22_gram481_left_eq box30328_22_gram481_right_eq box30328_22_gram482_checked box30328_22_gram483_checked

private def box30328_22_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram480_right.bind (run row30328Orientation.signs 19 0x53b765a0b3a0a0b5b052b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250))).map Grid.toRows)
private def box30328_22_gram484_run0 : Option (Grid 12) := box30328_22_gram484_run0Rows.map Grid.ofRows
private theorem box30328_22_gram484_run0_eq : (box30328_22_gram480_right.bind (run row30328Orientation.signs 19 0x53b765a0b3a0a0b5b052b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250)) = box30328_22_gram484_run0 := by decide +kernel

private theorem box30328_22_gram484_run : box30328_22_gram480_right.bind (run row30328Orientation.signs 19 0x53b765a0b3a0a0b5b052b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250) = box30328_22_gram484_run0 :=
  box30328_22_gram484_run0_eq

private def box30328_22_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram484_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram484_left : Option (Grid 12) := box30328_22_gram484_leftRows.map Grid.ofRows
private theorem box30328_22_gram484_left_eq : splitChild? row30328Orientation.signs box30328_22_gram484_run0 0 0 0 7 (128174959840615) false = box30328_22_gram484_left := by decide +kernel

private def box30328_22_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram484_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram484_right : Option (Grid 12) := box30328_22_gram484_rightRows.map Grid.ofRows
private theorem box30328_22_gram484_right_eq : splitChild? row30328Orientation.signs box30328_22_gram484_run0 0 0 0 7 (128174959840615) true = box30328_22_gram484_right := by decide +kernel

private def box30328_22_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram484_left.bind (run row30328Orientation.signs 18 0x7063605263b8658386536370865063b853b765b065a0b3708650b07380738753a0725370))).map Grid.toRows)
private def box30328_22_gram485_run0 : Option (Grid 12) := box30328_22_gram485_run0Rows.map Grid.ofRows
private theorem box30328_22_gram485_run0_eq : (box30328_22_gram484_left.bind (run row30328Orientation.signs 18 0x7063605263b8658386536370865063b853b765b065a0b3708650b07380738753a0725370)) = box30328_22_gram485_run0 := by decide +kernel

private theorem box30328_22_gram485_run : box30328_22_gram484_left.bind (run row30328Orientation.signs 18 0x7063605263b8658386536370865063b853b765b065a0b3708650b07380738753a0725370) = box30328_22_gram485_run0 :=
  box30328_22_gram485_run0_eq

def box30328_22_gram485 : Tree 12 := .close 18 0x7063605263b8658386536370865063b853b765b065a0b3708650b07380738753a0725370
private theorem box30328_22_gram485_checked : box30328_22_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram484_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram485_run (by decide +kernel)

private def box30328_22_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram484_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram486_run0 : Option (Grid 12) := box30328_22_gram486_run0Rows.map Grid.ofRows
private theorem box30328_22_gram486_run0_eq : (box30328_22_gram484_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram486_run0 := by decide +kernel

private theorem box30328_22_gram486_run : box30328_22_gram484_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram486_run0 :=
  box30328_22_gram486_run0_eq

def box30328_22_gram486 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram486_checked : box30328_22_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram484_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram486_run (by decide +kernel)

def box30328_22_gram484 : Tree 12 := .split 19 0x53b765a0b3a0a0b5b052b2a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250 0 7 (128174959840615) box30328_22_gram485 box30328_22_gram486
private theorem box30328_22_gram484_checked : box30328_22_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram480_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram484_run box30328_22_gram484_left_eq box30328_22_gram484_right_eq box30328_22_gram485_checked box30328_22_gram486_checked

def box30328_22_gram480 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (128174959840615) box30328_22_gram481 box30328_22_gram484
private theorem box30328_22_gram480_checked : box30328_22_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram478_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram480_run box30328_22_gram480_left_eq box30328_22_gram480_right_eq box30328_22_gram481_checked box30328_22_gram484_checked

def box30328_22_gram478 : Tree 12 := .split 2 0x63723270 5 7 (-187146056203559) box30328_22_gram479 box30328_22_gram480
private theorem box30328_22_gram478_checked : box30328_22_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram477_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram478_run box30328_22_gram478_left_eq box30328_22_gram478_right_eq box30328_22_gram479_checked box30328_22_gram480_checked

private def box30328_22_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram477_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram487_run0 : Option (Grid 12) := box30328_22_gram487_run0Rows.map Grid.ofRows
private theorem box30328_22_gram487_run0_eq : (box30328_22_gram477_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram487_run0 := by decide +kernel

private theorem box30328_22_gram487_run : box30328_22_gram477_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram487_run0 :=
  box30328_22_gram487_run0_eq

def box30328_22_gram487 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram487_checked : box30328_22_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram477_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram487_run (by decide +kernel)

def box30328_22_gram477 : Tree 12 := .split 0 0x0 0 7 (139583736444561) box30328_22_gram478 box30328_22_gram487
private theorem box30328_22_gram477_checked : box30328_22_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram476_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram477_run box30328_22_gram477_left_eq box30328_22_gram477_right_eq box30328_22_gram478_checked box30328_22_gram487_checked

private def box30328_22_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram476_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram488_run0 : Option (Grid 12) := box30328_22_gram488_run0Rows.map Grid.ofRows
private theorem box30328_22_gram488_run0_eq : (box30328_22_gram476_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram488_run0 := by decide +kernel

private theorem box30328_22_gram488_run : box30328_22_gram476_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram488_run0 :=
  box30328_22_gram488_run0_eq

def box30328_22_gram488 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram488_checked : box30328_22_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram476_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram488_run (by decide +kernel)

def box30328_22_gram476 : Tree 12 := .split 0 0x0 0 5 (139583736444561) box30328_22_gram477 box30328_22_gram488
theorem box30328_22_gram476_checked : box30328_22_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram475_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram476_run box30328_22_gram476_left_eq box30328_22_gram476_right_eq box30328_22_gram477_checked box30328_22_gram488_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
