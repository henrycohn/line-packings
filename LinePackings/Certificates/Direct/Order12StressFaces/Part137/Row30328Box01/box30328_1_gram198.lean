module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram197_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_1_gram198_run0 : Option (Grid 12) := box30328_1_gram198_run0Rows.map Grid.ofRows
private theorem box30328_1_gram198_run0_eq : (box30328_1_gram197_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_1_gram198_run0 := by decide +kernel

private theorem box30328_1_gram198_run : box30328_1_gram197_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_1_gram198_run0 :=
  box30328_1_gram198_run0_eq

private def box30328_1_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram198_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram198_left : Option (Grid 12) := box30328_1_gram198_leftRows.map Grid.ofRows
private theorem box30328_1_gram198_left_eq : splitChild? row30328Orientation.signs box30328_1_gram198_run0 0 0 0 5 (132902723294452) false = box30328_1_gram198_left := by decide +kernel

private def box30328_1_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram198_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram198_right : Option (Grid 12) := box30328_1_gram198_rightRows.map Grid.ofRows
private theorem box30328_1_gram198_right_eq : splitChild? row30328Orientation.signs box30328_1_gram198_run0 0 0 0 5 (132902723294452) true = box30328_1_gram198_right := by decide +kernel

private def box30328_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram198_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_1_gram199_run0 : Option (Grid 12) := box30328_1_gram199_run0Rows.map Grid.ofRows
private theorem box30328_1_gram199_run0_eq : (box30328_1_gram198_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_1_gram199_run0 := by decide +kernel

private theorem box30328_1_gram199_run : box30328_1_gram198_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_1_gram199_run0 :=
  box30328_1_gram199_run0_eq

private def box30328_1_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram199_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram199_left : Option (Grid 12) := box30328_1_gram199_leftRows.map Grid.ofRows
private theorem box30328_1_gram199_left_eq : splitChild? row30328Orientation.signs box30328_1_gram199_run0 0 0 0 7 (132902723294452) false = box30328_1_gram199_left := by decide +kernel

private def box30328_1_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram199_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram199_right : Option (Grid 12) := box30328_1_gram199_rightRows.map Grid.ofRows
private theorem box30328_1_gram199_right_eq : splitChild? row30328Orientation.signs box30328_1_gram199_run0 0 0 0 7 (132902723294452) true = box30328_1_gram199_right := by decide +kernel

private def box30328_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram199_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_1_gram200_run0 : Option (Grid 12) := box30328_1_gram200_run0Rows.map Grid.ofRows
private theorem box30328_1_gram200_run0_eq : (box30328_1_gram199_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_1_gram200_run0 := by decide +kernel

private theorem box30328_1_gram200_run : box30328_1_gram199_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_1_gram200_run0 :=
  box30328_1_gram200_run0_eq

private def box30328_1_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram200_run0 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram200_left : Option (Grid 12) := box30328_1_gram200_leftRows.map Grid.ofRows
private theorem box30328_1_gram200_left_eq : splitChild? row30328Orientation.signs box30328_1_gram200_run0 0 0 5 7 (-181046125739699) false = box30328_1_gram200_left := by decide +kernel

private def box30328_1_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram200_run0 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram200_right : Option (Grid 12) := box30328_1_gram200_rightRows.map Grid.ofRows
private theorem box30328_1_gram200_right_eq : splitChild? row30328Orientation.signs box30328_1_gram200_run0 0 0 5 7 (-181046125739699) true = box30328_1_gram200_right := by decide +kernel

private def box30328_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram200_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b08650321063b853b765a26072a6b0b370865031b772b571a5b073b0526052a051a1b0b3a0b210b073b3a26572a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram201_run0 : Option (Grid 12) := box30328_1_gram201_run0Rows.map Grid.ofRows
private theorem box30328_1_gram201_run0_eq : (box30328_1_gram200_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b08650321063b853b765a26072a6b0b370865031b772b571a5b073b0526052a051a1b0b3a0b210b073b3a26572a372a072b052327072b5b2a5ba75)) = box30328_1_gram201_run0 := by decide +kernel

private def box30328_1_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram201_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583))).map Grid.toRows)
private def box30328_1_gram201_run32 : Option (Grid 12) := box30328_1_gram201_run32Rows.map Grid.ofRows
private theorem box30328_1_gram201_run32_eq : (box30328_1_gram201_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583)) = box30328_1_gram201_run32 := by decide +kernel

private theorem box30328_1_gram201_run : box30328_1_gram200_left.bind (run row30328Orientation.signs 36 0x7063605263b865838653637265b08650321063b853b765a26072a6b0b370865031b772b571a5b073b0526052a051a1b0b3a0b210b073b3a26572a372a072b052327072b5b2a5ba75) = box30328_1_gram201_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7063605263b865838653637265b08650321063b853b765a26072a6b0b370865031b772b571a5b073b0526052a051a1b0b3a0b210b073b3a26572a372a072b052327072b5b2a5ba75 box30328_1_gram201_run0_eq (box30328_1_gram201_run32_eq)

def box30328_1_gram201 : Tree 12 := .close 36 0x7063605263b865838653637265b08650321063b853b765a26072a6b0b370865031b772b571a5b073b0526052a051a1b0b3a0b210b073b3a26572a372a072b052327072b5b2a5ba75
private theorem box30328_1_gram201_checked : box30328_1_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram201_run (by decide +kernel)

private def box30328_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram200_right.bind (run row30328Orientation.signs 32 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0b3a0b073a372a072b052a051a1b0b3a072a032a0b210b073a372a072b052b3a072a0b21071a5b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_1_gram202_run0 : Option (Grid 12) := box30328_1_gram202_run0Rows.map Grid.ofRows
private theorem box30328_1_gram202_run0_eq : (box30328_1_gram200_right.bind (run row30328Orientation.signs 32 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0b3a0b073a372a072b052a051a1b0b3a072a032a0b210b073a372a072b052b3a072a0b21071a5b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0)) = box30328_1_gram202_run0 := by decide +kernel

private def box30328_1_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram202_run0.bind (run row30328Orientation.signs 32 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0))).map Grid.toRows)
private def box30328_1_gram202_run32 : Option (Grid 12) := box30328_1_gram202_run32Rows.map Grid.ofRows
private theorem box30328_1_gram202_run32_eq : (box30328_1_gram202_run0.bind (run row30328Orientation.signs 32 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0)) = box30328_1_gram202_run32 := by decide +kernel

private theorem box30328_1_gram202_run : box30328_1_gram200_right.bind (run row30328Orientation.signs 64 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0b3a0b073a372a072b052a051a1b0b3a072a032a0b210b073a372a072b052b3a072a0b21071a5b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0) = box30328_1_gram202_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0b3a0b073a372a072b052a051a1b0b3a072a032a0b210b073a372a072b052b3a072a0b21071a5b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0 box30328_1_gram202_run0_eq (box30328_1_gram202_run32_eq)

def box30328_1_gram202 : Tree 12 := .close 64 0x807387628052873282b6825386505320321080536572607231505320321053b731b772b580738753b250823071305320b310321053b731b771a5b073a1b071b0b3a0b073a372a072b052a051a1b0b3a072a032a0b210b073a372a072b052b3a072a0b21071a5b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0
private theorem box30328_1_gram202_checked : box30328_1_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram202_run (by decide +kernel)

def box30328_1_gram200 : Tree 12 := .split 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-181046125739699) box30328_1_gram201 box30328_1_gram202
private theorem box30328_1_gram200_checked : box30328_1_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram200_run box30328_1_gram200_left_eq box30328_1_gram200_right_eq box30328_1_gram201_checked box30328_1_gram202_checked

private def box30328_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram199_right.bind (run row30328Orientation.signs 32 0x80b6b08380736073b05287b0b3a08650b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_1_gram203_run0 : Option (Grid 12) := box30328_1_gram203_run0Rows.map Grid.ofRows
private theorem box30328_1_gram203_run0_eq : (box30328_1_gram199_right.bind (run row30328Orientation.signs 32 0x80b6b08380736073b05287b0b3a08650b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230)) = box30328_1_gram203_run0 := by decide +kernel

private def box30328_1_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram203_run0.bind (run row30328Orientation.signs 9 0x80b6b08380736073b05287b0b3a08650b210))).map Grid.toRows)
private def box30328_1_gram203_run32 : Option (Grid 12) := box30328_1_gram203_run32Rows.map Grid.ofRows
private theorem box30328_1_gram203_run32_eq : (box30328_1_gram203_run0.bind (run row30328Orientation.signs 9 0x80b6b08380736073b05287b0b3a08650b210)) = box30328_1_gram203_run32 := by decide +kernel

private theorem box30328_1_gram203_run : box30328_1_gram199_right.bind (run row30328Orientation.signs 41 0x80b6b08380736073b05287b0b3a08650b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230) = box30328_1_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x80b6b08380736073b05287b0b3a08650b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230 box30328_1_gram203_run0_eq (box30328_1_gram203_run32_eq)

def box30328_1_gram203 : Tree 12 := .close 41 0x80b6b08380736073b05287b0b3a08650b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230
private theorem box30328_1_gram203_checked : box30328_1_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram203_run (by decide +kernel)

def box30328_1_gram199 : Tree 12 := .split 3 0x3120b0522150 0 7 (132902723294452) box30328_1_gram200 box30328_1_gram203
private theorem box30328_1_gram199_checked : box30328_1_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram199_run box30328_1_gram199_left_eq box30328_1_gram199_right_eq box30328_1_gram200_checked box30328_1_gram203_checked

private def box30328_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram198_right.bind (run row30328Orientation.signs 5 0xa0b5b0a56152b0522150))).map Grid.toRows)
private def box30328_1_gram204_run0 : Option (Grid 12) := box30328_1_gram204_run0Rows.map Grid.ofRows
private theorem box30328_1_gram204_run0_eq : (box30328_1_gram198_right.bind (run row30328Orientation.signs 5 0xa0b5b0a56152b0522150)) = box30328_1_gram204_run0 := by decide +kernel

private theorem box30328_1_gram204_run : box30328_1_gram198_right.bind (run row30328Orientation.signs 5 0xa0b5b0a56152b0522150) = box30328_1_gram204_run0 :=
  box30328_1_gram204_run0_eq

private def box30328_1_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram204_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram204_left : Option (Grid 12) := box30328_1_gram204_leftRows.map Grid.ofRows
private theorem box30328_1_gram204_left_eq : splitChild? row30328Orientation.signs box30328_1_gram204_run0 0 0 0 7 (132902723294452) false = box30328_1_gram204_left := by decide +kernel

private def box30328_1_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram204_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram204_right : Option (Grid 12) := box30328_1_gram204_rightRows.map Grid.ofRows
private theorem box30328_1_gram204_right_eq : splitChild? row30328Orientation.signs box30328_1_gram204_run0 0 0 0 7 (132902723294452) true = box30328_1_gram204_right := by decide +kernel

private def box30328_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram204_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032707250))).map Grid.toRows)
private def box30328_1_gram205_run0 : Option (Grid 12) := box30328_1_gram205_run0Rows.map Grid.ofRows
private theorem box30328_1_gram205_run0_eq : (box30328_1_gram204_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032707250)) = box30328_1_gram205_run0 := by decide +kernel

private def box30328_1_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram205_run0.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5))).map Grid.toRows)
private def box30328_1_gram205_run32 : Option (Grid 12) := box30328_1_gram205_run32Rows.map Grid.ofRows
private theorem box30328_1_gram205_run32_eq : (box30328_1_gram205_run0.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5)) = box30328_1_gram205_run32 := by decide +kernel

private def box30328_1_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram205_run32.bind (run row30328Orientation.signs 18 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372))).map Grid.toRows)
private def box30328_1_gram205_run64 : Option (Grid 12) := box30328_1_gram205_run64Rows.map Grid.ofRows
private theorem box30328_1_gram205_run64_eq : (box30328_1_gram205_run32.bind (run row30328Orientation.signs 18 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372)) = box30328_1_gram205_run64 := by decide +kernel

private theorem box30328_1_gram205_run : box30328_1_gram204_left.bind (run row30328Orientation.signs 82 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032707250) = box30328_1_gram205_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032707250 box30328_1_gram205_run0_eq (run_from_eq row30328Orientation.signs 32 18 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5 box30328_1_gram205_run32_eq (box30328_1_gram205_run64_eq))

private def box30328_1_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram205_run64 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram205_left : Option (Grid 12) := box30328_1_gram205_leftRows.map Grid.ofRows
private theorem box30328_1_gram205_left_eq : splitChild? row30328Orientation.signs box30328_1_gram205_run64 0 0 5 7 (-181046125739699) false = box30328_1_gram205_left := by decide +kernel

private def box30328_1_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram205_run64 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram205_right : Option (Grid 12) := box30328_1_gram205_rightRows.map Grid.ofRows
private theorem box30328_1_gram205_right_eq : splitChild? row30328Orientation.signs box30328_1_gram205_run64 0 0 5 7 (-181046125739699) true = box30328_1_gram205_right := by decide +kernel

private def box30328_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram205_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram206_run0 : Option (Grid 12) := box30328_1_gram206_run0Rows.map Grid.ofRows
private theorem box30328_1_gram206_run0_eq : (box30328_1_gram205_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram206_run0 := by decide +kernel

private theorem box30328_1_gram206_run : box30328_1_gram205_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram206_run0 :=
  box30328_1_gram206_run0_eq

def box30328_1_gram206 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram206_checked : box30328_1_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram206_run (by decide +kernel)

private def box30328_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram205_right.bind (run row30328Orientation.signs 32 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5a0b5b073a672a372b05274b1a051a1b071b0b3a0b2a072a032a0a0b571a5b073b3a2a372b052a051a1b0b2a072a032a0a0b5ba75b073a372b052b3a0b2a032a0))).map Grid.toRows)
private def box30328_1_gram207_run0 : Option (Grid 12) := box30328_1_gram207_run0Rows.map Grid.ofRows
private theorem box30328_1_gram207_run0_eq : (box30328_1_gram205_right.bind (run row30328Orientation.signs 32 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5a0b5b073a672a372b05274b1a051a1b071b0b3a0b2a072a032a0a0b571a5b073b3a2a372b052a051a1b0b2a072a032a0a0b5ba75b073a372b052b3a0b2a032a0)) = box30328_1_gram207_run0 := by decide +kernel

private def box30328_1_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram207_run0.bind (run row30328Orientation.signs 31 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5))).map Grid.toRows)
private def box30328_1_gram207_run32 : Option (Grid 12) := box30328_1_gram207_run32Rows.map Grid.ofRows
private theorem box30328_1_gram207_run32_eq : (box30328_1_gram207_run0.bind (run row30328Orientation.signs 31 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5)) = box30328_1_gram207_run32 := by decide +kernel

private theorem box30328_1_gram207_run : box30328_1_gram205_right.bind (run row30328Orientation.signs 63 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5a0b5b073a672a372b05274b1a051a1b071b0b3a0b2a072a032a0a0b571a5b073b3a2a372b052a051a1b0b2a072a032a0a0b5ba75b073a372b052b3a0b2a032a0) = box30328_1_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5a0b5b073a672a372b05274b1a051a1b071b0b3a0b2a072a032a0a0b571a5b073b3a2a372b052a051a1b0b2a072a032a0a0b5ba75b073a372b052b3a0b2a032a0 box30328_1_gram207_run0_eq (box30328_1_gram207_run32_eq)

private def box30328_1_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram207_run32 0 0 0 5 (144778489252951) false).map Grid.toRows)
private def box30328_1_gram207_left : Option (Grid 12) := box30328_1_gram207_leftRows.map Grid.ofRows
private theorem box30328_1_gram207_left_eq : splitChild? row30328Orientation.signs box30328_1_gram207_run32 0 0 0 5 (144778489252951) false = box30328_1_gram207_left := by decide +kernel

private def box30328_1_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram207_run32 0 0 0 5 (144778489252951) true).map Grid.toRows)
private def box30328_1_gram207_right : Option (Grid 12) := box30328_1_gram207_rightRows.map Grid.ofRows
private theorem box30328_1_gram207_right_eq : splitChild? row30328Orientation.signs box30328_1_gram207_run32 0 0 0 5 (144778489252951) true = box30328_1_gram207_right := by decide +kernel

private def box30328_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram207_left.bind (run row30328Orientation.signs 18 0x80738762805272a082b686a0a8538253a8b03210a8b7a0b580738753b052a05121505310))).map Grid.toRows)
private def box30328_1_gram208_run0 : Option (Grid 12) := box30328_1_gram208_run0Rows.map Grid.ofRows
private theorem box30328_1_gram208_run0_eq : (box30328_1_gram207_left.bind (run row30328Orientation.signs 18 0x80738762805272a082b686a0a8538253a8b03210a8b7a0b580738753b052a05121505310)) = box30328_1_gram208_run0 := by decide +kernel

private theorem box30328_1_gram208_run : box30328_1_gram207_left.bind (run row30328Orientation.signs 18 0x80738762805272a082b686a0a8538253a8b03210a8b7a0b580738753b052a05121505310) = box30328_1_gram208_run0 :=
  box30328_1_gram208_run0_eq

def box30328_1_gram208 : Tree 12 := .close 18 0x80738762805272a082b686a0a8538253a8b03210a8b7a0b580738753b052a05121505310
private theorem box30328_1_gram208_checked : box30328_1_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram208_run (by decide +kernel)

private def box30328_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram207_right.bind (run row30328Orientation.signs 32 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a4326571a051a6b065b0a1b061b0b3a0b2a032a04210a0b5a2536172b0526052a051215065205310))).map Grid.toRows)
private def box30328_1_gram209_run0 : Option (Grid 12) := box30328_1_gram209_run0Rows.map Grid.ofRows
private theorem box30328_1_gram209_run0_eq : (box30328_1_gram207_right.bind (run row30328Orientation.signs 32 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a4326571a051a6b065b0a1b061b0b3a0b2a032a04210a0b5a2536172b0526052a051215065205310)) = box30328_1_gram209_run0 := by decide +kernel

private def box30328_1_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram209_run0.bind (run row30328Orientation.signs 32 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0))).map Grid.toRows)
private def box30328_1_gram209_run32 : Option (Grid 12) := box30328_1_gram209_run32Rows.map Grid.ofRows
private theorem box30328_1_gram209_run32_eq : (box30328_1_gram209_run0.bind (run row30328Orientation.signs 32 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0)) = box30328_1_gram209_run32 := by decide +kernel

private def box30328_1_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram209_run32.bind (run row30328Orientation.signs 14 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a6))).map Grid.toRows)
private def box30328_1_gram209_run64 : Option (Grid 12) := box30328_1_gram209_run64Rows.map Grid.ofRows
private theorem box30328_1_gram209_run64_eq : (box30328_1_gram209_run32.bind (run row30328Orientation.signs 14 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a6)) = box30328_1_gram209_run64 := by decide +kernel

private theorem box30328_1_gram209_run : box30328_1_gram207_right.bind (run row30328Orientation.signs 78 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a4326571a051a6b065b0a1b061b0b3a0b2a032a04210a0b5a2536172b0526052a051215065205310) = box30328_1_gram209_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a4326571a051a6b065b0a1b061b0b3a0b2a032a04210a0b5a2536172b0526052a051215065205310 box30328_1_gram209_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0 box30328_1_gram209_run32_eq (box30328_1_gram209_run64_eq))

def box30328_1_gram209 : Tree 12 := .close 78 0x42104276407672b574a26052a432405165b0b2a0421064a942a992a672b5a0b5a253a672a372b0526052a43254a14051a6b065b0b2a032a042a953b792a672b5a0b5b0a5a253a672a372b0526052a43254a1a051a6b065b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a4326571a051a6b065b0a1b061b0b3a0b2a032a04210a0b5a2536172b0526052a051215065205310
private theorem box30328_1_gram209_checked : box30328_1_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram209_run (by decide +kernel)

def box30328_1_gram207 : Tree 12 := .split 63 0x43b832a0a37232a04296a37232a092a6a372a6b0b3a032a072b56572a3726072a1b0b2a031708230713053b772b5a0b53172b052a051a1b0b2a032a072b5a0b5b073a672a372b05274b1a051a1b071b0b3a0b2a072a032a0a0b571a5b073b3a2a372b052a051a1b0b2a072a032a0a0b5ba75b073a372b052b3a0b2a032a0 0 5 (144778489252951) box30328_1_gram208 box30328_1_gram209
private theorem box30328_1_gram207_checked : box30328_1_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram207_run box30328_1_gram207_left_eq box30328_1_gram207_right_eq box30328_1_gram208_checked box30328_1_gram209_checked

def box30328_1_gram205 : Tree 12 := .split 82 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032707250 5 7 (-181046125739699) box30328_1_gram206 box30328_1_gram207
private theorem box30328_1_gram205_checked : box30328_1_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram205_run box30328_1_gram205_left_eq box30328_1_gram205_right_eq box30328_1_gram206_checked box30328_1_gram207_checked

private def box30328_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram204_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram210_run0 : Option (Grid 12) := box30328_1_gram210_run0Rows.map Grid.ofRows
private theorem box30328_1_gram210_run0_eq : (box30328_1_gram204_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram210_run0 := by decide +kernel

private theorem box30328_1_gram210_run : box30328_1_gram204_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram210_run0 :=
  box30328_1_gram210_run0_eq

def box30328_1_gram210 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram210_checked : box30328_1_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram210_run (by decide +kernel)

def box30328_1_gram204 : Tree 12 := .split 5 0xa0b5b0a56152b0522150 0 7 (132902723294452) box30328_1_gram205 box30328_1_gram210
private theorem box30328_1_gram204_checked : box30328_1_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram204_run box30328_1_gram204_left_eq box30328_1_gram204_right_eq box30328_1_gram205_checked box30328_1_gram210_checked

def box30328_1_gram198 : Tree 12 := .split 2 0xb2a5ba75 0 5 (132902723294452) box30328_1_gram199 box30328_1_gram204
theorem box30328_1_gram198_checked : box30328_1_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram198_run box30328_1_gram198_left_eq box30328_1_gram198_right_eq box30328_1_gram199_checked box30328_1_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
