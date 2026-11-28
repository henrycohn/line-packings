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
private def box30328_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram207_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_2_gram208_run0 : Option (Grid 12) := box30328_2_gram208_run0Rows.map Grid.ofRows
private theorem box30328_2_gram208_run0_eq : (box30328_2_gram207_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_2_gram208_run0 := by decide +kernel

private theorem box30328_2_gram208_run : box30328_2_gram207_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_2_gram208_run0 :=
  box30328_2_gram208_run0_eq

private def box30328_2_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram208_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram208_left : Option (Grid 12) := box30328_2_gram208_leftRows.map Grid.ofRows
private theorem box30328_2_gram208_left_eq : splitChild? row30328Orientation.signs box30328_2_gram208_run0 0 0 0 5 (133219048460435) false = box30328_2_gram208_left := by decide +kernel

private def box30328_2_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram208_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram208_right : Option (Grid 12) := box30328_2_gram208_rightRows.map Grid.ofRows
private theorem box30328_2_gram208_right_eq : splitChild? row30328Orientation.signs box30328_2_gram208_run0 0 0 0 5 (133219048460435) true = box30328_2_gram208_right := by decide +kernel

private def box30328_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram208_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_2_gram209_run0 : Option (Grid 12) := box30328_2_gram209_run0Rows.map Grid.ofRows
private theorem box30328_2_gram209_run0_eq : (box30328_2_gram208_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_2_gram209_run0 := by decide +kernel

private theorem box30328_2_gram209_run : box30328_2_gram208_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_2_gram209_run0 :=
  box30328_2_gram209_run0_eq

private def box30328_2_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram209_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram209_left : Option (Grid 12) := box30328_2_gram209_leftRows.map Grid.ofRows
private theorem box30328_2_gram209_left_eq : splitChild? row30328Orientation.signs box30328_2_gram209_run0 0 0 0 7 (133219048460435) false = box30328_2_gram209_left := by decide +kernel

private def box30328_2_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram209_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram209_right : Option (Grid 12) := box30328_2_gram209_rightRows.map Grid.ofRows
private theorem box30328_2_gram209_right_eq : splitChild? row30328Orientation.signs box30328_2_gram209_run0 0 0 0 7 (133219048460435) true = box30328_2_gram209_right := by decide +kernel

private def box30328_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram209_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_2_gram210_run0 : Option (Grid 12) := box30328_2_gram210_run0Rows.map Grid.ofRows
private theorem box30328_2_gram210_run0_eq : (box30328_2_gram209_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_2_gram210_run0 := by decide +kernel

private theorem box30328_2_gram210_run : box30328_2_gram209_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_2_gram210_run0 :=
  box30328_2_gram210_run0_eq

private def box30328_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram210_run0 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram210_left : Option (Grid 12) := box30328_2_gram210_leftRows.map Grid.ofRows
private theorem box30328_2_gram210_left_eq : splitChild? row30328Orientation.signs box30328_2_gram210_run0 0 0 5 7 (-181319325623257) false = box30328_2_gram210_left := by decide +kernel

private def box30328_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram210_run0 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram210_right : Option (Grid 12) := box30328_2_gram210_rightRows.map Grid.ofRows
private theorem box30328_2_gram210_right_eq : splitChild? row30328Orientation.signs box30328_2_gram210_run0 0 0 5 7 (-181319325623257) true = box30328_2_gram210_right := by decide +kernel

private def box30328_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram210_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a0865063b853b765a2a372a072a6b0b370865072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75))).map Grid.toRows)
private def box30328_2_gram211_run0 : Option (Grid 12) := box30328_2_gram211_run0Rows.map Grid.ofRows
private theorem box30328_2_gram211_run0_eq : (box30328_2_gram210_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a0865063b853b765a2a372a072a6b0b370865072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75)) = box30328_2_gram211_run0 := by decide +kernel

private def box30328_2_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram211_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583))).map Grid.toRows)
private def box30328_2_gram211_run32 : Option (Grid 12) := box30328_2_gram211_run32Rows.map Grid.ofRows
private theorem box30328_2_gram211_run32_eq : (box30328_2_gram211_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583)) = box30328_2_gram211_run32 := by decide +kernel

private theorem box30328_2_gram211_run : box30328_2_gram210_left.bind (run row30328Orientation.signs 36 0x7063605263b865838653637265b032a0865063b853b765a2a372a072a6b0b370865072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75) = box30328_2_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7063605263b865838653637265b032a0865063b853b765a2a372a072a6b0b370865072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75 box30328_2_gram211_run0_eq (box30328_2_gram211_run32_eq)

def box30328_2_gram211 : Tree 12 := .close 36 0x7063605263b865838653637265b032a0865063b853b765a2a372a072a6b0b370865072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75
private theorem box30328_2_gram211_checked : box30328_2_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram211_run (by decide +kernel)

private def box30328_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram210_right.bind (run row30328Orientation.signs 32 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052b3a072a03270b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_2_gram212_run0 : Option (Grid 12) := box30328_2_gram212_run0Rows.map Grid.ofRows
private theorem box30328_2_gram212_run0_eq : (box30328_2_gram210_right.bind (run row30328Orientation.signs 32 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052b3a072a03270b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0)) = box30328_2_gram212_run0 := by decide +kernel

private def box30328_2_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram212_run0.bind (run row30328Orientation.signs 32 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b210))).map Grid.toRows)
private def box30328_2_gram212_run32 : Option (Grid 12) := box30328_2_gram212_run32Rows.map Grid.ofRows
private theorem box30328_2_gram212_run32_eq : (box30328_2_gram212_run0.bind (run row30328Orientation.signs 32 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b210)) = box30328_2_gram212_run32 := by decide +kernel

private def box30328_2_gram212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram212_run32.bind (run row30328Orientation.signs 16 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0))).map Grid.toRows)
private def box30328_2_gram212_run64 : Option (Grid 12) := box30328_2_gram212_run64Rows.map Grid.ofRows
private theorem box30328_2_gram212_run64_eq : (box30328_2_gram212_run32.bind (run row30328Orientation.signs 16 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0)) = box30328_2_gram212_run64 := by decide +kernel

private theorem box30328_2_gram212_run : box30328_2_gram210_right.bind (run row30328Orientation.signs 80 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052b3a072a03270b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0) = box30328_2_gram212_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052b3a072a03270b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0 box30328_2_gram212_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b210 box30328_2_gram212_run32_eq (box30328_2_gram212_run64_eq))

def box30328_2_gram212 : Tree 12 := .close 80 0x653263b8658386b086a05320321063b8a8538053a672a3726372a0726072a8b0865031503210a8b731b772b580738753b25071305320321053b731b771a5b073a0726072a051a1b071b072a0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052b3a072a03270b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0
private theorem box30328_2_gram212_checked : box30328_2_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram212_run (by decide +kernel)

def box30328_2_gram210 : Tree 12 := .split 12 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-181319325623257) box30328_2_gram211 box30328_2_gram212
private theorem box30328_2_gram210_checked : box30328_2_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram209_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram210_run box30328_2_gram210_left_eq box30328_2_gram210_right_eq box30328_2_gram211_checked box30328_2_gram212_checked

private def box30328_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram209_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08380736073605287b0b3a08650873063b880b6b07360736572b052b3a08650b21063b8b073a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_2_gram213_run0 : Option (Grid 12) := box30328_2_gram213_run0Rows.map Grid.ofRows
private theorem box30328_2_gram213_run0_eq : (box30328_2_gram209_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08380736073605287b0b3a08650873063b880b6b07360736572b052b3a08650b21063b8b073a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230)) = box30328_2_gram213_run0 := by decide +kernel

private def box30328_2_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram213_run0.bind (run row30328Orientation.signs 10 0x60b8b08780b6b08380736073605287b0b3a08650))).map Grid.toRows)
private def box30328_2_gram213_run32 : Option (Grid 12) := box30328_2_gram213_run32Rows.map Grid.ofRows
private theorem box30328_2_gram213_run32_eq : (box30328_2_gram213_run0.bind (run row30328Orientation.signs 10 0x60b8b08780b6b08380736073605287b0b3a08650)) = box30328_2_gram213_run32 := by decide +kernel

private theorem box30328_2_gram213_run : box30328_2_gram209_right.bind (run row30328Orientation.signs 42 0x60b8b08780b6b08380736073605287b0b3a08650873063b880b6b07360736572b052b3a08650b21063b8b073a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230) = box30328_2_gram213_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x60b8b08780b6b08380736073605287b0b3a08650873063b880b6b07360736572b052b3a08650b21063b8b073a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230 box30328_2_gram213_run0_eq (box30328_2_gram213_run32_eq)

def box30328_2_gram213 : Tree 12 := .close 42 0x60b8b08780b6b08380736073605287b0b3a08650873063b880b6b07360736572b052b3a08650b21063b8b073a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a0726072327072507230
private theorem box30328_2_gram213_checked : box30328_2_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram213_run (by decide +kernel)

def box30328_2_gram209 : Tree 12 := .split 3 0x3120b0522150 0 7 (133219048460435) box30328_2_gram210 box30328_2_gram213
private theorem box30328_2_gram209_checked : box30328_2_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram209_run box30328_2_gram209_left_eq box30328_2_gram209_right_eq box30328_2_gram210_checked box30328_2_gram213_checked

private def box30328_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram208_right.bind (run row30328Orientation.signs 3 0xb0a561522150))).map Grid.toRows)
private def box30328_2_gram214_run0 : Option (Grid 12) := box30328_2_gram214_run0Rows.map Grid.ofRows
private theorem box30328_2_gram214_run0_eq : (box30328_2_gram208_right.bind (run row30328Orientation.signs 3 0xb0a561522150)) = box30328_2_gram214_run0 := by decide +kernel

private theorem box30328_2_gram214_run : box30328_2_gram208_right.bind (run row30328Orientation.signs 3 0xb0a561522150) = box30328_2_gram214_run0 :=
  box30328_2_gram214_run0_eq

private def box30328_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram214_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram214_left : Option (Grid 12) := box30328_2_gram214_leftRows.map Grid.ofRows
private theorem box30328_2_gram214_left_eq : splitChild? row30328Orientation.signs box30328_2_gram214_run0 0 0 0 7 (133219048460435) false = box30328_2_gram214_left := by decide +kernel

private def box30328_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram214_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram214_right : Option (Grid 12) := box30328_2_gram214_rightRows.map Grid.ofRows
private theorem box30328_2_gram214_right_eq : splitChild? row30328Orientation.signs box30328_2_gram214_run0 0 0 0 7 (133219048460435) true = box30328_2_gram214_right := by decide +kernel

private def box30328_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram214_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a0a0b5b05232707250))).map Grid.toRows)
private def box30328_2_gram215_run0 : Option (Grid 12) := box30328_2_gram215_run0Rows.map Grid.ofRows
private theorem box30328_2_gram215_run0_eq : (box30328_2_gram214_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a0a0b5b05232707250)) = box30328_2_gram215_run0 := by decide +kernel

private theorem box30328_2_gram215_run : box30328_2_gram214_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a0a0b5b05232707250) = box30328_2_gram215_run0 :=
  box30328_2_gram215_run0_eq

private def box30328_2_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram215_run0 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram215_left : Option (Grid 12) := box30328_2_gram215_leftRows.map Grid.ofRows
private theorem box30328_2_gram215_left_eq : splitChild? row30328Orientation.signs box30328_2_gram215_run0 0 0 5 7 (-181319325623257) false = box30328_2_gram215_left := by decide +kernel

private def box30328_2_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram215_run0 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram215_right : Option (Grid 12) := box30328_2_gram215_rightRows.map Grid.ofRows
private theorem box30328_2_gram215_right_eq : splitChild? row30328Orientation.signs box30328_2_gram215_run0 0 0 5 7 (-181319325623257) true = box30328_2_gram215_right := by decide +kernel

private def box30328_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram215_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram216_run0 : Option (Grid 12) := box30328_2_gram216_run0Rows.map Grid.ofRows
private theorem box30328_2_gram216_run0_eq : (box30328_2_gram215_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram216_run0 := by decide +kernel

private theorem box30328_2_gram216_run : box30328_2_gram215_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram216_run0 :=
  box30328_2_gram216_run0_eq

def box30328_2_gram216 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram216_checked : box30328_2_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram216_run (by decide +kernel)

private def box30328_2_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram215_right.bind (run row30328Orientation.signs 32 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5b2a032a0b37071a5b073a672a372b052a051a1b0b3a0b2a072a032a0a0b5b073b3a2a372b052a051a1b0b2a072a032a0a0b5b0a5ba75a372b052b2a072a032a0))).map Grid.toRows)
private def box30328_2_gram217_run0 : Option (Grid 12) := box30328_2_gram217_run0Rows.map Grid.ofRows
private theorem box30328_2_gram217_run0_eq : (box30328_2_gram215_right.bind (run row30328Orientation.signs 32 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5b2a032a0b37071a5b073a672a372b052a051a1b0b3a0b2a072a032a0a0b5b073b3a2a372b052a051a1b0b2a072a032a0a0b5b0a5ba75a372b052b2a072a032a0)) = box30328_2_gram217_run0 := by decide +kernel

private def box30328_2_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram217_run0.bind (run row30328Orientation.signs 11 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5))).map Grid.toRows)
private def box30328_2_gram217_run32 : Option (Grid 12) := box30328_2_gram217_run32Rows.map Grid.ofRows
private theorem box30328_2_gram217_run32_eq : (box30328_2_gram217_run0.bind (run row30328Orientation.signs 11 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5)) = box30328_2_gram217_run32 := by decide +kernel

private theorem box30328_2_gram217_run : box30328_2_gram215_right.bind (run row30328Orientation.signs 43 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5b2a032a0b37071a5b073a672a372b052a051a1b0b3a0b2a072a032a0a0b5b073b3a2a372b052a051a1b0b2a072a032a0a0b5b0a5ba75a372b052b2a072a032a0) = box30328_2_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5b2a032a0b37071a5b073a672a372b052a051a1b0b3a0b2a072a032a0a0b5b073b3a2a372b052a051a1b0b2a072a032a0a0b5b0a5ba75a372b052b2a072a032a0 box30328_2_gram217_run0_eq (box30328_2_gram217_run32_eq)

private def box30328_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram217_run32 0 0 0 5 (145072879883514) false).map Grid.toRows)
private def box30328_2_gram217_left : Option (Grid 12) := box30328_2_gram217_leftRows.map Grid.ofRows
private theorem box30328_2_gram217_left_eq : splitChild? row30328Orientation.signs box30328_2_gram217_run32 0 0 0 5 (145072879883514) false = box30328_2_gram217_left := by decide +kernel

private def box30328_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram217_run32 0 0 0 5 (145072879883514) true).map Grid.toRows)
private def box30328_2_gram217_right : Option (Grid 12) := box30328_2_gram217_rightRows.map Grid.ofRows
private theorem box30328_2_gram217_right_eq : splitChild? row30328Orientation.signs box30328_2_gram217_run32 0 0 0 5 (145072879883514) true = box30328_2_gram217_right := by decide +kernel

private def box30328_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram217_left.bind (run row30328Orientation.signs 23 0x80738762805282b6825386a032a05310a853a3726052a8b072a032a03120a8b7a0b580738753b052a05121505310))).map Grid.toRows)
private def box30328_2_gram218_run0 : Option (Grid 12) := box30328_2_gram218_run0Rows.map Grid.ofRows
private theorem box30328_2_gram218_run0_eq : (box30328_2_gram217_left.bind (run row30328Orientation.signs 23 0x80738762805282b6825386a032a05310a853a3726052a8b072a032a03120a8b7a0b580738753b052a05121505310)) = box30328_2_gram218_run0 := by decide +kernel

private theorem box30328_2_gram218_run : box30328_2_gram217_left.bind (run row30328Orientation.signs 23 0x80738762805282b6825386a032a05310a853a3726052a8b072a032a03120a8b7a0b580738753b052a05121505310) = box30328_2_gram218_run0 :=
  box30328_2_gram218_run0_eq

def box30328_2_gram218 : Tree 12 := .close 23 0x80738762805282b6825386a032a05310a853a3726052a8b072a032a03120a8b7a0b580738753b052a05121505310
private theorem box30328_2_gram218_checked : box30328_2_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram217_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram218_run (by decide +kernel)

private def box30328_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram217_right.bind (run row30328Orientation.signs 32 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372b0526052a051a1b061b065a0b3a0b2a032a053b792a672b5a0b5b0a5a253a372b052a051a6b0a1b0b3a0b2a032a04210a0b5b0a5b0526052a051405121505310))).map Grid.toRows)
private def box30328_2_gram219_run0 : Option (Grid 12) := box30328_2_gram219_run0Rows.map Grid.ofRows
private theorem box30328_2_gram219_run0_eq : (box30328_2_gram217_right.bind (run row30328Orientation.signs 32 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372b0526052a051a1b061b065a0b3a0b2a032a053b792a672b5a0b5b0a5a253a372b052a051a6b0a1b0b3a0b2a032a04210a0b5b0a5b0526052a051405121505310)) = box30328_2_gram219_run0 := by decide +kernel

private def box30328_2_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram219_run0.bind (run row30328Orientation.signs 32 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372))).map Grid.toRows)
private def box30328_2_gram219_run32 : Option (Grid 12) := box30328_2_gram219_run32Rows.map Grid.ofRows
private theorem box30328_2_gram219_run32_eq : (box30328_2_gram219_run0.bind (run row30328Orientation.signs 32 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372)) = box30328_2_gram219_run32 := by decide +kernel

private def box30328_2_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram219_run32.bind (run row30328Orientation.signs 7 0x716474a2647261727462a4327432))).map Grid.toRows)
private def box30328_2_gram219_run64 : Option (Grid 12) := box30328_2_gram219_run64Rows.map Grid.ofRows
private theorem box30328_2_gram219_run64_eq : (box30328_2_gram219_run32.bind (run row30328Orientation.signs 7 0x716474a2647261727462a4327432)) = box30328_2_gram219_run64 := by decide +kernel

private theorem box30328_2_gram219_run : box30328_2_gram217_right.bind (run row30328Orientation.signs 71 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372b0526052a051a1b061b065a0b3a0b2a032a053b792a672b5a0b5b0a5a253a372b052a051a6b0a1b0b3a0b2a032a04210a0b5b0a5b0526052a051405121505310) = box30328_2_gram219_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372b0526052a051a1b061b065a0b3a0b2a032a053b792a672b5a0b5b0a5a253a372b052a051a6b0a1b0b3a0b2a032a04210a0b5b0a5b0526052a051405121505310 box30328_2_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372 box30328_2_gram219_run32_eq (box30328_2_gram219_run64_eq))

def box30328_2_gram219 : Tree 12 := .close 71 0x716474a2647261727462a432743242a14231743064a942a943b8b483a25343a231a2a372a432b3a032a042a992a672b5a253a672a372a432a6b0b2a032a043b853b7429672b5a0b571a5a253a372b0526052a051a1b061b065a0b3a0b2a032a053b792a672b5a0b5b0a5a253a372b052a051a6b0a1b0b3a0b2a032a04210a0b5b0a5b0526052a051405121505310
private theorem box30328_2_gram219_checked : box30328_2_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram219_run (by decide +kernel)

def box30328_2_gram217 : Tree 12 := .split 43 0x657272b5a3723172a1b0b2a032a0823053b772b5a0b5b2a032a0b37071a5b073a672a372b052a051a1b0b3a0b2a072a032a0a0b5b073b3a2a372b052a051a1b0b2a072a032a0a0b5b0a5ba75a372b052b2a072a032a0 0 5 (145072879883514) box30328_2_gram218 box30328_2_gram219
private theorem box30328_2_gram217_checked : box30328_2_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram217_run box30328_2_gram217_left_eq box30328_2_gram217_right_eq box30328_2_gram218_checked box30328_2_gram219_checked

def box30328_2_gram215 : Tree 12 := .split 19 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a0a0b5b05232707250 5 7 (-181319325623257) box30328_2_gram216 box30328_2_gram217
private theorem box30328_2_gram215_checked : box30328_2_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram214_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram215_run box30328_2_gram215_left_eq box30328_2_gram215_right_eq box30328_2_gram216_checked box30328_2_gram217_checked

private def box30328_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram214_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram220_run0 : Option (Grid 12) := box30328_2_gram220_run0Rows.map Grid.ofRows
private theorem box30328_2_gram220_run0_eq : (box30328_2_gram214_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram220_run0 := by decide +kernel

private theorem box30328_2_gram220_run : box30328_2_gram214_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram220_run0 :=
  box30328_2_gram220_run0_eq

def box30328_2_gram220 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram220_checked : box30328_2_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram220_run (by decide +kernel)

def box30328_2_gram214 : Tree 12 := .split 3 0xb0a561522150 0 7 (133219048460435) box30328_2_gram215 box30328_2_gram220
private theorem box30328_2_gram214_checked : box30328_2_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram214_run box30328_2_gram214_left_eq box30328_2_gram214_right_eq box30328_2_gram215_checked box30328_2_gram220_checked

def box30328_2_gram208 : Tree 12 := .split 2 0xb2a5ba75 0 5 (133219048460435) box30328_2_gram209 box30328_2_gram214
theorem box30328_2_gram208_checked : box30328_2_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram208_run box30328_2_gram208_left_eq box30328_2_gram208_right_eq box30328_2_gram209_checked box30328_2_gram214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
