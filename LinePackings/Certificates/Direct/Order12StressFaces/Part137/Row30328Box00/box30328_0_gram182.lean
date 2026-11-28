module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram181_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_0_gram182_run0 : Option (Grid 12) := box30328_0_gram182_run0Rows.map Grid.ofRows
private theorem box30328_0_gram182_run0_eq : (box30328_0_gram181_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_0_gram182_run0 := by decide +kernel

private theorem box30328_0_gram182_run : box30328_0_gram181_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_0_gram182_run0 :=
  box30328_0_gram182_run0_eq

private def box30328_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram182_run0 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram182_left : Option (Grid 12) := box30328_0_gram182_leftRows.map Grid.ofRows
private theorem box30328_0_gram182_left_eq : splitChild? row30328Orientation.signs box30328_0_gram182_run0 0 0 0 5 (132586579960203) false = box30328_0_gram182_left := by decide +kernel

private def box30328_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram182_run0 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram182_right : Option (Grid 12) := box30328_0_gram182_rightRows.map Grid.ofRows
private theorem box30328_0_gram182_right_eq : splitChild? row30328Orientation.signs box30328_0_gram182_run0 0 0 0 5 (132586579960203) true = box30328_0_gram182_right := by decide +kernel

private def box30328_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram182_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_0_gram183_run0 : Option (Grid 12) := box30328_0_gram183_run0Rows.map Grid.ofRows
private theorem box30328_0_gram183_run0_eq : (box30328_0_gram182_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_0_gram183_run0 := by decide +kernel

private theorem box30328_0_gram183_run : box30328_0_gram182_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_0_gram183_run0 :=
  box30328_0_gram183_run0_eq

private def box30328_0_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram183_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram183_left : Option (Grid 12) := box30328_0_gram183_leftRows.map Grid.ofRows
private theorem box30328_0_gram183_left_eq : splitChild? row30328Orientation.signs box30328_0_gram183_run0 0 0 0 7 (132586579960203) false = box30328_0_gram183_left := by decide +kernel

private def box30328_0_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram183_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram183_right : Option (Grid 12) := box30328_0_gram183_rightRows.map Grid.ofRows
private theorem box30328_0_gram183_right_eq : splitChild? row30328Orientation.signs box30328_0_gram183_run0 0 0 0 7 (132586579960203) true = box30328_0_gram183_right := by decide +kernel

private def box30328_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram183_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a07272a0a07272a0a07272a07120))).map Grid.toRows)
private def box30328_0_gram184_run0 : Option (Grid 12) := box30328_0_gram184_run0Rows.map Grid.ofRows
private theorem box30328_0_gram184_run0_eq : (box30328_0_gram183_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a07272a0a07272a0a07272a07120)) = box30328_0_gram184_run0 := by decide +kernel

private theorem box30328_0_gram184_run : box30328_0_gram183_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a07272a0a07272a0a07272a07120) = box30328_0_gram184_run0 :=
  box30328_0_gram184_run0_eq

private def box30328_0_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram184_run0 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram184_left : Option (Grid 12) := box30328_0_gram184_leftRows.map Grid.ofRows
private theorem box30328_0_gram184_left_eq : splitChild? row30328Orientation.signs box30328_0_gram184_run0 0 0 5 7 (-180786536532919) false = box30328_0_gram184_left := by decide +kernel

private def box30328_0_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram184_run0 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram184_right : Option (Grid 12) := box30328_0_gram184_rightRows.map Grid.ofRows
private theorem box30328_0_gram184_right_eq : splitChild? row30328Orientation.signs box30328_0_gram184_run0 0 0 5 7 (-180786536532919) true = box30328_0_gram184_right := by decide +kernel

private def box30328_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram184_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b08650321063b853b765a265726072a6b0b37031b772b571a5b073b052a051a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram185_run0 : Option (Grid 12) := box30328_0_gram185_run0Rows.map Grid.ofRows
private theorem box30328_0_gram185_run0_eq : (box30328_0_gram184_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b08650321063b853b765a265726072a6b0b37031b772b571a5b073b052a051a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_0_gram185_run0 := by decide +kernel

private def box30328_0_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram185_run0.bind (run row30328Orientation.signs 5 0x7063605263b865838653))).map Grid.toRows)
private def box30328_0_gram185_run32 : Option (Grid 12) := box30328_0_gram185_run32Rows.map Grid.ofRows
private theorem box30328_0_gram185_run32_eq : (box30328_0_gram185_run0.bind (run row30328Orientation.signs 5 0x7063605263b865838653)) = box30328_0_gram185_run32 := by decide +kernel

private theorem box30328_0_gram185_run : box30328_0_gram184_left.bind (run row30328Orientation.signs 37 0x7063605263b865838653637265b08650321063b853b765a265726072a6b0b37031b772b571a5b073b052a051a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_0_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x7063605263b865838653637265b08650321063b853b765a265726072a6b0b37031b772b571a5b073b052a051a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_0_gram185_run0_eq (box30328_0_gram185_run32_eq)

def box30328_0_gram185 : Tree 12 := .close 37 0x7063605263b865838653637265b08650321063b853b765a265726072a6b0b37031b772b571a5b073b052a051a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_0_gram185_checked : box30328_0_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram185_run (by decide +kernel)

private def box30328_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram184_right.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_0_gram186_run0 : Option (Grid 12) := box30328_0_gram186_run0Rows.map Grid.ofRows
private theorem box30328_0_gram186_run0_eq : (box30328_0_gram184_right.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0)) = box30328_0_gram186_run0 := by decide +kernel

private def box30328_0_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram186_run0.bind (run row30328Orientation.signs 27 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051))).map Grid.toRows)
private def box30328_0_gram186_run32 : Option (Grid 12) := box30328_0_gram186_run32Rows.map Grid.ofRows
private theorem box30328_0_gram186_run32_eq : (box30328_0_gram186_run0.bind (run row30328Orientation.signs 27 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051)) = box30328_0_gram186_run32 := by decide +kernel

private theorem box30328_0_gram186_run : box30328_0_gram184_right.bind (run row30328Orientation.signs 59 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0) = box30328_0_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0 box30328_0_gram186_run0_eq (box30328_0_gram186_run32_eq)

def box30328_0_gram186 : Tree 12 := .close 59 0x87637682867263728762873272a063b882b6a253825386505320321080536572a372a072607272a0315082305320321053b731b7a051a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0
private theorem box30328_0_gram186_checked : box30328_0_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram186_run (by decide +kernel)

def box30328_0_gram184 : Tree 12 := .split 11 0xa07272a0a07272a0a07272a0a07272a0a07272a07120 5 7 (-180786536532919) box30328_0_gram185 box30328_0_gram186
private theorem box30328_0_gram184_checked : box30328_0_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram184_run box30328_0_gram184_left_eq box30328_0_gram184_right_eq box30328_0_gram185_checked box30328_0_gram186_checked

private def box30328_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram183_right.bind (run row30328Orientation.signs 32 0x80b6b08380736073b052605287b0b3a08650b21063b880b6b07360736572b0526052b3a072a08650b21063b8b0736572a372a0726052b3a072a08650b073a0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_0_gram187_run0 : Option (Grid 12) := box30328_0_gram187_run0Rows.map Grid.ofRows
private theorem box30328_0_gram187_run0_eq : (box30328_0_gram183_right.bind (run row30328Orientation.signs 32 0x80b6b08380736073b052605287b0b3a08650b21063b880b6b07360736572b0526052b3a072a08650b21063b8b0736572a372a0726052b3a072a08650b073a0738073b3a26572a3726372a0726072327072507230)) = box30328_0_gram187_run0 := by decide +kernel

private def box30328_0_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram187_run0.bind (run row30328Orientation.signs 10 0x80b6b08380736073b052605287b0b3a08650b210))).map Grid.toRows)
private def box30328_0_gram187_run32 : Option (Grid 12) := box30328_0_gram187_run32Rows.map Grid.ofRows
private theorem box30328_0_gram187_run32_eq : (box30328_0_gram187_run0.bind (run row30328Orientation.signs 10 0x80b6b08380736073b052605287b0b3a08650b210)) = box30328_0_gram187_run32 := by decide +kernel

private theorem box30328_0_gram187_run : box30328_0_gram183_right.bind (run row30328Orientation.signs 42 0x80b6b08380736073b052605287b0b3a08650b21063b880b6b07360736572b0526052b3a072a08650b21063b8b0736572a372a0726052b3a072a08650b073a0738073b3a26572a3726372a0726072327072507230) = box30328_0_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x80b6b08380736073b052605287b0b3a08650b21063b880b6b07360736572b0526052b3a072a08650b21063b8b0736572a372a0726052b3a072a08650b073a0738073b3a26572a3726372a0726072327072507230 box30328_0_gram187_run0_eq (box30328_0_gram187_run32_eq)

def box30328_0_gram187 : Tree 12 := .close 42 0x80b6b08380736073b052605287b0b3a08650b21063b880b6b07360736572b0526052b3a072a08650b21063b8b0736572a372a0726052b3a072a08650b073a0738073b3a26572a3726372a0726072327072507230
private theorem box30328_0_gram187_checked : box30328_0_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram183_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram187_run (by decide +kernel)

def box30328_0_gram183 : Tree 12 := .split 3 0x3120b0522150 0 7 (132586579960203) box30328_0_gram184 box30328_0_gram187
private theorem box30328_0_gram183_checked : box30328_0_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram183_run box30328_0_gram183_left_eq box30328_0_gram183_right_eq box30328_0_gram184_checked box30328_0_gram187_checked

private def box30328_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram182_right.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b052b2a0a0b5b0a56152b0522150))).map Grid.toRows)
private def box30328_0_gram188_run0 : Option (Grid 12) := box30328_0_gram188_run0Rows.map Grid.ofRows
private theorem box30328_0_gram188_run0_eq : (box30328_0_gram182_right.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b052b2a0a0b5b0a56152b0522150)) = box30328_0_gram188_run0 := by decide +kernel

private theorem box30328_0_gram188_run : box30328_0_gram182_right.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b052b2a0a0b5b0a56152b0522150) = box30328_0_gram188_run0 :=
  box30328_0_gram188_run0_eq

private def box30328_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram188_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram188_left : Option (Grid 12) := box30328_0_gram188_leftRows.map Grid.ofRows
private theorem box30328_0_gram188_left_eq : splitChild? row30328Orientation.signs box30328_0_gram188_run0 0 0 0 7 (132586579960203) false = box30328_0_gram188_left := by decide +kernel

private def box30328_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram188_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram188_right : Option (Grid 12) := box30328_0_gram188_rightRows.map Grid.ofRows
private theorem box30328_0_gram188_right_eq : splitChild? row30328Orientation.signs box30328_0_gram188_run0 0 0 0 7 (132586579960203) true = box30328_0_gram188_right := by decide +kernel

private def box30328_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram188_left.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a072a032a0a0b5b3a2a372b052b2a072a032707250))).map Grid.toRows)
private def box30328_0_gram189_run0 : Option (Grid 12) := box30328_0_gram189_run0Rows.map Grid.ofRows
private theorem box30328_0_gram189_run0_eq : (box30328_0_gram188_left.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a072a032a0a0b5b3a2a372b052b2a072a032707250)) = box30328_0_gram189_run0 := by decide +kernel

private def box30328_0_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram189_run0.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0))).map Grid.toRows)
private def box30328_0_gram189_run32 : Option (Grid 12) := box30328_0_gram189_run32Rows.map Grid.ofRows
private theorem box30328_0_gram189_run32_eq : (box30328_0_gram189_run0.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0)) = box30328_0_gram189_run32 := by decide +kernel

private def box30328_0_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram189_run32.bind (run row30328Orientation.signs 25 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073))).map Grid.toRows)
private def box30328_0_gram189_run64 : Option (Grid 12) := box30328_0_gram189_run64Rows.map Grid.ofRows
private theorem box30328_0_gram189_run64_eq : (box30328_0_gram189_run32.bind (run row30328Orientation.signs 25 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073)) = box30328_0_gram189_run64 := by decide +kernel

private theorem box30328_0_gram189_run : box30328_0_gram188_left.bind (run row30328Orientation.signs 89 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a072a032a0a0b5b3a2a372b052b2a072a032707250) = box30328_0_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a072a032a0a0b5b3a2a372b052b2a072a032707250 box30328_0_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 25 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0 box30328_0_gram189_run32_eq (box30328_0_gram189_run64_eq))

private def box30328_0_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram189_run64 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram189_left : Option (Grid 12) := box30328_0_gram189_leftRows.map Grid.ofRows
private theorem box30328_0_gram189_left_eq : splitChild? row30328Orientation.signs box30328_0_gram189_run64 0 0 5 7 (-180786536532919) false = box30328_0_gram189_left := by decide +kernel

private def box30328_0_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram189_run64 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram189_right : Option (Grid 12) := box30328_0_gram189_rightRows.map Grid.ofRows
private theorem box30328_0_gram189_right_eq : splitChild? row30328Orientation.signs box30328_0_gram189_run64 0 0 5 7 (-180786536532919) true = box30328_0_gram189_right := by decide +kernel

private def box30328_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram189_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram190_run0 : Option (Grid 12) := box30328_0_gram190_run0Rows.map Grid.ofRows
private theorem box30328_0_gram190_run0_eq : (box30328_0_gram189_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram190_run0 := by decide +kernel

private theorem box30328_0_gram190_run : box30328_0_gram189_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram190_run0 :=
  box30328_0_gram190_run0_eq

def box30328_0_gram190 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram190_checked : box30328_0_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram190_run (by decide +kernel)

private def box30328_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram189_right.bind (run row30328Orientation.signs 32 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5a37231726072b052a051a1b0b2a072a032a0b370a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5ba75b073a372b052a051a1b0b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_0_gram191_run0 : Option (Grid 12) := box30328_0_gram191_run0Rows.map Grid.ofRows
private theorem box30328_0_gram191_run0_eq : (box30328_0_gram189_right.bind (run row30328Orientation.signs 32 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5a37231726072b052a051a1b0b2a072a032a0b370a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5ba75b073a372b052a051a1b0b3a0b2a072a032a0)) = box30328_0_gram191_run0 := by decide +kernel

private def box30328_0_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram191_run0.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5))).map Grid.toRows)
private def box30328_0_gram191_run32 : Option (Grid 12) := box30328_0_gram191_run32Rows.map Grid.ofRows
private theorem box30328_0_gram191_run32_eq : (box30328_0_gram191_run0.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5)) = box30328_0_gram191_run32 := by decide +kernel

private theorem box30328_0_gram191_run : box30328_0_gram189_right.bind (run row30328Orientation.signs 50 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5a37231726072b052a051a1b0b2a072a032a0b370a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5ba75b073a372b052a051a1b0b3a0b2a072a032a0) = box30328_0_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5a37231726072b052a051a1b0b2a072a032a0b370a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5ba75b073a372b052a051a1b0b3a0b2a072a032a0 box30328_0_gram191_run0_eq (box30328_0_gram191_run32_eq)

private def box30328_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram191_run32 0 0 0 5 (144484250148832) false).map Grid.toRows)
private def box30328_0_gram191_left : Option (Grid 12) := box30328_0_gram191_leftRows.map Grid.ofRows
private theorem box30328_0_gram191_left_eq : splitChild? row30328Orientation.signs box30328_0_gram191_run32 0 0 0 5 (144484250148832) false = box30328_0_gram191_left := by decide +kernel

private def box30328_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram191_run32 0 0 0 5 (144484250148832) true).map Grid.toRows)
private def box30328_0_gram191_right : Option (Grid 12) := box30328_0_gram191_rightRows.map Grid.ofRows
private theorem box30328_0_gram191_right_eq : splitChild? row30328Orientation.signs box30328_0_gram191_run32 0 0 0 5 (144484250148832) true = box30328_0_gram191_right := by decide +kernel

private def box30328_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram191_left.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a032a063b882b6a2538253a37286a032a05310a853a253a3726052a8b065b072a031203210a8b7a0b580738753a253b052a05121505310))).map Grid.toRows)
private def box30328_0_gram192_run0 : Option (Grid 12) := box30328_0_gram192_run0Rows.map Grid.ofRows
private theorem box30328_0_gram192_run0_eq : (box30328_0_gram191_left.bind (run row30328Orientation.signs 32 0x87637682867263728762873272a032a063b882b6a2538253a37286a032a05310a853a253a3726052a8b065b072a031203210a8b7a0b580738753a253b052a05121505310)) = box30328_0_gram192_run0 := by decide +kernel

private def box30328_0_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram192_run0.bind (run row30328Orientation.signs 2 0x87637682))).map Grid.toRows)
private def box30328_0_gram192_run32 : Option (Grid 12) := box30328_0_gram192_run32Rows.map Grid.ofRows
private theorem box30328_0_gram192_run32_eq : (box30328_0_gram192_run0.bind (run row30328Orientation.signs 2 0x87637682)) = box30328_0_gram192_run32 := by decide +kernel

private theorem box30328_0_gram192_run : box30328_0_gram191_left.bind (run row30328Orientation.signs 34 0x87637682867263728762873272a032a063b882b6a2538253a37286a032a05310a853a253a3726052a8b065b072a031203210a8b7a0b580738753a253b052a05121505310) = box30328_0_gram192_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x87637682867263728762873272a032a063b882b6a2538253a37286a032a05310a853a253a3726052a8b065b072a031203210a8b7a0b580738753a253b052a05121505310 box30328_0_gram192_run0_eq (box30328_0_gram192_run32_eq)

def box30328_0_gram192 : Tree 12 := .close 34 0x87637682867263728762873272a032a063b882b6a2538253a37286a032a05310a853a253a3726052a8b065b072a031203210a8b7a0b580738753a253b052a05121505310
private theorem box30328_0_gram192_checked : box30328_0_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram191_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram192_run (by decide +kernel)

private def box30328_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram191_right.bind (run row30328Orientation.signs 32 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b065a0b2a032a043b892a672b5a0b5a25397a2a372b05260526571a051a6b065b0a1b061b0b3a0b2a072a032a04210a0b5a2536172b0526052a05165b021505310))).map Grid.toRows)
private def box30328_0_gram193_run0 : Option (Grid 12) := box30328_0_gram193_run0Rows.map Grid.ofRows
private theorem box30328_0_gram193_run0_eq : (box30328_0_gram191_right.bind (run row30328Orientation.signs 32 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b065a0b2a032a043b892a672b5a0b5a25397a2a372b05260526571a051a6b065b0a1b061b0b3a0b2a072a032a04210a0b5a2536172b0526052a05165b021505310)) = box30328_0_gram193_run0 := by decide +kernel

private def box30328_0_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram193_run0.bind (run row30328Orientation.signs 32 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b0))).map Grid.toRows)
private def box30328_0_gram193_run32 : Option (Grid 12) := box30328_0_gram193_run32Rows.map Grid.ofRows
private theorem box30328_0_gram193_run32_eq : (box30328_0_gram193_run0.bind (run row30328Orientation.signs 32 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b0)) = box30328_0_gram193_run32 := by decide +kernel

private def box30328_0_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram193_run32.bind (run row30328Orientation.signs 10 0xb46242b142a1b47174614231a1b0746074304210))).map Grid.toRows)
private def box30328_0_gram193_run64 : Option (Grid 12) := box30328_0_gram193_run64Rows.map Grid.ofRows
private theorem box30328_0_gram193_run64_eq : (box30328_0_gram193_run32.bind (run row30328Orientation.signs 10 0xb46242b142a1b47174614231a1b0746074304210)) = box30328_0_gram193_run64 := by decide +kernel

private theorem box30328_0_gram193_run : box30328_0_gram191_right.bind (run row30328Orientation.signs 74 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b065a0b2a032a043b892a672b5a0b5a25397a2a372b05260526571a051a6b065b0a1b061b0b3a0b2a072a032a04210a0b5a2536172b0526052a05165b021505310) = box30328_0_gram193_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b065a0b2a032a043b892a672b5a0b5a25397a2a372b05260526571a051a6b065b0a1b061b0b3a0b2a072a032a04210a0b5a2536172b0526052a05165b021505310 box30328_0_gram193_run0_eq (run_from_eq row30328Orientation.signs 32 10 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b0 box30328_0_gram193_run32_eq (box30328_0_gram193_run64_eq))

def box30328_0_gram193 : Tree 12 := .close 74 0xb46242b142a1b47174614231a1b074607430421064a942a961a943b8a0b571a5b48343a26172b052a4324051a6b0a1b0b3a0b2a032a042a992a672b5a0b5a253a672a3729172b0526052a432a051a6b065b0a1b065a0b2a032a043b892a672b5a0b5a25397a2a372b05260526571a051a6b065b0a1b061b0b3a0b2a072a032a04210a0b5a2536172b0526052a05165b021505310
private theorem box30328_0_gram193_checked : box30328_0_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram193_run (by decide +kernel)

def box30328_0_gram191 : Tree 12 := .split 50 0xa37232a0a37232a0429692a672b5a0b5a672a372a6b0b2a032a031708230713053b772b5a37231726072b052a051a1b0b2a072a032a0b370a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5ba75b073a372b052a051a1b0b3a0b2a072a032a0 0 5 (144484250148832) box30328_0_gram192 box30328_0_gram193
private theorem box30328_0_gram191_checked : box30328_0_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram189_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram191_run box30328_0_gram191_left_eq box30328_0_gram191_right_eq box30328_0_gram192_checked box30328_0_gram193_checked

def box30328_0_gram189 : Tree 12 := .split 89 0xa0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a072a032a0a0b5b3a2a372b052b2a072a032707250 5 7 (-180786536532919) box30328_0_gram190 box30328_0_gram191
private theorem box30328_0_gram189_checked : box30328_0_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram189_run box30328_0_gram189_left_eq box30328_0_gram189_right_eq box30328_0_gram190_checked box30328_0_gram191_checked

private def box30328_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram188_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram194_run0 : Option (Grid 12) := box30328_0_gram194_run0Rows.map Grid.ofRows
private theorem box30328_0_gram194_run0_eq : (box30328_0_gram188_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram194_run0 := by decide +kernel

private theorem box30328_0_gram194_run : box30328_0_gram188_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram194_run0 :=
  box30328_0_gram194_run0_eq

def box30328_0_gram194 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram194_checked : box30328_0_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram194_run (by decide +kernel)

def box30328_0_gram188 : Tree 12 := .split 11 0xa0b5b052b2a0a0b5b052b2a0a0b5b0a56152b0522150 0 7 (132586579960203) box30328_0_gram189 box30328_0_gram194
private theorem box30328_0_gram188_checked : box30328_0_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram188_run box30328_0_gram188_left_eq box30328_0_gram188_right_eq box30328_0_gram189_checked box30328_0_gram194_checked

def box30328_0_gram182 : Tree 12 := .split 2 0xb2a5ba75 0 5 (132586579960203) box30328_0_gram183 box30328_0_gram188
theorem box30328_0_gram182_checked : box30328_0_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram182_run box30328_0_gram182_left_eq box30328_0_gram182_right_eq box30328_0_gram183_checked box30328_0_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
