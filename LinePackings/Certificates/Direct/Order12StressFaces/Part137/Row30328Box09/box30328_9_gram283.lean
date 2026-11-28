module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram271_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_9_gram283_run0 : Option (Grid 12) := box30328_9_gram283_run0Rows.map Grid.ofRows
private theorem box30328_9_gram283_run0_eq : (box30328_9_gram271_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_9_gram283_run0 := by decide +kernel

private theorem box30328_9_gram283_run : box30328_9_gram271_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_9_gram283_run0 :=
  box30328_9_gram283_run0_eq

private def box30328_9_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram283_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram283_left : Option (Grid 12) := box30328_9_gram283_leftRows.map Grid.ofRows
private theorem box30328_9_gram283_left_eq : splitChild? row30328Orientation.signs box30328_9_gram283_run0 0 0 0 7 (135438415910916) false = box30328_9_gram283_left := by decide +kernel

private def box30328_9_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram283_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram283_right : Option (Grid 12) := box30328_9_gram283_rightRows.map Grid.ofRows
private theorem box30328_9_gram283_right_eq : splitChild? row30328Orientation.signs box30328_9_gram283_run0 0 0 0 7 (135438415910916) true = box30328_9_gram283_right := by decide +kernel

private def box30328_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram283_left.bind (run row30328Orientation.signs 3 0x637272a03270))).map Grid.toRows)
private def box30328_9_gram284_run0 : Option (Grid 12) := box30328_9_gram284_run0Rows.map Grid.ofRows
private theorem box30328_9_gram284_run0_eq : (box30328_9_gram283_left.bind (run row30328Orientation.signs 3 0x637272a03270)) = box30328_9_gram284_run0 := by decide +kernel

private theorem box30328_9_gram284_run : box30328_9_gram283_left.bind (run row30328Orientation.signs 3 0x637272a03270) = box30328_9_gram284_run0 :=
  box30328_9_gram284_run0_eq

private def box30328_9_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram284_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram284_left : Option (Grid 12) := box30328_9_gram284_leftRows.map Grid.ofRows
private theorem box30328_9_gram284_left_eq : splitChild? row30328Orientation.signs box30328_9_gram284_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram284_left := by decide +kernel

private def box30328_9_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram284_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram284_right : Option (Grid 12) := box30328_9_gram284_rightRows.map Grid.ofRows
private theorem box30328_9_gram284_right_eq : splitChild? row30328Orientation.signs box30328_9_gram284_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram284_right := by decide +kernel

private def box30328_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram284_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a37232a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram285_run0 : Option (Grid 12) := box30328_9_gram285_run0Rows.map Grid.ofRows
private theorem box30328_9_gram285_run0_eq : (box30328_9_gram284_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a37232a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75)) = box30328_9_gram285_run0 := by decide +kernel

private def box30328_9_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram285_run0.bind (run row30328Orientation.signs 30 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a0))).map Grid.toRows)
private def box30328_9_gram285_run32 : Option (Grid 12) := box30328_9_gram285_run32Rows.map Grid.ofRows
private theorem box30328_9_gram285_run32_eq : (box30328_9_gram285_run0.bind (run row30328Orientation.signs 30 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a0)) = box30328_9_gram285_run32 := by decide +kernel

private theorem box30328_9_gram285_run : box30328_9_gram284_left.bind (run row30328Orientation.signs 62 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a37232a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75) = box30328_9_gram285_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a37232a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75 box30328_9_gram285_run0_eq (box30328_9_gram285_run32_eq)

private def box30328_9_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram285_run32 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram285_left : Option (Grid 12) := box30328_9_gram285_leftRows.map Grid.ofRows
private theorem box30328_9_gram285_left_eq : splitChild? row30328Orientation.signs box30328_9_gram285_run32 0 0 0 5 (147137857037959) false = box30328_9_gram285_left := by decide +kernel

private def box30328_9_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram285_run32 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram285_right : Option (Grid 12) := box30328_9_gram285_rightRows.map Grid.ofRows
private theorem box30328_9_gram285_right_eq : splitChild? row30328Orientation.signs box30328_9_gram285_run32 0 0 0 5 (147137857037959) true = box30328_9_gram285_right := by decide +kernel

private def box30328_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram285_left.bind (run row30328Orientation.signs 32 0x80738762805282b686a0b2a072a08073a85387538253a372823053103210a8b78753a67231707130531053b771a531726072a051a1b0b3a072a032a071303120a0b571a5a3723172b052a051a1b0b2a072a032a02150))).map Grid.toRows)
private def box30328_9_gram286_run0 : Option (Grid 12) := box30328_9_gram286_run0Rows.map Grid.ofRows
private theorem box30328_9_gram286_run0_eq : (box30328_9_gram285_left.bind (run row30328Orientation.signs 32 0x80738762805282b686a0b2a072a08073a85387538253a372823053103210a8b78753a67231707130531053b771a531726072a051a1b0b3a072a032a071303120a0b571a5a3723172b052a051a1b0b2a072a032a02150)) = box30328_9_gram286_run0 := by decide +kernel

private def box30328_9_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram286_run0.bind (run row30328Orientation.signs 11 0x80738762805282b686a0b2a072a08073a85387538253))).map Grid.toRows)
private def box30328_9_gram286_run32 : Option (Grid 12) := box30328_9_gram286_run32Rows.map Grid.ofRows
private theorem box30328_9_gram286_run32_eq : (box30328_9_gram286_run0.bind (run row30328Orientation.signs 11 0x80738762805282b686a0b2a072a08073a85387538253)) = box30328_9_gram286_run32 := by decide +kernel

private theorem box30328_9_gram286_run : box30328_9_gram285_left.bind (run row30328Orientation.signs 43 0x80738762805282b686a0b2a072a08073a85387538253a372823053103210a8b78753a67231707130531053b771a531726072a051a1b0b3a072a032a071303120a0b571a5a3723172b052a051a1b0b2a072a032a02150) = box30328_9_gram286_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x80738762805282b686a0b2a072a08073a85387538253a372823053103210a8b78753a67231707130531053b771a531726072a051a1b0b3a072a032a071303120a0b571a5a3723172b052a051a1b0b2a072a032a02150 box30328_9_gram286_run0_eq (box30328_9_gram286_run32_eq)

def box30328_9_gram286 : Tree 12 := .close 43 0x80738762805282b686a0b2a072a08073a85387538253a372823053103210a8b78753a67231707130531053b771a531726072a051a1b0b3a072a032a071303120a0b571a5a3723172b052a051a1b0b2a072a032a02150
private theorem box30328_9_gram286_checked : box30328_9_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram286_run (by decide +kernel)

private def box30328_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram285_right.bind (run row30328Orientation.signs 32 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b780738753605265b0b3a065205310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a051a1b0b2a072a032a0a0b5b0a52150))).map Grid.toRows)
private def box30328_9_gram287_run0 : Option (Grid 12) := box30328_9_gram287_run0Rows.map Grid.ofRows
private theorem box30328_9_gram287_run0_eq : (box30328_9_gram285_right.bind (run row30328Orientation.signs 32 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b780738753605265b0b3a065205310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a051a1b0b2a072a032a0a0b5b0a52150)) = box30328_9_gram287_run0 := by decide +kernel

private def box30328_9_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram287_run0.bind (run row30328Orientation.signs 32 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b78073))).map Grid.toRows)
private def box30328_9_gram287_run32 : Option (Grid 12) := box30328_9_gram287_run32Rows.map Grid.ofRows
private theorem box30328_9_gram287_run32_eq : (box30328_9_gram287_run0.bind (run row30328Orientation.signs 32 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b78073)) = box30328_9_gram287_run32 := by decide +kernel

private def box30328_9_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram287_run32.bind (run row30328Orientation.signs 2 0x852080b6))).map Grid.toRows)
private def box30328_9_gram287_run64 : Option (Grid 12) := box30328_9_gram287_run64Rows.map Grid.ofRows
private theorem box30328_9_gram287_run64_eq : (box30328_9_gram287_run32.bind (run row30328Orientation.signs 2 0x852080b6)) = box30328_9_gram287_run64 := by decide +kernel

private theorem box30328_9_gram287_run : box30328_9_gram285_right.bind (run row30328Orientation.signs 66 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b780738753605265b0b3a065205310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a051a1b0b2a072a032a0a0b5b0a52150) = box30328_9_gram287_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b780738753605265b0b3a065205310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a051a1b0b2a072a032a0a0b5b0a52150 box30328_9_gram287_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b78073 box30328_9_gram287_run32_eq (box30328_9_gram287_run64_eq))

def box30328_9_gram287 : Tree 12 := .close 66 0x852080b685768276768586758073605287b065b072a0873065206073b0528052b2a063b882b686a0a8538253a67263726052a051a8b065b0a1b082306520a8b7a3b780738753605265b0b3a065205310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a051a1b0b2a072a032a0a0b5b0a52150
private theorem box30328_9_gram287_checked : box30328_9_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram285_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram287_run (by decide +kernel)

def box30328_9_gram285 : Tree 12 := .split 62 0xa0b571a5b073b052b3a0b2a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a37232a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75 0 5 (147137857037959) box30328_9_gram286 box30328_9_gram287
private theorem box30328_9_gram285_checked : box30328_9_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram285_run box30328_9_gram285_left_eq box30328_9_gram285_right_eq box30328_9_gram286_checked box30328_9_gram287_checked

private def box30328_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram284_right.bind (run row30328Orientation.signs 20 0xb2a772a0a0b5b052b2a772a0a0b5b052b2a772a0a0b58073a8b765b765a7b3a7b0a787b5a0b5ba75))).map Grid.toRows)
private def box30328_9_gram288_run0 : Option (Grid 12) := box30328_9_gram288_run0Rows.map Grid.ofRows
private theorem box30328_9_gram288_run0_eq : (box30328_9_gram284_right.bind (run row30328Orientation.signs 20 0xb2a772a0a0b5b052b2a772a0a0b5b052b2a772a0a0b58073a8b765b765a7b3a7b0a787b5a0b5ba75)) = box30328_9_gram288_run0 := by decide +kernel

private theorem box30328_9_gram288_run : box30328_9_gram284_right.bind (run row30328Orientation.signs 20 0xb2a772a0a0b5b052b2a772a0a0b5b052b2a772a0a0b58073a8b765b765a7b3a7b0a787b5a0b5ba75) = box30328_9_gram288_run0 :=
  box30328_9_gram288_run0_eq

private def box30328_9_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram288_run0 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram288_left : Option (Grid 12) := box30328_9_gram288_leftRows.map Grid.ofRows
private theorem box30328_9_gram288_left_eq : splitChild? row30328Orientation.signs box30328_9_gram288_run0 0 0 0 5 (147137857037959) false = box30328_9_gram288_left := by decide +kernel

private def box30328_9_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram288_run0 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram288_right : Option (Grid 12) := box30328_9_gram288_rightRows.map Grid.ofRows
private theorem box30328_9_gram288_right_eq : splitChild? row30328Orientation.signs box30328_9_gram288_run0 0 0 0 5 (147137857037959) true = box30328_9_gram288_right := by decide +kernel

private def box30328_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram288_left.bind (run row30328Orientation.signs 8 0x71a572a03120a1b7a0b5b05271202150))).map Grid.toRows)
private def box30328_9_gram289_run0 : Option (Grid 12) := box30328_9_gram289_run0Rows.map Grid.ofRows
private theorem box30328_9_gram289_run0_eq : (box30328_9_gram288_left.bind (run row30328Orientation.signs 8 0x71a572a03120a1b7a0b5b05271202150)) = box30328_9_gram289_run0 := by decide +kernel

private theorem box30328_9_gram289_run : box30328_9_gram288_left.bind (run row30328Orientation.signs 8 0x71a572a03120a1b7a0b5b05271202150) = box30328_9_gram289_run0 :=
  box30328_9_gram289_run0_eq

private def box30328_9_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram289_run0 0 0 0 7 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram289_left : Option (Grid 12) := box30328_9_gram289_leftRows.map Grid.ofRows
private theorem box30328_9_gram289_left_eq : splitChild? row30328Orientation.signs box30328_9_gram289_run0 0 0 0 7 (123738974783873) false = box30328_9_gram289_left := by decide +kernel

private def box30328_9_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram289_run0 0 0 0 7 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram289_right : Option (Grid 12) := box30328_9_gram289_rightRows.map Grid.ofRows
private theorem box30328_9_gram289_right_eq : splitChild? row30328Orientation.signs box30328_9_gram289_run0 0 0 0 7 (123738974783873) true = box30328_9_gram289_right := by decide +kernel

private def box30328_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram289_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17271207210))).map Grid.toRows)
private def box30328_9_gram290_run0 : Option (Grid 12) := box30328_9_gram290_run0Rows.map Grid.ofRows
private theorem box30328_9_gram290_run0_eq : (box30328_9_gram289_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17271207210)) = box30328_9_gram290_run0 := by decide +kernel

private theorem box30328_9_gram290_run : box30328_9_gram289_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17271207210) = box30328_9_gram290_run0 :=
  box30328_9_gram290_run0_eq

def box30328_9_gram290 : Tree 12 := .close 10 0x51707150713031723270721071a5a17271207210
private theorem box30328_9_gram290_checked : box30328_9_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram290_run (by decide +kernel)

private def box30328_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram289_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b8a3b753b782b6a2b5b3a58675b2756572a372a07272a032a0825082305310b210b0a7a0738073a3723172a07232707230))).map Grid.toRows)
private def box30328_9_gram291_run0 : Option (Grid 12) := box30328_9_gram291_run0Rows.map Grid.ofRows
private theorem box30328_9_gram291_run0_eq : (box30328_9_gram289_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b8a3b753b782b6a2b5b3a58675b2756572a372a07272a032a0825082305310b210b0a7a0738073a3723172a07232707230)) = box30328_9_gram291_run0 := by decide +kernel

private def box30328_9_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram291_run0.bind (run row30328Orientation.signs 1 0x8653))).map Grid.toRows)
private def box30328_9_gram291_run32 : Option (Grid 12) := box30328_9_gram291_run32Rows.map Grid.ofRows
private theorem box30328_9_gram291_run32_eq : (box30328_9_gram291_run0.bind (run row30328Orientation.signs 1 0x8653)) = box30328_9_gram291_run32 := by decide +kernel

private theorem box30328_9_gram291_run : box30328_9_gram289_right.bind (run row30328Orientation.signs 33 0x86535382637276328532653272a032a063b8a3b753b782b6a2b5b3a58675b2756572a372a07272a032a0825082305310b210b0a7a0738073a3723172a07232707230) = box30328_9_gram291_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x86535382637276328532653272a032a063b8a3b753b782b6a2b5b3a58675b2756572a372a07272a032a0825082305310b210b0a7a0738073a3723172a07232707230 box30328_9_gram291_run0_eq (box30328_9_gram291_run32_eq)

def box30328_9_gram291 : Tree 12 := .close 33 0x86535382637276328532653272a032a063b8a3b753b782b6a2b5b3a58675b2756572a372a07272a032a0825082305310b210b0a7a0738073a3723172a07232707230
private theorem box30328_9_gram291_checked : box30328_9_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram291_run (by decide +kernel)

def box30328_9_gram289 : Tree 12 := .split 8 0x71a572a03120a1b7a0b5b05271202150 0 7 (123738974783873) box30328_9_gram290 box30328_9_gram291
private theorem box30328_9_gram289_checked : box30328_9_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram288_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram289_run box30328_9_gram289_left_eq box30328_9_gram289_right_eq box30328_9_gram290_checked box30328_9_gram291_checked

private def box30328_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram288_right.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a07120a0b571a5b0a5a372a152b052605232702150))).map Grid.toRows)
private def box30328_9_gram292_run0 : Option (Grid 12) := box30328_9_gram292_run0Rows.map Grid.ofRows
private theorem box30328_9_gram292_run0_eq : (box30328_9_gram288_right.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a07120a0b571a5b0a5a372a152b052605232702150)) = box30328_9_gram292_run0 := by decide +kernel

private def box30328_9_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_run0.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0))).map Grid.toRows)
private def box30328_9_gram292_run32 : Option (Grid 12) := box30328_9_gram292_run32Rows.map Grid.ofRows
private theorem box30328_9_gram292_run32_eq : (box30328_9_gram292_run0.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0)) = box30328_9_gram292_run32 := by decide +kernel

private def box30328_9_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_run32.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b5))).map Grid.toRows)
private def box30328_9_gram292_run64 : Option (Grid 12) := box30328_9_gram292_run64Rows.map Grid.ofRows
private theorem box30328_9_gram292_run64_eq : (box30328_9_gram292_run32.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b5)) = box30328_9_gram292_run64 := by decide +kernel

private def box30328_9_gram292_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_run64.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a172))).map Grid.toRows)
private def box30328_9_gram292_run96 : Option (Grid 12) := box30328_9_gram292_run96Rows.map Grid.ofRows
private theorem box30328_9_gram292_run96_eq : (box30328_9_gram292_run64.bind (run row30328Orientation.signs 32 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a172)) = box30328_9_gram292_run96 := by decide +kernel

private def box30328_9_gram292_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_run96.bind (run row30328Orientation.signs 18 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172))).map Grid.toRows)
private def box30328_9_gram292_run128 : Option (Grid 12) := box30328_9_gram292_run128Rows.map Grid.ofRows
private theorem box30328_9_gram292_run128_eq : (box30328_9_gram292_run96.bind (run row30328Orientation.signs 18 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172)) = box30328_9_gram292_run128 := by decide +kernel

private theorem box30328_9_gram292_run : box30328_9_gram288_right.bind (run row30328Orientation.signs 146 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a07120a0b571a5b0a5a372a152b052605232702150) = box30328_9_gram292_run128 :=
  run_from_eq row30328Orientation.signs 32 114 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a07120a0b571a5b0a5a372a152b052605232702150 box30328_9_gram292_run0_eq (run_from_eq row30328Orientation.signs 32 82 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0 box30328_9_gram292_run32_eq (run_from_eq row30328Orientation.signs 32 50 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b5 box30328_9_gram292_run64_eq (run_from_eq row30328Orientation.signs 32 18 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a172 box30328_9_gram292_run96_eq (box30328_9_gram292_run128_eq))))

private def box30328_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram292_run128 0 0 0 7 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram292_left : Option (Grid 12) := box30328_9_gram292_leftRows.map Grid.ofRows
private theorem box30328_9_gram292_left_eq : splitChild? row30328Orientation.signs box30328_9_gram292_run128 0 0 0 7 (123738974783873) false = box30328_9_gram292_left := by decide +kernel

private def box30328_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram292_run128 0 0 0 7 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram292_right : Option (Grid 12) := box30328_9_gram292_rightRows.map Grid.ofRows
private theorem box30328_9_gram292_right_eq : splitChild? row30328Orientation.signs box30328_9_gram292_run128 0 0 0 7 (123738974783873) true = box30328_9_gram292_right := by decide +kernel

private def box30328_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_left.bind (run row30328Orientation.signs 12 0x327672b56385b2656583726386536372653272a053103210))).map Grid.toRows)
private def box30328_9_gram293_run0 : Option (Grid 12) := box30328_9_gram293_run0Rows.map Grid.ofRows
private theorem box30328_9_gram293_run0_eq : (box30328_9_gram292_left.bind (run row30328Orientation.signs 12 0x327672b56385b2656583726386536372653272a053103210)) = box30328_9_gram293_run0 := by decide +kernel

private theorem box30328_9_gram293_run : box30328_9_gram292_left.bind (run row30328Orientation.signs 12 0x327672b56385b2656583726386536372653272a053103210) = box30328_9_gram293_run0 :=
  box30328_9_gram293_run0_eq

def box30328_9_gram293 : Tree 12 := .close 12 0x327672b56385b2656583726386536372653272a053103210
private theorem box30328_9_gram293_checked : box30328_9_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram292_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram293_run (by decide +kernel)

private def box30328_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram292_right.bind (run row30328Orientation.signs 13 0x327672b56385b2656583726386536372653272a0723053103210))).map Grid.toRows)
private def box30328_9_gram294_run0 : Option (Grid 12) := box30328_9_gram294_run0Rows.map Grid.ofRows
private theorem box30328_9_gram294_run0_eq : (box30328_9_gram292_right.bind (run row30328Orientation.signs 13 0x327672b56385b2656583726386536372653272a0723053103210)) = box30328_9_gram294_run0 := by decide +kernel

private theorem box30328_9_gram294_run : box30328_9_gram292_right.bind (run row30328Orientation.signs 13 0x327672b56385b2656583726386536372653272a0723053103210) = box30328_9_gram294_run0 :=
  box30328_9_gram294_run0_eq

def box30328_9_gram294 : Tree 12 := .close 13 0x327672b56385b2656583726386536372653272a0723053103210
private theorem box30328_9_gram294_checked : box30328_9_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram292_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram294_run (by decide +kernel)

def box30328_9_gram292 : Tree 12 := .split 146 0x63b853b7a2b572b5a0b5b052a05186a03170b310b210a0b5b1a571a5a175b073a8533172b052b271a051a8b0a6b072a032a07130b3105310a3b753b7a1b7a2b5a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a071303120a0b571a5b0a5a372a172b052b2a072a032a07120a0b571a5b0a5a372a152b052605232702150 0 7 (123738974783873) box30328_9_gram293 box30328_9_gram294
private theorem box30328_9_gram292_checked : box30328_9_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram292_run box30328_9_gram292_left_eq box30328_9_gram292_right_eq box30328_9_gram293_checked box30328_9_gram294_checked

def box30328_9_gram288 : Tree 12 := .split 20 0xb2a772a0a0b5b052b2a772a0a0b5b052b2a772a0a0b58073a8b765b765a7b3a7b0a787b5a0b5ba75 0 5 (147137857037959) box30328_9_gram289 box30328_9_gram292
private theorem box30328_9_gram288_checked : box30328_9_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram284_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram288_run box30328_9_gram288_left_eq box30328_9_gram288_right_eq box30328_9_gram289_checked box30328_9_gram292_checked

def box30328_9_gram284 : Tree 12 := .split 3 0x637272a03270 5 7 (-138566248743382) box30328_9_gram285 box30328_9_gram288
private theorem box30328_9_gram284_checked : box30328_9_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram284_run box30328_9_gram284_left_eq box30328_9_gram284_right_eq box30328_9_gram285_checked box30328_9_gram288_checked

private def box30328_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram283_right.bind (run row30328Orientation.signs 22 0x3172a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a120a07380736372327072507230))).map Grid.toRows)
private def box30328_9_gram295_run0 : Option (Grid 12) := box30328_9_gram295_run0Rows.map Grid.ofRows
private theorem box30328_9_gram295_run0_eq : (box30328_9_gram283_right.bind (run row30328Orientation.signs 22 0x3172a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a120a07380736372327072507230)) = box30328_9_gram295_run0 := by decide +kernel

private theorem box30328_9_gram295_run : box30328_9_gram283_right.bind (run row30328Orientation.signs 22 0x3172a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a120a07380736372327072507230) = box30328_9_gram295_run0 :=
  box30328_9_gram295_run0_eq

private def box30328_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram295_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram295_left : Option (Grid 12) := box30328_9_gram295_leftRows.map Grid.ofRows
private theorem box30328_9_gram295_left_eq : splitChild? row30328Orientation.signs box30328_9_gram295_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram295_left := by decide +kernel

private def box30328_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram295_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram295_right : Option (Grid 12) := box30328_9_gram295_rightRows.map Grid.ofRows
private theorem box30328_9_gram295_right_eq : splitChild? row30328Orientation.signs box30328_9_gram295_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram295_right := by decide +kernel

private def box30328_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram295_left.bind (run row30328Orientation.signs 25 0x763063b860b880b68073b05287b086a0b3a0b2a0a8b7a0b58073a372b0526052a8b087b0b2a0b2a7b0a7b0a5ba75a6726572))).map Grid.toRows)
private def box30328_9_gram296_run0 : Option (Grid 12) := box30328_9_gram296_run0Rows.map Grid.ofRows
private theorem box30328_9_gram296_run0_eq : (box30328_9_gram295_left.bind (run row30328Orientation.signs 25 0x763063b860b880b68073b05287b086a0b3a0b2a0a8b7a0b58073a372b0526052a8b087b0b2a0b2a7b0a7b0a5ba75a6726572)) = box30328_9_gram296_run0 := by decide +kernel

private theorem box30328_9_gram296_run : box30328_9_gram295_left.bind (run row30328Orientation.signs 25 0x763063b860b880b68073b05287b086a0b3a0b2a0a8b7a0b58073a372b0526052a8b087b0b2a0b2a7b0a7b0a5ba75a6726572) = box30328_9_gram296_run0 :=
  box30328_9_gram296_run0_eq

def box30328_9_gram296 : Tree 12 := .close 25 0x763063b860b880b68073b05287b086a0b3a0b2a0a8b7a0b58073a372b0526052a8b087b0b2a0b2a7b0a7b0a5ba75a6726572
private theorem box30328_9_gram296_checked : box30328_9_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram295_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram296_run (by decide +kernel)

private def box30328_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram295_right.bind (run row30328Orientation.signs 32 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572a372a8b086a0b2a072a032a082305310a0b58073a6723172b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b571a5b0a5ba756572a372a172a07272a07130))).map Grid.toRows)
private def box30328_9_gram297_run0 : Option (Grid 12) := box30328_9_gram297_run0Rows.map Grid.ofRows
private theorem box30328_9_gram297_run0_eq : (box30328_9_gram295_right.bind (run row30328Orientation.signs 32 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572a372a8b086a0b2a072a032a082305310a0b58073a6723172b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b571a5b0a5ba756572a372a172a07272a07130)) = box30328_9_gram297_run0 := by decide +kernel

private def box30328_9_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram297_run0.bind (run row30328Orientation.signs 16 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572))).map Grid.toRows)
private def box30328_9_gram297_run32 : Option (Grid 12) := box30328_9_gram297_run32Rows.map Grid.ofRows
private theorem box30328_9_gram297_run32_eq : (box30328_9_gram297_run0.bind (run row30328Orientation.signs 16 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572)) = box30328_9_gram297_run32 := by decide +kernel

private theorem box30328_9_gram297_run : box30328_9_gram295_right.bind (run row30328Orientation.signs 48 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572a372a8b086a0b2a072a032a082305310a0b58073a6723172b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b571a5b0a5ba756572a372a172a07272a07130) = box30328_9_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572a372a8b086a0b2a072a032a082305310a0b58073a6723172b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b571a5b0a5ba756572a372a172a07272a07130 box30328_9_gram297_run0_eq (box30328_9_gram297_run32_eq)

def box30328_9_gram297 : Tree 12 := .close 48 0x80738762805272608250762082b660738052605286a0637063b882b6b3a56572a372a8b086a0b2a072a032a082305310a0b58073a6723172b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b571a5b0a5ba756572a372a172a07272a07130
private theorem box30328_9_gram297_checked : box30328_9_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram295_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram297_run (by decide +kernel)

def box30328_9_gram295 : Tree 12 := .split 22 0x3172a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a120a07380736372327072507230 5 7 (-138566248743382) box30328_9_gram296 box30328_9_gram297
private theorem box30328_9_gram295_checked : box30328_9_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram283_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram295_run box30328_9_gram295_left_eq box30328_9_gram295_right_eq box30328_9_gram296_checked box30328_9_gram297_checked

def box30328_9_gram283 : Tree 12 := .split 1 0x2150 0 7 (135438415910916) box30328_9_gram284 box30328_9_gram295
theorem box30328_9_gram283_checked : box30328_9_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram271_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram283_run box30328_9_gram283_left_eq box30328_9_gram283_right_eq box30328_9_gram284_checked box30328_9_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
