module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram565_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram566_run0 : Option (Grid 12) := box30328_25_gram566_run0Rows.map Grid.ofRows
private theorem box30328_25_gram566_run0_eq : (box30328_25_gram565_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram566_run0 := by decide +kernel

private theorem box30328_25_gram566_run : box30328_25_gram565_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram566_run0 :=
  box30328_25_gram566_run0_eq

private def box30328_25_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram566_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram566_left : Option (Grid 12) := box30328_25_gram566_leftRows.map Grid.ofRows
private theorem box30328_25_gram566_left_eq : splitChild? row30328Orientation.signs box30328_25_gram566_run0 0 0 0 7 (140544712837054) false = box30328_25_gram566_left := by decide +kernel

private def box30328_25_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram566_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram566_right : Option (Grid 12) := box30328_25_gram566_rightRows.map Grid.ofRows
private theorem box30328_25_gram566_right_eq : splitChild? row30328Orientation.signs box30328_25_gram566_run0 0 0 0 7 (140544712837054) true = box30328_25_gram566_right := by decide +kernel

private def box30328_25_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram566_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_25_gram567_run0 : Option (Grid 12) := box30328_25_gram567_run0Rows.map Grid.ofRows
private theorem box30328_25_gram567_run0_eq : (box30328_25_gram566_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_25_gram567_run0 := by decide +kernel

private theorem box30328_25_gram567_run : box30328_25_gram566_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_25_gram567_run0 :=
  box30328_25_gram567_run0_eq

private def box30328_25_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram567_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram567_left : Option (Grid 12) := box30328_25_gram567_leftRows.map Grid.ofRows
private theorem box30328_25_gram567_left_eq : splitChild? row30328Orientation.signs box30328_25_gram567_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram567_left := by decide +kernel

private def box30328_25_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram567_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram567_right : Option (Grid 12) := box30328_25_gram567_rightRows.map Grid.ofRows
private theorem box30328_25_gram567_right_eq : splitChild? row30328Orientation.signs box30328_25_gram567_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram567_right := by decide +kernel

private def box30328_25_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram567_left.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram568_run0 : Option (Grid 12) := box30328_25_gram568_run0Rows.map Grid.ofRows
private theorem box30328_25_gram568_run0_eq : (box30328_25_gram567_left.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_25_gram568_run0 := by decide +kernel

private theorem box30328_25_gram568_run : box30328_25_gram567_left.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_25_gram568_run0 :=
  box30328_25_gram568_run0_eq

private def box30328_25_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram568_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram568_left : Option (Grid 12) := box30328_25_gram568_leftRows.map Grid.ofRows
private theorem box30328_25_gram568_left_eq : splitChild? row30328Orientation.signs box30328_25_gram568_run0 0 0 0 5 (129203739988456) false = box30328_25_gram568_left := by decide +kernel

private def box30328_25_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram568_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram568_right : Option (Grid 12) := box30328_25_gram568_rightRows.map Grid.ofRows
private theorem box30328_25_gram568_right_eq : splitChild? row30328Orientation.signs box30328_25_gram568_run0 0 0 0 5 (129203739988456) true = box30328_25_gram568_right := by decide +kernel

private def box30328_25_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram568_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_25_gram569_run0 : Option (Grid 12) := box30328_25_gram569_run0Rows.map Grid.ofRows
private theorem box30328_25_gram569_run0_eq : (box30328_25_gram568_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_25_gram569_run0 := by decide +kernel

private theorem box30328_25_gram569_run : box30328_25_gram568_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_25_gram569_run0 :=
  box30328_25_gram569_run0_eq

private def box30328_25_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram569_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram569_left : Option (Grid 12) := box30328_25_gram569_leftRows.map Grid.ofRows
private theorem box30328_25_gram569_left_eq : splitChild? row30328Orientation.signs box30328_25_gram569_run0 0 0 0 7 (129203739988456) false = box30328_25_gram569_left := by decide +kernel

private def box30328_25_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram569_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram569_right : Option (Grid 12) := box30328_25_gram569_rightRows.map Grid.ofRows
private theorem box30328_25_gram569_right_eq : splitChild? row30328Orientation.signs box30328_25_gram569_run0 0 0 0 7 (129203739988456) true = box30328_25_gram569_right := by decide +kernel

private def box30328_25_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram569_left.bind (run row30328Orientation.signs 32 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072b052b3a072a05310b2103210b073a3723172a072b052b271b3a072a032a071a5b073a372a172a072b052b3a0b2a072a032703120a372a07272a0327072507120))).map Grid.toRows)
private def box30328_25_gram570_run0 : Option (Grid 12) := box30328_25_gram570_run0Rows.map Grid.ofRows
private theorem box30328_25_gram570_run0_eq : (box30328_25_gram569_left.bind (run row30328Orientation.signs 32 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072b052b3a072a05310b2103210b073a3723172a072b052b271b3a072a032a071a5b073a372a172a072b052b3a0b2a072a032703120a372a07272a0327072507120)) = box30328_25_gram570_run0 := by decide +kernel

private def box30328_25_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram570_run0.bind (run row30328Orientation.signs 28 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072))).map Grid.toRows)
private def box30328_25_gram570_run32 : Option (Grid 12) := box30328_25_gram570_run32Rows.map Grid.ofRows
private theorem box30328_25_gram570_run32_eq : (box30328_25_gram570_run0.bind (run row30328Orientation.signs 28 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072)) = box30328_25_gram570_run32 := by decide +kernel

private theorem box30328_25_gram570_run : box30328_25_gram569_left.bind (run row30328Orientation.signs 60 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072b052b3a072a05310b2103210b073a3723172a072b052b271b3a072a032a071a5b073a372a172a072b052b3a0b2a072a032703120a372a07272a0327072507120) = box30328_25_gram570_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072b052b3a072a05310b2103210b073a3723172a072b052b271b3a072a032a071a5b073a372a172a072b052b3a0b2a072a032703120a372a07272a0327072507120 box30328_25_gram570_run0_eq (box30328_25_gram570_run32_eq)

def box30328_25_gram570 : Tree 12 := .close 60 0x653263b865838653637265b072a086505320321063b853b7b07380738753a07265b072a0b3703170865053b7b073807365723172a0726072b052b3a072a05310b2103210b073a3723172a072b052b271b3a072a032a071a5b073a372a172a072b052b3a0b2a072a032703120a372a07272a0327072507120
private theorem box30328_25_gram570_checked : box30328_25_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram569_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram570_run (by decide +kernel)

private def box30328_25_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram569_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265a0865031505320321063b853b73172a072605265a0b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b2a7b0a5a0738073a072327072507230))).map Grid.toRows)
private def box30328_25_gram571_run0 : Option (Grid 12) := box30328_25_gram571_run0Rows.map Grid.ofRows
private theorem box30328_25_gram571_run0_eq : (box30328_25_gram569_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265a0865031505320321063b853b73172a072605265a0b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b2a7b0a5a0738073a072327072507230)) = box30328_25_gram571_run0 := by decide +kernel

private def box30328_25_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram571_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653637265a086503150))).map Grid.toRows)
private def box30328_25_gram571_run32 : Option (Grid 12) := box30328_25_gram571_run32Rows.map Grid.ofRows
private theorem box30328_25_gram571_run32_eq : (box30328_25_gram571_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653637265a086503150)) = box30328_25_gram571_run32 := by decide +kernel

private theorem box30328_25_gram571_run : box30328_25_gram569_right.bind (run row30328Orientation.signs 40 0x7632321063b88653637265a0865031505320321063b853b73172a072605265a0b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b2a7b0a5a0738073a072327072507230) = box30328_25_gram571_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7632321063b88653637265a0865031505320321063b853b73172a072605265a0b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b2a7b0a5a0738073a072327072507230 box30328_25_gram571_run0_eq (box30328_25_gram571_run32_eq)

def box30328_25_gram571 : Tree 12 := .close 40 0x7632321063b88653637265a0865031505320321063b853b73172a072605265a0b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b2a7b0a5a0738073a072327072507230
private theorem box30328_25_gram571_checked : box30328_25_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram569_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram571_run (by decide +kernel)

def box30328_25_gram569 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (129203739988456) box30328_25_gram570 box30328_25_gram571
private theorem box30328_25_gram569_checked : box30328_25_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram568_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram569_run box30328_25_gram569_left_eq box30328_25_gram569_right_eq box30328_25_gram570_checked box30328_25_gram571_checked

private def box30328_25_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram568_right.bind (run row30328Orientation.signs 7 0xb05272a0b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_25_gram572_run0 : Option (Grid 12) := box30328_25_gram572_run0Rows.map Grid.ofRows
private theorem box30328_25_gram572_run0_eq : (box30328_25_gram568_right.bind (run row30328Orientation.signs 7 0xb05272a0b210a0b5b0a5b0522150)) = box30328_25_gram572_run0 := by decide +kernel

private theorem box30328_25_gram572_run : box30328_25_gram568_right.bind (run row30328Orientation.signs 7 0xb05272a0b210a0b5b0a5b0522150) = box30328_25_gram572_run0 :=
  box30328_25_gram572_run0_eq

private def box30328_25_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram572_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram572_left : Option (Grid 12) := box30328_25_gram572_leftRows.map Grid.ofRows
private theorem box30328_25_gram572_left_eq : splitChild? row30328Orientation.signs box30328_25_gram572_run0 0 0 0 7 (129203739988456) false = box30328_25_gram572_left := by decide +kernel

private def box30328_25_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram572_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram572_right : Option (Grid 12) := box30328_25_gram572_rightRows.map Grid.ofRows
private theorem box30328_25_gram572_right_eq : splitChild? row30328Orientation.signs box30328_25_gram572_run0 0 0 0 7 (129203739988456) true = box30328_25_gram572_right := by decide +kernel

private def box30328_25_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram572_left.bind (run row30328Orientation.signs 32 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072b052b3a0b2a03210b0736572a3723172a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a071a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_25_gram573_run0 : Option (Grid 12) := box30328_25_gram573_run0Rows.map Grid.ofRows
private theorem box30328_25_gram573_run0_eq : (box30328_25_gram572_left.bind (run row30328Orientation.signs 32 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072b052b3a0b2a03210b0736572a3723172a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a071a5a372a172a07272a0327071203120)) = box30328_25_gram573_run0 := by decide +kernel

private def box30328_25_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram573_run0.bind (run row30328Orientation.signs 31 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072))).map Grid.toRows)
private def box30328_25_gram573_run32 : Option (Grid 12) := box30328_25_gram573_run32Rows.map Grid.ofRows
private theorem box30328_25_gram573_run32_eq : (box30328_25_gram573_run0.bind (run row30328Orientation.signs 31 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072)) = box30328_25_gram573_run32 := by decide +kernel

private theorem box30328_25_gram573_run : box30328_25_gram572_left.bind (run row30328Orientation.signs 63 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072b052b3a0b2a03210b0736572a3723172a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a071a5a372a172a07272a0327071203120) = box30328_25_gram573_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072b052b3a0b2a03210b0736572a3723172a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a071a5a372a172a07272a0327071203120 box30328_25_gram573_run0_eq (box30328_25_gram573_run32_eq)

def box30328_25_gram573 : Tree 12 := .close 63 0x7063605263b865836372865286a072a063b882b6a853a25382538650823053103210a8b780738753317053b7a372317272a0b37053103210b07331726072b052b3a0b2a03210b0736572a3723172a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a071a5a372a172a07272a0327071203120
private theorem box30328_25_gram573_checked : box30328_25_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram572_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram573_run (by decide +kernel)

private def box30328_25_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram572_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5b073a372a1723172a072b0526052a8b0b3a0b2a072a03270865071a5a6726572a372a172a072b052605272a0a1207120b210b2a7b0a5a0738073657272303120))).map Grid.toRows)
private def box30328_25_gram574_run0 : Option (Grid 12) := box30328_25_gram574_run0Rows.map Grid.ofRows
private theorem box30328_25_gram574_run0_eq : (box30328_25_gram572_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5b073a372a1723172a072b0526052a8b0b3a0b2a072a03270865071a5a6726572a372a172a072b052605272a0a1207120b210b2a7b0a5a0738073657272303120)) = box30328_25_gram574_run0 := by decide +kernel

private def box30328_25_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram574_run0.bind (run row30328Orientation.signs 24 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5))).map Grid.toRows)
private def box30328_25_gram574_run32 : Option (Grid 12) := box30328_25_gram574_run32Rows.map Grid.ofRows
private theorem box30328_25_gram574_run32_eq : (box30328_25_gram574_run0.bind (run row30328Orientation.signs 24 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5)) = box30328_25_gram574_run32 := by decide +kernel

private theorem box30328_25_gram574_run : box30328_25_gram572_right.bind (run row30328Orientation.signs 56 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5b073a372a1723172a072b0526052a8b0b3a0b2a072a03270865071a5a6726572a372a172a072b052605272a0a1207120b210b2a7b0a5a0738073657272303120) = box30328_25_gram574_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5b073a372a1723172a072b0526052a8b0b3a0b2a072a03270865071a5a6726572a372a172a072b052605272a0a1207120b210b2a7b0a5a0738073657272303120 box30328_25_gram574_run0_eq (box30328_25_gram574_run32_eq)

def box30328_25_gram574 : Tree 12 := .close 56 0x865353826372763285326532321063b882b68653825365b086a063703170b250a83082305310321063b853b780b671a5b073a372a1723172a072b0526052a8b0b3a0b2a072a03270865071a5a6726572a372a172a072b052605272a0a1207120b210b2a7b0a5a0738073657272303120
private theorem box30328_25_gram574_checked : box30328_25_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram572_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram574_run (by decide +kernel)

def box30328_25_gram572 : Tree 12 := .split 7 0xb05272a0b210a0b5b0a5b0522150 0 7 (129203739988456) box30328_25_gram573 box30328_25_gram574
private theorem box30328_25_gram572_checked : box30328_25_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram568_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram572_run box30328_25_gram572_left_eq box30328_25_gram572_right_eq box30328_25_gram573_checked box30328_25_gram574_checked

def box30328_25_gram568 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (129203739988456) box30328_25_gram569 box30328_25_gram572
private theorem box30328_25_gram568_checked : box30328_25_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram567_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram568_run box30328_25_gram568_left_eq box30328_25_gram568_right_eq box30328_25_gram569_checked box30328_25_gram572_checked

private def box30328_25_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram567_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75))).map Grid.toRows)
private def box30328_25_gram575_run0 : Option (Grid 12) := box30328_25_gram575_run0Rows.map Grid.ofRows
private theorem box30328_25_gram575_run0_eq : (box30328_25_gram567_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75)) = box30328_25_gram575_run0 := by decide +kernel

private theorem box30328_25_gram575_run : box30328_25_gram567_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75) = box30328_25_gram575_run0 :=
  box30328_25_gram575_run0_eq

private def box30328_25_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram575_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram575_left : Option (Grid 12) := box30328_25_gram575_leftRows.map Grid.ofRows
private theorem box30328_25_gram575_left_eq : splitChild? row30328Orientation.signs box30328_25_gram575_run0 0 0 0 5 (129203739988456) false = box30328_25_gram575_left := by decide +kernel

private def box30328_25_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram575_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram575_right : Option (Grid 12) := box30328_25_gram575_rightRows.map Grid.ofRows
private theorem box30328_25_gram575_right_eq : splitChild? row30328Orientation.signs box30328_25_gram575_run0 0 0 0 5 (129203739988456) true = box30328_25_gram575_right := by decide +kernel

private def box30328_25_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram575_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150))).map Grid.toRows)
private def box30328_25_gram576_run0 : Option (Grid 12) := box30328_25_gram576_run0Rows.map Grid.ofRows
private theorem box30328_25_gram576_run0_eq : (box30328_25_gram575_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150)) = box30328_25_gram576_run0 := by decide +kernel

private theorem box30328_25_gram576_run : box30328_25_gram575_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150) = box30328_25_gram576_run0 :=
  box30328_25_gram576_run0_eq

private def box30328_25_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram576_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram576_left : Option (Grid 12) := box30328_25_gram576_leftRows.map Grid.ofRows
private theorem box30328_25_gram576_left_eq : splitChild? row30328Orientation.signs box30328_25_gram576_run0 0 0 0 7 (129203739988456) false = box30328_25_gram576_left := by decide +kernel

private def box30328_25_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram576_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram576_right : Option (Grid 12) := box30328_25_gram576_rightRows.map Grid.ofRows
private theorem box30328_25_gram576_right_eq : splitChild? row30328Orientation.signs box30328_25_gram576_run0 0 0 0 7 (129203739988456) true = box30328_25_gram576_right := by decide +kernel

private def box30328_25_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram576_left.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075a0727251715071207210))).map Grid.toRows)
private def box30328_25_gram577_run0 : Option (Grid 12) := box30328_25_gram577_run0Rows.map Grid.ofRows
private theorem box30328_25_gram577_run0_eq : (box30328_25_gram576_left.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075a0727251715071207210)) = box30328_25_gram577_run0 := by decide +kernel

private theorem box30328_25_gram577_run : box30328_25_gram576_left.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075a0727251715071207210) = box30328_25_gram577_run0 :=
  box30328_25_gram577_run0_eq

def box30328_25_gram577 : Tree 12 := .close 10 0xb750b0a750a7b0a5a075a0727251715071207210
private theorem box30328_25_gram577_checked : box30328_25_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram576_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram577_run (by decide +kernel)

private def box30328_25_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram576_right.bind (run row30328Orientation.signs 32 0x653065205320321063b853b7b3a565836073865365726372607272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a086505320a120712053a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_25_gram578_run0 : Option (Grid 12) := box30328_25_gram578_run0Rows.map Grid.ofRows
private theorem box30328_25_gram578_run0_eq : (box30328_25_gram576_right.bind (run row30328Orientation.signs 32 0x653065205320321063b853b7b3a565836073865365726372607272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a086505320a120712053a7a07380736572a372a072607232707230)) = box30328_25_gram578_run0 := by decide +kernel

private def box30328_25_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram578_run0.bind (run row30328Orientation.signs 9 0x653065205320321063b853b7b3a565836073))).map Grid.toRows)
private def box30328_25_gram578_run32 : Option (Grid 12) := box30328_25_gram578_run32Rows.map Grid.ofRows
private theorem box30328_25_gram578_run32_eq : (box30328_25_gram578_run0.bind (run row30328Orientation.signs 9 0x653065205320321063b853b7b3a565836073)) = box30328_25_gram578_run32 := by decide +kernel

private theorem box30328_25_gram578_run : box30328_25_gram576_right.bind (run row30328Orientation.signs 41 0x653065205320321063b853b7b3a565836073865365726372607272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a086505320a120712053a7a07380736572a372a072607232707230) = box30328_25_gram578_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x653065205320321063b853b7b3a565836073865365726372607272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a086505320a120712053a7a07380736572a372a072607232707230 box30328_25_gram578_run0_eq (box30328_25_gram578_run32_eq)

def box30328_25_gram578 : Tree 12 := .close 41 0x653065205320321063b853b7b3a565836073865365726372607272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a086505320a120712053a7a07380736572a372a072607232707230
private theorem box30328_25_gram578_checked : box30328_25_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram576_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram578_run (by decide +kernel)

def box30328_25_gram576 : Tree 12 := .split 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150 0 7 (129203739988456) box30328_25_gram577 box30328_25_gram578
private theorem box30328_25_gram576_checked : box30328_25_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram575_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram576_run box30328_25_gram576_left_eq box30328_25_gram576_right_eq box30328_25_gram577_checked box30328_25_gram578_checked

private def box30328_25_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram575_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b0a5b052a1b7b3a7b2a671202150))).map Grid.toRows)
private def box30328_25_gram579_run0 : Option (Grid 12) := box30328_25_gram579_run0Rows.map Grid.ofRows
private theorem box30328_25_gram579_run0_eq : (box30328_25_gram575_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b0a5b052a1b7b3a7b2a671202150)) = box30328_25_gram579_run0 := by decide +kernel

private theorem box30328_25_gram579_run : box30328_25_gram575_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b0a5b052a1b7b3a7b2a671202150) = box30328_25_gram579_run0 :=
  box30328_25_gram579_run0_eq

private def box30328_25_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram579_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram579_left : Option (Grid 12) := box30328_25_gram579_leftRows.map Grid.ofRows
private theorem box30328_25_gram579_left_eq : splitChild? row30328Orientation.signs box30328_25_gram579_run0 0 0 0 7 (129203739988456) false = box30328_25_gram579_left := by decide +kernel

private def box30328_25_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram579_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram579_right : Option (Grid 12) := box30328_25_gram579_rightRows.map Grid.ofRows
private theorem box30328_25_gram579_right_eq : splitChild? row30328Orientation.signs box30328_25_gram579_run0 0 0 0 7 (129203739988456) true = box30328_25_gram579_right := by decide +kernel

private def box30328_25_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram579_left.bind (run row30328Orientation.signs 32 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275b073a3723172a0726072b3a072a032a05310a2b5b1a571a5a175a3723172a072b05272a032a03120b210b0a7b1a571a586756572a372a172a07272a032707120))).map Grid.toRows)
private def box30328_25_gram580_run0 : Option (Grid 12) := box30328_25_gram580_run0Rows.map Grid.ofRows
private theorem box30328_25_gram580_run0_eq : (box30328_25_gram579_left.bind (run row30328Orientation.signs 32 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275b073a3723172a0726072b3a072a032a05310a2b5b1a571a5a175a3723172a072b05272a032a03120b210b0a7b1a571a586756572a372a172a07272a032707120)) = box30328_25_gram580_run0 := by decide +kernel

private def box30328_25_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram580_run0.bind (run row30328Orientation.signs 29 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275))).map Grid.toRows)
private def box30328_25_gram580_run32 : Option (Grid 12) := box30328_25_gram580_run32Rows.map Grid.ofRows
private theorem box30328_25_gram580_run32_eq : (box30328_25_gram580_run0.bind (run row30328Orientation.signs 29 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275)) = box30328_25_gram580_run32 := by decide +kernel

private theorem box30328_25_gram580_run : box30328_25_gram579_left.bind (run row30328Orientation.signs 61 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275b073a3723172a0726072b3a072a032a05310a2b5b1a571a5a175a3723172a072b05272a032a03120b210b0a7b1a571a586756572a372a172a07272a032707120) = box30328_25_gram580_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275b073a3723172a0726072b3a072a032a05310a2b5b1a571a5a175a3723172a072b05272a032a03120b210b0a7b1a571a586756572a372a172a07272a032707120 box30328_25_gram580_run0_eq (box30328_25_gram580_run32_eq)

def box30328_25_gram580 : Tree 12 := .close 61 0x327672b576856385b265658387538653637265325310b210321063b853b78673b073875372a0b37063703170b310531063b853b7a2b5b3a5b275b073a3723172a0726072b3a072a032a05310a2b5b1a571a5a175a3723172a072b05272a032a03120b210b0a7b1a571a586756572a372a172a07272a032707120
private theorem box30328_25_gram580_checked : box30328_25_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram579_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram580_run (by decide +kernel)

private def box30328_25_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram579_right.bind (run row30328Orientation.signs 32 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6a2b53172a0726072b052b271b3a072a032a08650a2b5b1a571a5a1756572a372a172a0726072b05272a0a12071203120b210b2a7b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_25_gram581_run0 : Option (Grid 12) := box30328_25_gram581_run0Rows.map Grid.ofRows
private theorem box30328_25_gram581_run0_eq : (box30328_25_gram579_right.bind (run row30328Orientation.signs 32 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6a2b53172a0726072b052b271b3a072a032a08650a2b5b1a571a5a1756572a372a172a0726072b05272a0a12071203120b210b2a7b0a7a0738073a07232707230)) = box30328_25_gram581_run0 := by decide +kernel

private def box30328_25_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram581_run0.bind (run row30328Orientation.signs 17 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6))).map Grid.toRows)
private def box30328_25_gram581_run32 : Option (Grid 12) := box30328_25_gram581_run32Rows.map Grid.ofRows
private theorem box30328_25_gram581_run32_eq : (box30328_25_gram581_run0.bind (run row30328Orientation.signs 17 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6)) = box30328_25_gram581_run32 := by decide +kernel

private theorem box30328_25_gram581_run : box30328_25_gram579_right.bind (run row30328Orientation.signs 49 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6a2b53172a0726072b052b271b3a072a032a08650a2b5b1a571a5a1756572a372a172a0726072b05272a0a12071203120b210b2a7b0a7a0738073a07232707230) = box30328_25_gram581_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6a2b53172a0726072b052b271b3a072a032a08650a2b5b1a571a5a1756572a372a172a0726072b05272a0a12071203120b210b2a7b0a7a0738073a07232707230 box30328_25_gram581_run0_eq (box30328_25_gram581_run32_eq)

def box30328_25_gram581 : Tree 12 := .close 49 0x8765658387638653637287327632653272a0873082305310321063b853b782b680b6a2b53172a0726072b052b271b3a072a032a08650a2b5b1a571a5a1756572a372a172a0726072b05272a0a12071203120b210b2a7b0a7a0738073a07232707230
private theorem box30328_25_gram581_checked : box30328_25_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram579_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram581_run (by decide +kernel)

def box30328_25_gram579 : Tree 12 := .split 10 0x72a0a0b571a5b0a5b052a1b7b3a7b2a671202150 0 7 (129203739988456) box30328_25_gram580 box30328_25_gram581
private theorem box30328_25_gram579_checked : box30328_25_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram575_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram579_run box30328_25_gram579_left_eq box30328_25_gram579_right_eq box30328_25_gram580_checked box30328_25_gram581_checked

def box30328_25_gram575 : Tree 12 := .split 3 0x65a787b5ba75 0 5 (129203739988456) box30328_25_gram576 box30328_25_gram579
private theorem box30328_25_gram575_checked : box30328_25_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram567_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram575_run box30328_25_gram575_left_eq box30328_25_gram575_right_eq box30328_25_gram576_checked box30328_25_gram579_checked

def box30328_25_gram567 : Tree 12 := .split 2 0x63723270 5 7 (-147067109458813) box30328_25_gram568 box30328_25_gram575
private theorem box30328_25_gram567_checked : box30328_25_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram566_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram567_run box30328_25_gram567_left_eq box30328_25_gram567_right_eq box30328_25_gram568_checked box30328_25_gram575_checked

private def box30328_25_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram566_right.bind (run row30328Orientation.signs 11 0x605272a660a2a672a07380736572a372637232707230))).map Grid.toRows)
private def box30328_25_gram582_run0 : Option (Grid 12) := box30328_25_gram582_run0Rows.map Grid.ofRows
private theorem box30328_25_gram582_run0_eq : (box30328_25_gram566_right.bind (run row30328Orientation.signs 11 0x605272a660a2a672a07380736572a372637232707230)) = box30328_25_gram582_run0 := by decide +kernel

private theorem box30328_25_gram582_run : box30328_25_gram566_right.bind (run row30328Orientation.signs 11 0x605272a660a2a672a07380736572a372637232707230) = box30328_25_gram582_run0 :=
  box30328_25_gram582_run0_eq

private def box30328_25_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram582_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram582_left : Option (Grid 12) := box30328_25_gram582_leftRows.map Grid.ofRows
private theorem box30328_25_gram582_left_eq : splitChild? row30328Orientation.signs box30328_25_gram582_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram582_left := by decide +kernel

private def box30328_25_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram582_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram582_right : Option (Grid 12) := box30328_25_gram582_rightRows.map Grid.ofRows
private theorem box30328_25_gram582_right_eq : splitChild? row30328Orientation.signs box30328_25_gram582_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram582_right := by decide +kernel

private def box30328_25_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram582_left.bind (run row30328Orientation.signs 32 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372b052605287b086a0b3a0b2a0a850a83063b880b6a0b5a6726572a372b052b3a0b2a072a03270865080b6a0b5a372b05260528650b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_25_gram583_run0 : Option (Grid 12) := box30328_25_gram583_run0Rows.map Grid.ofRows
private theorem box30328_25_gram583_run0_eq : (box30328_25_gram582_left.bind (run row30328Orientation.signs 32 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372b052605287b086a0b3a0b2a0a850a83063b880b6a0b5a6726572a372b052b3a0b2a072a03270865080b6a0b5a372b05260528650b210b2a7b0a7b0a5ba756572)) = box30328_25_gram583_run0 := by decide +kernel

private def box30328_25_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram583_run0.bind (run row30328Orientation.signs 18 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372))).map Grid.toRows)
private def box30328_25_gram583_run32 : Option (Grid 12) := box30328_25_gram583_run32Rows.map Grid.ofRows
private theorem box30328_25_gram583_run32_eq : (box30328_25_gram583_run0.bind (run row30328Orientation.signs 18 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372)) = box30328_25_gram583_run32 := by decide +kernel

private theorem box30328_25_gram583_run : box30328_25_gram582_left.bind (run row30328Orientation.signs 50 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372b052605287b086a0b3a0b2a0a850a83063b880b6a0b5a6726572a372b052b3a0b2a072a03270865080b6a0b5a372b05260528650b210b2a7b0a7b0a5ba756572) = box30328_25_gram583_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372b052605287b086a0b3a0b2a0a850a83063b880b6a0b5a6726572a372b052b3a0b2a072a03270865080b6a0b5a372b05260528650b210b2a7b0a7b0a5ba756572 box30328_25_gram583_run0_eq (box30328_25_gram583_run32_eq)

def box30328_25_gram583 : Tree 12 := .close 50 0x80768675876565838073706387b05380637087307630652063b853b780b6807360735372b052605287b086a0b3a0b2a0a850a83063b880b6a0b5a6726572a372b052b3a0b2a072a03270865080b6a0b5a372b05260528650b210b2a7b0a7b0a5ba756572
private theorem box30328_25_gram583_checked : box30328_25_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram582_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram583_run (by decide +kernel)

private def box30328_25_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram582_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b88675607365728052b3a0873063b8a3b782b68052b3a072a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram584_run0 : Option (Grid 12) := box30328_25_gram584_run0Rows.map Grid.ofRows
private theorem box30328_25_gram584_run0_eq : (box30328_25_gram582_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b88675607365728052b3a0873063b8a3b782b68052b3a072a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75)) = box30328_25_gram584_run0 := by decide +kernel

private def box30328_25_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram584_run0.bind (run row30328Orientation.signs 4 0x763063b8b3878675))).map Grid.toRows)
private def box30328_25_gram584_run32 : Option (Grid 12) := box30328_25_gram584_run32Rows.map Grid.ofRows
private theorem box30328_25_gram584_run32_eq : (box30328_25_gram584_run0.bind (run row30328Orientation.signs 4 0x763063b8b3878675)) = box30328_25_gram584_run32 := by decide +kernel

private theorem box30328_25_gram584_run : box30328_25_gram582_right.bind (run row30328Orientation.signs 36 0x763063b8b38786758765607360528730652063b88675607365728052b3a0873063b8a3b782b68052b3a072a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75) = box30328_25_gram584_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b8b38786758765607360528730652063b88675607365728052b3a0873063b8a3b782b68052b3a072a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75 box30328_25_gram584_run0_eq (box30328_25_gram584_run32_eq)

def box30328_25_gram584 : Tree 12 := .close 36 0x763063b8b38786758765607360528730652063b88675607365728052b3a0873063b8a3b782b68052b3a072a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75
private theorem box30328_25_gram584_checked : box30328_25_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram582_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram584_run (by decide +kernel)

def box30328_25_gram582 : Tree 12 := .split 11 0x605272a660a2a672a07380736572a372637232707230 5 7 (-147067109458813) box30328_25_gram583 box30328_25_gram584
private theorem box30328_25_gram582_checked : box30328_25_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram566_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram582_run box30328_25_gram582_left_eq box30328_25_gram582_right_eq box30328_25_gram583_checked box30328_25_gram584_checked

def box30328_25_gram566 : Tree 12 := .split 1 0x2150 0 7 (140544712837054) box30328_25_gram567 box30328_25_gram582
theorem box30328_25_gram566_checked : box30328_25_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram565_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram566_run box30328_25_gram566_left_eq box30328_25_gram566_right_eq box30328_25_gram567_checked box30328_25_gram582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
