module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram383_run : box30328_15_gram327_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram327_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram327_right

private def box30328_15_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_right 0 0 0 7 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram383_left : Option (Grid 12) := box30328_15_gram383_leftRows.map Grid.ofRows
private theorem box30328_15_gram383_left_eq : splitChild? row30328Orientation.signs box30328_15_gram327_right 0 0 0 7 (160479671668762) false = box30328_15_gram383_left := by decide +kernel

private def box30328_15_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_right 0 0 0 7 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram383_right : Option (Grid 12) := box30328_15_gram383_rightRows.map Grid.ofRows
private theorem box30328_15_gram383_right_eq : splitChild? row30328Orientation.signs box30328_15_gram327_right 0 0 0 7 (160479671668762) true = box30328_15_gram383_right := by decide +kernel

private theorem box30328_15_gram384_run : box30328_15_gram383_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram383_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram383_left

private def box30328_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram383_left 0 0 5 7 (-163308232647400) false).map Grid.toRows)
private def box30328_15_gram384_left : Option (Grid 12) := box30328_15_gram384_leftRows.map Grid.ofRows
private theorem box30328_15_gram384_left_eq : splitChild? row30328Orientation.signs box30328_15_gram383_left 0 0 5 7 (-163308232647400) false = box30328_15_gram384_left := by decide +kernel

private def box30328_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram383_left 0 0 5 7 (-163308232647400) true).map Grid.toRows)
private def box30328_15_gram384_right : Option (Grid 12) := box30328_15_gram384_rightRows.map Grid.ofRows
private theorem box30328_15_gram384_right_eq : splitChild? row30328Orientation.signs box30328_15_gram383_left 0 0 5 7 (-163308232647400) true = box30328_15_gram384_right := by decide +kernel

private def box30328_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram384_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram385_run0 : Option (Grid 12) := box30328_15_gram385_run0Rows.map Grid.ofRows
private theorem box30328_15_gram385_run0_eq : (box30328_15_gram384_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram385_run0 := by decide +kernel

private theorem box30328_15_gram385_run : box30328_15_gram384_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram385_run0 :=
  box30328_15_gram385_run0_eq

def box30328_15_gram385 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram385_checked : box30328_15_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram385_run (by decide +kernel)

private def box30328_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram384_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_15_gram386_run0 : Option (Grid 12) := box30328_15_gram386_run0Rows.map Grid.ofRows
private theorem box30328_15_gram386_run0_eq : (box30328_15_gram384_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_15_gram386_run0 := by decide +kernel

private theorem box30328_15_gram386_run : box30328_15_gram384_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_15_gram386_run0 :=
  box30328_15_gram386_run0_eq

private def box30328_15_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram386_run0 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram386_left : Option (Grid 12) := box30328_15_gram386_leftRows.map Grid.ofRows
private theorem box30328_15_gram386_left_eq : splitChild? row30328Orientation.signs box30328_15_gram386_run0 0 0 0 5 (183611521031369) false = box30328_15_gram386_left := by decide +kernel

private def box30328_15_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram386_run0 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram386_right : Option (Grid 12) := box30328_15_gram386_rightRows.map Grid.ofRows
private theorem box30328_15_gram386_right_eq : splitChild? row30328Orientation.signs box30328_15_gram386_run0 0 0 0 5 (183611521031369) true = box30328_15_gram386_right := by decide +kernel

private def box30328_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150))).map Grid.toRows)
private def box30328_15_gram387_run0 : Option (Grid 12) := box30328_15_gram387_run0Rows.map Grid.ofRows
private theorem box30328_15_gram387_run0_eq : (box30328_15_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150)) = box30328_15_gram387_run0 := by decide +kernel

private theorem box30328_15_gram387_run : box30328_15_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150) = box30328_15_gram387_run0 :=
  box30328_15_gram387_run0_eq

private def box30328_15_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram387_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram387_left : Option (Grid 12) := box30328_15_gram387_leftRows.map Grid.ofRows
private theorem box30328_15_gram387_left_eq : splitChild? row30328Orientation.signs box30328_15_gram387_run0 0 0 0 7 (137347822306155) false = box30328_15_gram387_left := by decide +kernel

private def box30328_15_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram387_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram387_right : Option (Grid 12) := box30328_15_gram387_rightRows.map Grid.ofRows
private theorem box30328_15_gram387_right_eq : splitChild? row30328Orientation.signs box30328_15_gram387_run0 0 0 0 7 (137347822306155) true = box30328_15_gram387_right := by decide +kernel

private def box30328_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram387_left.bind (run row30328Orientation.signs 2 0x3270b0a7))).map Grid.toRows)
private def box30328_15_gram388_run0 : Option (Grid 12) := box30328_15_gram388_run0Rows.map Grid.ofRows
private theorem box30328_15_gram388_run0_eq : (box30328_15_gram387_left.bind (run row30328Orientation.signs 2 0x3270b0a7)) = box30328_15_gram388_run0 := by decide +kernel

private theorem box30328_15_gram388_run : box30328_15_gram387_left.bind (run row30328Orientation.signs 2 0x3270b0a7) = box30328_15_gram388_run0 :=
  box30328_15_gram388_run0_eq

private def box30328_15_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram388_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram388_left : Option (Grid 12) := box30328_15_gram388_leftRows.map Grid.ofRows
private theorem box30328_15_gram388_left_eq : splitChild? row30328Orientation.signs box30328_15_gram388_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram388_left := by decide +kernel

private def box30328_15_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram388_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram388_right : Option (Grid 12) := box30328_15_gram388_rightRows.map Grid.ofRows
private theorem box30328_15_gram388_right_eq : splitChild? row30328Orientation.signs box30328_15_gram388_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram388_right := by decide +kernel

private def box30328_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram388_left.bind (run row30328Orientation.signs 32 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0a1b086a0b2a032a082306520a8b7a2b572b5a0b58073a853a6726572a372b052605287b0b2a072a032a0b0a7a0b5b0a5ba75b0756572a3725370327072507150))).map Grid.toRows)
private def box30328_15_gram389_run0 : Option (Grid 12) := box30328_15_gram389_run0Rows.map Grid.ofRows
private theorem box30328_15_gram389_run0_eq : (box30328_15_gram388_left.bind (run row30328Orientation.signs 32 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0a1b086a0b2a032a082306520a8b7a2b572b5a0b58073a853a6726572a372b052605287b0b2a072a032a0b0a7a0b5b0a5ba75b0756572a3725370327072507150)) = box30328_15_gram389_run0 := by decide +kernel

private def box30328_15_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram389_run0.bind (run row30328Orientation.signs 32 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0))).map Grid.toRows)
private def box30328_15_gram389_run32 : Option (Grid 12) := box30328_15_gram389_run32Rows.map Grid.ofRows
private theorem box30328_15_gram389_run32_eq : (box30328_15_gram389_run0.bind (run row30328Orientation.signs 32 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0)) = box30328_15_gram389_run32 := by decide +kernel

private def box30328_15_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram389_run32.bind (run row30328Orientation.signs 5 0x85208276807372638253))).map Grid.toRows)
private def box30328_15_gram389_run64 : Option (Grid 12) := box30328_15_gram389_run64Rows.map Grid.ofRows
private theorem box30328_15_gram389_run64_eq : (box30328_15_gram389_run32.bind (run row30328Orientation.signs 5 0x85208276807372638253)) = box30328_15_gram389_run64 := by decide +kernel

private theorem box30328_15_gram389_run : box30328_15_gram388_left.bind (run row30328Orientation.signs 69 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0a1b086a0b2a032a082306520a8b7a2b572b5a0b58073a853a6726572a372b052605287b0b2a072a032a0b0a7a0b5b0a5ba75b0756572a3725370327072507150) = box30328_15_gram389_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0a1b086a0b2a032a082306520a8b7a2b572b5a0b58073a853a6726572a372b052605287b0b2a072a032a0b0a7a0b5b0a5ba75b0756572a3725370327072507150 box30328_15_gram389_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0 box30328_15_gram389_run32_eq (box30328_15_gram389_run64_eq))

def box30328_15_gram389 : Tree 12 := .close 69 0x85208276807372638253867263728052873287b032a08730531063b882b6a2b58253b3a2a3723172805286a0b2a032a0825082b6a2b572b5a0b571a58073a672a372b0526052a8b087b0a1b086a0b2a032a082306520a8b7a2b572b5a0b58073a853a6726572a372b052605287b0b2a072a032a0b0a7a0b5b0a5ba75b0756572a3725370327072507150
private theorem box30328_15_gram389_checked : box30328_15_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram388_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram389_run (by decide +kernel)

private def box30328_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram388_right.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram390_run0 : Option (Grid 12) := box30328_15_gram390_run0Rows.map Grid.ofRows
private theorem box30328_15_gram390_run0_eq : (box30328_15_gram388_right.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_15_gram390_run0 := by decide +kernel

private def box30328_15_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram390_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0))).map Grid.toRows)
private def box30328_15_gram390_run32 : Option (Grid 12) := box30328_15_gram390_run32Rows.map Grid.ofRows
private theorem box30328_15_gram390_run32_eq : (box30328_15_gram390_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0)) = box30328_15_gram390_run32 := by decide +kernel

private def box30328_15_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram390_run32.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5))).map Grid.toRows)
private def box30328_15_gram390_run64 : Option (Grid 12) := box30328_15_gram390_run64Rows.map Grid.ofRows
private theorem box30328_15_gram390_run64_eq : (box30328_15_gram390_run32.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5)) = box30328_15_gram390_run64 := by decide +kernel

private def box30328_15_gram390_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram390_run64.bind (run row30328Orientation.signs 13 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5))).map Grid.toRows)
private def box30328_15_gram390_run96 : Option (Grid 12) := box30328_15_gram390_run96Rows.map Grid.ofRows
private theorem box30328_15_gram390_run96_eq : (box30328_15_gram390_run64.bind (run row30328Orientation.signs 13 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5)) = box30328_15_gram390_run96 := by decide +kernel

private theorem box30328_15_gram390_run : box30328_15_gram388_right.bind (run row30328Orientation.signs 109 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_15_gram390_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_15_gram390_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0 box30328_15_gram390_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5 box30328_15_gram390_run64_eq (box30328_15_gram390_run96_eq)))

private def box30328_15_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram390_run96 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram390_left : Option (Grid 12) := box30328_15_gram390_leftRows.map Grid.ofRows
private theorem box30328_15_gram390_left_eq : splitChild? row30328Orientation.signs box30328_15_gram390_run96 0 0 0 5 (172045596350065) false = box30328_15_gram390_left := by decide +kernel

private def box30328_15_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram390_run96 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram390_right : Option (Grid 12) := box30328_15_gram390_rightRows.map Grid.ofRows
private theorem box30328_15_gram390_right_eq : splitChild? row30328Orientation.signs box30328_15_gram390_run96 0 0 0 5 (172045596350065) true = box30328_15_gram390_right := by decide +kernel

private def box30328_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram390_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310))).map Grid.toRows)
private def box30328_15_gram391_run0 : Option (Grid 12) := box30328_15_gram391_run0Rows.map Grid.ofRows
private theorem box30328_15_gram391_run0_eq : (box30328_15_gram390_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310)) = box30328_15_gram391_run0 := by decide +kernel

private def box30328_15_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram391_run0.bind (run row30328Orientation.signs 28 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5))).map Grid.toRows)
private def box30328_15_gram391_run32 : Option (Grid 12) := box30328_15_gram391_run32Rows.map Grid.ofRows
private theorem box30328_15_gram391_run32_eq : (box30328_15_gram391_run0.bind (run row30328Orientation.signs 28 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5)) = box30328_15_gram391_run32 := by decide +kernel

private theorem box30328_15_gram391_run : box30328_15_gram390_left.bind (run row30328Orientation.signs 60 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310) = box30328_15_gram391_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310 box30328_15_gram391_run0_eq (box30328_15_gram391_run32_eq)

def box30328_15_gram391 : Tree 12 := .close 60 0x76535382652063b882b6607386538253653232a0652063b8a3b753b7a2b5a0b5867360736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310
private theorem box30328_15_gram391_checked : box30328_15_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram390_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram391_run (by decide +kernel)

private def box30328_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram390_right.bind (run row30328Orientation.signs 25 0x76535382653232a063b8a3b782b6a2b5a0b5867382536372b05287b0b2a072a032a0b31063b8a0b5b0a58673875382305310))).map Grid.toRows)
private def box30328_15_gram392_run0 : Option (Grid 12) := box30328_15_gram392_run0Rows.map Grid.ofRows
private theorem box30328_15_gram392_run0_eq : (box30328_15_gram390_right.bind (run row30328Orientation.signs 25 0x76535382653232a063b8a3b782b6a2b5a0b5867382536372b05287b0b2a072a032a0b31063b8a0b5b0a58673875382305310)) = box30328_15_gram392_run0 := by decide +kernel

private theorem box30328_15_gram392_run : box30328_15_gram390_right.bind (run row30328Orientation.signs 25 0x76535382653232a063b8a3b782b6a2b5a0b5867382536372b05287b0b2a072a032a0b31063b8a0b5b0a58673875382305310) = box30328_15_gram392_run0 :=
  box30328_15_gram392_run0_eq

def box30328_15_gram392 : Tree 12 := .close 25 0x76535382653232a063b8a3b782b6a2b5a0b5867382536372b05287b0b2a072a032a0b31063b8a0b5b0a58673875382305310
private theorem box30328_15_gram392_checked : box30328_15_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram390_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram392_run (by decide +kernel)

def box30328_15_gram390 : Tree 12 := .split 109 0x63b8a2b5867363b88673a3726372b2a072a032a0b31063b8a2b5a0b58673a3726372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a17531707130b310b1a571a5a175a372a172b052b2a072a032a031707130a2b5a0b571a5a372a1723172b052b2a032a071a5b0a5a372a17272a032a07130a2b5a0b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75 0 5 (172045596350065) box30328_15_gram391 box30328_15_gram392
private theorem box30328_15_gram390_checked : box30328_15_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram388_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram390_run box30328_15_gram390_left_eq box30328_15_gram390_right_eq box30328_15_gram391_checked box30328_15_gram392_checked

def box30328_15_gram388 : Tree 12 := .split 2 0x3270b0a7 5 7 (-141590663774112) box30328_15_gram389 box30328_15_gram390
private theorem box30328_15_gram388_checked : box30328_15_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram387_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram388_run box30328_15_gram388_left_eq box30328_15_gram388_right_eq box30328_15_gram389_checked box30328_15_gram390_checked

private def box30328_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram387_right.bind (run row30328Orientation.signs 32 0x80b6b086b07680736073605287b086b086a065a0a83063b880b6b376b0768073605287b086a065a06370a850a8b7b0a58073a6726572a3726372605287b065a072a0a0b5b0a5b075a073807365726072327072507230))).map Grid.toRows)
private def box30328_15_gram393_run0 : Option (Grid 12) := box30328_15_gram393_run0Rows.map Grid.ofRows
private theorem box30328_15_gram393_run0_eq : (box30328_15_gram387_right.bind (run row30328Orientation.signs 32 0x80b6b086b07680736073605287b086b086a065a0a83063b880b6b376b0768073605287b086a065a06370a850a8b7b0a58073a6726572a3726372605287b065a072a0a0b5b0a5b075a073807365726072327072507230)) = box30328_15_gram393_run0 := by decide +kernel

private def box30328_15_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram393_run0.bind (run row30328Orientation.signs 11 0x80b6b086b07680736073605287b086b086a065a0a830))).map Grid.toRows)
private def box30328_15_gram393_run32 : Option (Grid 12) := box30328_15_gram393_run32Rows.map Grid.ofRows
private theorem box30328_15_gram393_run32_eq : (box30328_15_gram393_run0.bind (run row30328Orientation.signs 11 0x80b6b086b07680736073605287b086b086a065a0a830)) = box30328_15_gram393_run32 := by decide +kernel

private theorem box30328_15_gram393_run : box30328_15_gram387_right.bind (run row30328Orientation.signs 43 0x80b6b086b07680736073605287b086b086a065a0a83063b880b6b376b0768073605287b086a065a06370a850a8b7b0a58073a6726572a3726372605287b065a072a0a0b5b0a5b075a073807365726072327072507230) = box30328_15_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x80b6b086b07680736073605287b086b086a065a0a83063b880b6b376b0768073605287b086a065a06370a850a8b7b0a58073a6726572a3726372605287b065a072a0a0b5b0a5b075a073807365726072327072507230 box30328_15_gram393_run0_eq (box30328_15_gram393_run32_eq)

def box30328_15_gram393 : Tree 12 := .close 43 0x80b6b086b07680736073605287b086b086a065a0a83063b880b6b376b0768073605287b086a065a06370a850a8b7b0a58073a6726572a3726372605287b065a072a0a0b5b0a5b075a073807365726072327072507230
private theorem box30328_15_gram393_checked : box30328_15_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram387_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram393_run (by decide +kernel)

def box30328_15_gram387 : Tree 12 := .split 4 0xa0b5b0a7b0a52150 0 7 (137347822306155) box30328_15_gram388 box30328_15_gram393
private theorem box30328_15_gram387_checked : box30328_15_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram387_run box30328_15_gram387_left_eq box30328_15_gram387_right_eq box30328_15_gram388_checked box30328_15_gram393_checked

private def box30328_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram386_right.bind (run row30328Orientation.signs 21 0x8073a37287b0b2a032a0a8508230a8b7a0b5b0a58073a37287b032a0a0b5b0a5b075a372a05232707250))).map Grid.toRows)
private def box30328_15_gram394_run0 : Option (Grid 12) := box30328_15_gram394_run0Rows.map Grid.ofRows
private theorem box30328_15_gram394_run0_eq : (box30328_15_gram386_right.bind (run row30328Orientation.signs 21 0x8073a37287b0b2a032a0a8508230a8b7a0b5b0a58073a37287b032a0a0b5b0a5b075a372a05232707250)) = box30328_15_gram394_run0 := by decide +kernel

private theorem box30328_15_gram394_run : box30328_15_gram386_right.bind (run row30328Orientation.signs 21 0x8073a37287b0b2a032a0a8508230a8b7a0b5b0a58073a37287b032a0a0b5b0a5b075a372a05232707250) = box30328_15_gram394_run0 :=
  box30328_15_gram394_run0_eq

private def box30328_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram394_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram394_left : Option (Grid 12) := box30328_15_gram394_leftRows.map Grid.ofRows
private theorem box30328_15_gram394_left_eq : splitChild? row30328Orientation.signs box30328_15_gram394_run0 0 0 0 7 (137347822306155) false = box30328_15_gram394_left := by decide +kernel

private def box30328_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram394_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram394_right : Option (Grid 12) := box30328_15_gram394_rightRows.map Grid.ofRows
private theorem box30328_15_gram394_right_eq : splitChild? row30328Orientation.signs box30328_15_gram394_run0 0 0 0 7 (137347822306155) true = box30328_15_gram394_right := by decide +kernel

private def box30328_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram394_left.bind (run row30328Orientation.signs 32 0x10535382853282a032a0a850852082b6a085807386728052a832873287b032a0a83087308253a372805232a082b68253a37232a08670a372607287b082a032a053707250))).map Grid.toRows)
private def box30328_15_gram395_run0 : Option (Grid 12) := box30328_15_gram395_run0Rows.map Grid.ofRows
private theorem box30328_15_gram395_run0_eq : (box30328_15_gram394_left.bind (run row30328Orientation.signs 32 0x10535382853282a032a0a850852082b6a085807386728052a832873287b032a0a83087308253a372805232a082b68253a37232a08670a372607287b082a032a053707250)) = box30328_15_gram395_run0 := by decide +kernel

private def box30328_15_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram395_run0.bind (run row30328Orientation.signs 2 0x10535382))).map Grid.toRows)
private def box30328_15_gram395_run32 : Option (Grid 12) := box30328_15_gram395_run32Rows.map Grid.ofRows
private theorem box30328_15_gram395_run32_eq : (box30328_15_gram395_run0.bind (run row30328Orientation.signs 2 0x10535382)) = box30328_15_gram395_run32 := by decide +kernel

private theorem box30328_15_gram395_run : box30328_15_gram394_left.bind (run row30328Orientation.signs 34 0x10535382853282a032a0a850852082b6a085807386728052a832873287b032a0a83087308253a372805232a082b68253a37232a08670a372607287b082a032a053707250) = box30328_15_gram395_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x10535382853282a032a0a850852082b6a085807386728052a832873287b032a0a83087308253a372805232a082b68253a37232a08670a372607287b082a032a053707250 box30328_15_gram395_run0_eq (box30328_15_gram395_run32_eq)

def box30328_15_gram395 : Tree 12 := .close 34 0x10535382853282a032a0a850852082b6a085807386728052a832873287b032a0a83087308253a372805232a082b68253a37232a08670a372607287b082a032a053707250
private theorem box30328_15_gram395_checked : box30328_15_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram394_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram395_run (by decide +kernel)

private def box30328_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram394_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram396_run0 : Option (Grid 12) := box30328_15_gram396_run0Rows.map Grid.ofRows
private theorem box30328_15_gram396_run0_eq : (box30328_15_gram394_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram396_run0 := by decide +kernel

private theorem box30328_15_gram396_run : box30328_15_gram394_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram396_run0 :=
  box30328_15_gram396_run0_eq

def box30328_15_gram396 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram396_checked : box30328_15_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram394_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram396_run (by decide +kernel)

def box30328_15_gram394 : Tree 12 := .split 21 0x8073a37287b0b2a032a0a8508230a8b7a0b5b0a58073a37287b032a0a0b5b0a5b075a372a05232707250 0 7 (137347822306155) box30328_15_gram395 box30328_15_gram396
private theorem box30328_15_gram394_checked : box30328_15_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram386_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram394_run box30328_15_gram394_left_eq box30328_15_gram394_right_eq box30328_15_gram395_checked box30328_15_gram396_checked

def box30328_15_gram386 : Tree 12 := .split 2 0x65a7ba75 0 5 (183611521031369) box30328_15_gram387 box30328_15_gram394
private theorem box30328_15_gram386_checked : box30328_15_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram384_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram386_run box30328_15_gram386_left_eq box30328_15_gram386_right_eq box30328_15_gram387_checked box30328_15_gram394_checked

def box30328_15_gram384 : Tree 12 := .split 0 0x0 5 7 (-163308232647400) box30328_15_gram385 box30328_15_gram386
private theorem box30328_15_gram384_checked : box30328_15_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram383_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram384_run box30328_15_gram384_left_eq box30328_15_gram384_right_eq box30328_15_gram385_checked box30328_15_gram386_checked

private def box30328_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram383_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram397_run0 : Option (Grid 12) := box30328_15_gram397_run0Rows.map Grid.ofRows
private theorem box30328_15_gram397_run0_eq : (box30328_15_gram383_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram397_run0 := by decide +kernel

private theorem box30328_15_gram397_run : box30328_15_gram383_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram397_run0 :=
  box30328_15_gram397_run0_eq

def box30328_15_gram397 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram397_checked : box30328_15_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram383_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram397_run (by decide +kernel)

def box30328_15_gram383 : Tree 12 := .split 0 0x0 0 7 (160479671668762) box30328_15_gram384 box30328_15_gram397
theorem box30328_15_gram383_checked : box30328_15_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram327_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram383_run box30328_15_gram383_left_eq box30328_15_gram383_right_eq box30328_15_gram384_checked box30328_15_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
