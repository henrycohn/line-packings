module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_14_gram383_run : box30328_14_gram327_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram327_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram327_right

private def box30328_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_right 0 0 0 7 (160205639698576) false).map Grid.toRows)
private def box30328_14_gram383_left : Option (Grid 12) := box30328_14_gram383_leftRows.map Grid.ofRows
private theorem box30328_14_gram383_left_eq : splitChild? row30328Orientation.signs box30328_14_gram327_right 0 0 0 7 (160205639698576) false = box30328_14_gram383_left := by decide +kernel

private def box30328_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_right 0 0 0 7 (160205639698576) true).map Grid.toRows)
private def box30328_14_gram383_right : Option (Grid 12) := box30328_14_gram383_rightRows.map Grid.ofRows
private theorem box30328_14_gram383_right_eq : splitChild? row30328Orientation.signs box30328_14_gram327_right 0 0 0 7 (160205639698576) true = box30328_14_gram383_right := by decide +kernel

private theorem box30328_14_gram384_run : box30328_14_gram383_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram383_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram383_left

private def box30328_14_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram383_left 0 0 5 7 (-162901746980322) false).map Grid.toRows)
private def box30328_14_gram384_left : Option (Grid 12) := box30328_14_gram384_leftRows.map Grid.ofRows
private theorem box30328_14_gram384_left_eq : splitChild? row30328Orientation.signs box30328_14_gram383_left 0 0 5 7 (-162901746980322) false = box30328_14_gram384_left := by decide +kernel

private def box30328_14_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram383_left 0 0 5 7 (-162901746980322) true).map Grid.toRows)
private def box30328_14_gram384_right : Option (Grid 12) := box30328_14_gram384_rightRows.map Grid.ofRows
private theorem box30328_14_gram384_right_eq : splitChild? row30328Orientation.signs box30328_14_gram383_left 0 0 5 7 (-162901746980322) true = box30328_14_gram384_right := by decide +kernel

private def box30328_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram384_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram385_run0 : Option (Grid 12) := box30328_14_gram385_run0Rows.map Grid.ofRows
private theorem box30328_14_gram385_run0_eq : (box30328_14_gram384_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram385_run0 := by decide +kernel

private theorem box30328_14_gram385_run : box30328_14_gram384_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram385_run0 :=
  box30328_14_gram385_run0_eq

def box30328_14_gram385 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram385_checked : box30328_14_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram385_run (by decide +kernel)

private def box30328_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram384_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_14_gram386_run0 : Option (Grid 12) := box30328_14_gram386_run0Rows.map Grid.ofRows
private theorem box30328_14_gram386_run0_eq : (box30328_14_gram384_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_14_gram386_run0 := by decide +kernel

private theorem box30328_14_gram386_run : box30328_14_gram384_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_14_gram386_run0 :=
  box30328_14_gram386_run0_eq

private def box30328_14_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram386_run0 0 0 0 5 (183382146069542) false).map Grid.toRows)
private def box30328_14_gram386_left : Option (Grid 12) := box30328_14_gram386_leftRows.map Grid.ofRows
private theorem box30328_14_gram386_left_eq : splitChild? row30328Orientation.signs box30328_14_gram386_run0 0 0 0 5 (183382146069542) false = box30328_14_gram386_left := by decide +kernel

private def box30328_14_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram386_run0 0 0 0 5 (183382146069542) true).map Grid.toRows)
private def box30328_14_gram386_right : Option (Grid 12) := box30328_14_gram386_rightRows.map Grid.ofRows
private theorem box30328_14_gram386_right_eq : splitChild? row30328Orientation.signs box30328_14_gram386_run0 0 0 0 5 (183382146069542) true = box30328_14_gram386_right := by decide +kernel

private def box30328_14_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150))).map Grid.toRows)
private def box30328_14_gram387_run0 : Option (Grid 12) := box30328_14_gram387_run0Rows.map Grid.ofRows
private theorem box30328_14_gram387_run0_eq : (box30328_14_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150)) = box30328_14_gram387_run0 := by decide +kernel

private theorem box30328_14_gram387_run : box30328_14_gram386_left.bind (run row30328Orientation.signs 4 0xa0b5b0a7b0a52150) = box30328_14_gram387_run0 :=
  box30328_14_gram387_run0_eq

private def box30328_14_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram387_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram387_left : Option (Grid 12) := box30328_14_gram387_leftRows.map Grid.ofRows
private theorem box30328_14_gram387_left_eq : splitChild? row30328Orientation.signs box30328_14_gram387_run0 0 0 0 7 (137029133327610) false = box30328_14_gram387_left := by decide +kernel

private def box30328_14_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram387_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram387_right : Option (Grid 12) := box30328_14_gram387_rightRows.map Grid.ofRows
private theorem box30328_14_gram387_right_eq : splitChild? row30328Orientation.signs box30328_14_gram387_run0 0 0 0 7 (137029133327610) true = box30328_14_gram387_right := by decide +kernel

private def box30328_14_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram387_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7))).map Grid.toRows)
private def box30328_14_gram388_run0 : Option (Grid 12) := box30328_14_gram388_run0Rows.map Grid.ofRows
private theorem box30328_14_gram388_run0_eq : (box30328_14_gram387_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7)) = box30328_14_gram388_run0 := by decide +kernel

private theorem box30328_14_gram388_run : box30328_14_gram387_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7) = box30328_14_gram388_run0 :=
  box30328_14_gram388_run0_eq

private def box30328_14_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram388_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram388_left : Option (Grid 12) := box30328_14_gram388_leftRows.map Grid.ofRows
private theorem box30328_14_gram388_left_eq : splitChild? row30328Orientation.signs box30328_14_gram388_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram388_left := by decide +kernel

private def box30328_14_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram388_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram388_right : Option (Grid 12) := box30328_14_gram388_rightRows.map Grid.ofRows
private theorem box30328_14_gram388_right_eq : splitChild? row30328Orientation.signs box30328_14_gram388_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram388_right := by decide +kernel

private def box30328_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram388_left.bind (run row30328Orientation.signs 32 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a3723172b052a8b087b0a1b0b2a032a082508230a8b7a2b572b5a0b571a580736072b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150))).map Grid.toRows)
private def box30328_14_gram389_run0 : Option (Grid 12) := box30328_14_gram389_run0Rows.map Grid.ofRows
private theorem box30328_14_gram389_run0_eq : (box30328_14_gram388_left.bind (run row30328Orientation.signs 32 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a3723172b052a8b087b0a1b0b2a032a082508230a8b7a2b572b5a0b571a580736072b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150)) = box30328_14_gram389_run0 := by decide +kernel

private def box30328_14_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram389_run0.bind (run row30328Orientation.signs 32 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a372))).map Grid.toRows)
private def box30328_14_gram389_run32 : Option (Grid 12) := box30328_14_gram389_run32Rows.map Grid.ofRows
private theorem box30328_14_gram389_run32_eq : (box30328_14_gram389_run0.bind (run row30328Orientation.signs 32 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a372)) = box30328_14_gram389_run32 := by decide +kernel

private def box30328_14_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram389_run32.bind (run row30328Orientation.signs 21 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b586736073))).map Grid.toRows)
private def box30328_14_gram389_run64 : Option (Grid 12) := box30328_14_gram389_run64Rows.map Grid.ofRows
private theorem box30328_14_gram389_run64_eq : (box30328_14_gram389_run32.bind (run row30328Orientation.signs 21 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b586736073)) = box30328_14_gram389_run64 := by decide +kernel

private theorem box30328_14_gram389_run : box30328_14_gram388_left.bind (run row30328Orientation.signs 85 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a3723172b052a8b087b0a1b0b2a032a082508230a8b7a2b572b5a0b571a580736072b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150) = box30328_14_gram389_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a3723172b052a8b087b0a1b0b2a032a082508230a8b7a2b572b5a0b571a580736072b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150 box30328_14_gram389_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a372 box30328_14_gram389_run32_eq (box30328_14_gram389_run64_eq))

def box30328_14_gram389 : Tree 12 := .close 85 0x652060b86587867587658073805260528732653287b032a087306520531063b882b6a2b5a0b5867360738253b3a26572a37263723172b0528052b2a032a0713063b853b782b6a2b572b58253b3a2a37287b086a0b2a032a05310a2b572b5a0b571a58073a853a672a3723172b052a8b087b0a1b0b2a032a082508230a8b7a2b572b5a0b571a580736072b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150
private theorem box30328_14_gram389_checked : box30328_14_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram388_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram389_run (by decide +kernel)

private def box30328_14_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram388_right.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram390_run0 : Option (Grid 12) := box30328_14_gram390_run0Rows.map Grid.ofRows
private theorem box30328_14_gram390_run0_eq : (box30328_14_gram388_right.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_14_gram390_run0 := by decide +kernel

private def box30328_14_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram390_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a0))).map Grid.toRows)
private def box30328_14_gram390_run32 : Option (Grid 12) := box30328_14_gram390_run32Rows.map Grid.ofRows
private theorem box30328_14_gram390_run32_eq : (box30328_14_gram390_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a0)) = box30328_14_gram390_run32 := by decide +kernel

private def box30328_14_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram390_run32.bind (run row30328Orientation.signs 26 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b5))).map Grid.toRows)
private def box30328_14_gram390_run64 : Option (Grid 12) := box30328_14_gram390_run64Rows.map Grid.ofRows
private theorem box30328_14_gram390_run64_eq : (box30328_14_gram390_run32.bind (run row30328Orientation.signs 26 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b5)) = box30328_14_gram390_run64 := by decide +kernel

private theorem box30328_14_gram390_run : box30328_14_gram388_right.bind (run row30328Orientation.signs 90 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_14_gram390_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_14_gram390_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a0 box30328_14_gram390_run32_eq (box30328_14_gram390_run64_eq))

private def box30328_14_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram390_run64 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram390_left : Option (Grid 12) := box30328_14_gram390_leftRows.map Grid.ofRows
private theorem box30328_14_gram390_left_eq : splitChild? row30328Orientation.signs box30328_14_gram390_run64 0 0 0 5 (171793892884059) false = box30328_14_gram390_left := by decide +kernel

private def box30328_14_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram390_run64 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram390_right : Option (Grid 12) := box30328_14_gram390_rightRows.map Grid.ofRows
private theorem box30328_14_gram390_right_eq : splitChild? row30328Orientation.signs box30328_14_gram390_run64 0 0 0 5 (171793892884059) true = box30328_14_gram390_right := by decide +kernel

private def box30328_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram390_left.bind (run row30328Orientation.signs 32 0x7653538263b882b68653653232a0652063b8a3b753b7a2b58673607382536372b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310))).map Grid.toRows)
private def box30328_14_gram391_run0 : Option (Grid 12) := box30328_14_gram391_run0Rows.map Grid.ofRows
private theorem box30328_14_gram391_run0_eq : (box30328_14_gram390_left.bind (run row30328Orientation.signs 32 0x7653538263b882b68653653232a0652063b8a3b753b7a2b58673607382536372b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310)) = box30328_14_gram391_run0 := by decide +kernel

private def box30328_14_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram391_run0.bind (run row30328Orientation.signs 12 0x7653538263b882b68653653232a0652063b8a3b753b7a2b5))).map Grid.toRows)
private def box30328_14_gram391_run32 : Option (Grid 12) := box30328_14_gram391_run32Rows.map Grid.ofRows
private theorem box30328_14_gram391_run32_eq : (box30328_14_gram391_run0.bind (run row30328Orientation.signs 12 0x7653538263b882b68653653232a0652063b8a3b753b7a2b5)) = box30328_14_gram391_run32 := by decide +kernel

private theorem box30328_14_gram391_run : box30328_14_gram390_left.bind (run row30328Orientation.signs 44 0x7653538263b882b68653653232a0652063b8a3b753b7a2b58673607382536372b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310) = box30328_14_gram391_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7653538263b882b68653653232a0652063b8a3b753b7a2b58673607382536372b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310 box30328_14_gram391_run0_eq (box30328_14_gram391_run32_eq)

def box30328_14_gram391 : Tree 12 := .close 44 0x7653538263b882b68653653232a0652063b8a3b753b7a2b58673607382536372b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b052b2a072a032a0b31063b8a0b5b0a58673a3726372b352b052605232a082305310
private theorem box30328_14_gram391_checked : box30328_14_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram390_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram391_run (by decide +kernel)

private def box30328_14_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram390_right.bind (run row30328Orientation.signs 20 0x76535382653232a063b8a3b782b686738253637287b032a0b31063b8a0b5b0a58673875382305310))).map Grid.toRows)
private def box30328_14_gram392_run0 : Option (Grid 12) := box30328_14_gram392_run0Rows.map Grid.ofRows
private theorem box30328_14_gram392_run0_eq : (box30328_14_gram390_right.bind (run row30328Orientation.signs 20 0x76535382653232a063b8a3b782b686738253637287b032a0b31063b8a0b5b0a58673875382305310)) = box30328_14_gram392_run0 := by decide +kernel

private theorem box30328_14_gram392_run : box30328_14_gram390_right.bind (run row30328Orientation.signs 20 0x76535382653232a063b8a3b782b686738253637287b032a0b31063b8a0b5b0a58673875382305310) = box30328_14_gram392_run0 :=
  box30328_14_gram392_run0_eq

def box30328_14_gram392 : Tree 12 := .close 20 0x76535382653232a063b8a3b782b686738253637287b032a0b31063b8a0b5b0a58673875382305310
private theorem box30328_14_gram392_checked : box30328_14_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram390_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram392_run (by decide +kernel)

def box30328_14_gram390 : Tree 12 := .split 90 0x63b8a2b5867363b8a0b58673a3726372b2a072a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a0b53170b310b1a571a5a175a372a1727130a2b571a5a1723172b052b2a032a0713071a5b0a5a372a172317272a032a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a2b5a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 0 5 (171793892884059) box30328_14_gram391 box30328_14_gram392
private theorem box30328_14_gram390_checked : box30328_14_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram388_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram390_run box30328_14_gram390_left_eq box30328_14_gram390_right_eq box30328_14_gram391_checked box30328_14_gram392_checked

def box30328_14_gram388 : Tree 12 := .split 4 0xa37272a03270b0a7 5 7 (-141073294250229) box30328_14_gram389 box30328_14_gram390
private theorem box30328_14_gram388_checked : box30328_14_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram387_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram388_run box30328_14_gram388_left_eq box30328_14_gram388_right_eq box30328_14_gram389_checked box30328_14_gram390_checked

private def box30328_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram387_right.bind (run row30328Orientation.signs 32 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b58073605287b086a065a0b2a0a8b7b076a0b5b0a582738073a67265726052b2a187b065a072a032a0a850a120b0a7a0b5b0a5b075a07380736572a3726072327072507230))).map Grid.toRows)
private def box30328_14_gram393_run0 : Option (Grid 12) := box30328_14_gram393_run0Rows.map Grid.ofRows
private theorem box30328_14_gram393_run0_eq : (box30328_14_gram387_right.bind (run row30328Orientation.signs 32 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b58073605287b086a065a0b2a0a8b7b076a0b5b0a582738073a67265726052b2a187b065a072a032a0a850a120b0a7a0b5b0a5b075a07380736572a3726072327072507230)) = box30328_14_gram393_run0 := by decide +kernel

private def box30328_14_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram393_run0.bind (run row30328Orientation.signs 15 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b580736052))).map Grid.toRows)
private def box30328_14_gram393_run32 : Option (Grid 12) := box30328_14_gram393_run32Rows.map Grid.ofRows
private theorem box30328_14_gram393_run32_eq : (box30328_14_gram393_run0.bind (run row30328Orientation.signs 15 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b580736052)) = box30328_14_gram393_run32 := by decide +kernel

private theorem box30328_14_gram393_run : box30328_14_gram387_right.bind (run row30328Orientation.signs 47 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b58073605287b086a065a0b2a0a8b7b076a0b5b0a582738073a67265726052b2a187b065a072a032a0a850a120b0a7a0b5b0a5b075a07380736572a3726072327072507230) = box30328_14_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b58073605287b086a065a0b2a0a8b7b076a0b5b0a582738073a67265726052b2a187b065a072a032a0a850a120b0a7a0b5b0a5b075a07380736572a3726072327072507230 box30328_14_gram393_run0_eq (box30328_14_gram393_run32_eq)

def box30328_14_gram393 : Tree 12 := .close 47 0x8073805287b0825082b6805286a0b2a08250a8b782b6b076a0b58073605287b086a065a0b2a0a8b7b076a0b5b0a582738073a67265726052b2a187b065a072a032a0a850a120b0a7a0b5b0a5b075a07380736572a3726072327072507230
private theorem box30328_14_gram393_checked : box30328_14_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram387_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram393_run (by decide +kernel)

def box30328_14_gram387 : Tree 12 := .split 4 0xa0b5b0a7b0a52150 0 7 (137029133327610) box30328_14_gram388 box30328_14_gram393
private theorem box30328_14_gram387_checked : box30328_14_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram387_run box30328_14_gram387_left_eq box30328_14_gram387_right_eq box30328_14_gram388_checked box30328_14_gram393_checked

private def box30328_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram386_right.bind (run row30328Orientation.signs 14 0xb0a5807387b0b2a0a0b5b0a5807387b0a0b5b0a58073b075a0522150))).map Grid.toRows)
private def box30328_14_gram394_run0 : Option (Grid 12) := box30328_14_gram394_run0Rows.map Grid.ofRows
private theorem box30328_14_gram394_run0_eq : (box30328_14_gram386_right.bind (run row30328Orientation.signs 14 0xb0a5807387b0b2a0a0b5b0a5807387b0a0b5b0a58073b075a0522150)) = box30328_14_gram394_run0 := by decide +kernel

private theorem box30328_14_gram394_run : box30328_14_gram386_right.bind (run row30328Orientation.signs 14 0xb0a5807387b0b2a0a0b5b0a5807387b0a0b5b0a58073b075a0522150) = box30328_14_gram394_run0 :=
  box30328_14_gram394_run0_eq

private def box30328_14_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram394_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram394_left : Option (Grid 12) := box30328_14_gram394_leftRows.map Grid.ofRows
private theorem box30328_14_gram394_left_eq : splitChild? row30328Orientation.signs box30328_14_gram394_run0 0 0 0 7 (137029133327610) false = box30328_14_gram394_left := by decide +kernel

private def box30328_14_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram394_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram394_right : Option (Grid 12) := box30328_14_gram394_rightRows.map Grid.ofRows
private theorem box30328_14_gram394_right_eq : splitChild? row30328Orientation.signs box30328_14_gram394_run0 0 0 0 7 (137029133327610) true = box30328_14_gram394_right := by decide +kernel

private def box30328_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram394_left.bind (run row30328Orientation.signs 32 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0867087308230312082b68073805287b032a086708730823082b6a372805232a08670823082b68073a37287b032a086708073a372607287b072a032a0a3705370))).map Grid.toRows)
private def box30328_14_gram395_run0 : Option (Grid 12) := box30328_14_gram395_run0Rows.map Grid.ofRows
private theorem box30328_14_gram395_run0_eq : (box30328_14_gram394_left.bind (run row30328Orientation.signs 32 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0867087308230312082b68073805287b032a086708730823082b6a372805232a08670823082b68073a37287b032a086708073a372607287b072a032a0a3705370)) = box30328_14_gram395_run0 := by decide +kernel

private def box30328_14_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram395_run0.bind (run row30328Orientation.signs 32 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0))).map Grid.toRows)
private def box30328_14_gram395_run32 : Option (Grid 12) := box30328_14_gram395_run32Rows.map Grid.ofRows
private theorem box30328_14_gram395_run32_eq : (box30328_14_gram395_run0.bind (run row30328Orientation.signs 32 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0)) = box30328_14_gram395_run32 := by decide +kernel

private def box30328_14_gram395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram395_run32.bind (run row30328Orientation.signs 4 0x1053538250825362))).map Grid.toRows)
private def box30328_14_gram395_run64 : Option (Grid 12) := box30328_14_gram395_run64Rows.map Grid.ofRows
private theorem box30328_14_gram395_run64_eq : (box30328_14_gram395_run32.bind (run row30328Orientation.signs 4 0x1053538250825362)) = box30328_14_gram395_run64 := by decide +kernel

private theorem box30328_14_gram395_run : box30328_14_gram394_left.bind (run row30328Orientation.signs 68 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0867087308230312082b68073805287b032a086708730823082b6a372805232a08670823082b68073a37287b032a086708073a372607287b072a032a0a3705370) = box30328_14_gram395_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0867087308230312082b68073805287b032a086708730823082b6a372805232a08670823082b68073a37287b032a086708073a372607287b072a032a0a3705370 box30328_14_gram395_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0 box30328_14_gram395_run32_eq (box30328_14_gram395_run64_eq))

def box30328_14_gram395 : Tree 12 := .close 68 0x105353825082536282a032a0a850852063b86587b3878276a085807386728052a832873287b032a0a830873082b68253a372805232a086708730531082b680738253a372805287b0867087308230312082b68073805287b032a086708730823082b6a372805232a08670823082b68073a37287b032a086708073a372607287b072a032a0a3705370
private theorem box30328_14_gram395_checked : box30328_14_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram394_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram395_run (by decide +kernel)

private def box30328_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram394_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram396_run0 : Option (Grid 12) := box30328_14_gram396_run0Rows.map Grid.ofRows
private theorem box30328_14_gram396_run0_eq : (box30328_14_gram394_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram396_run0 := by decide +kernel

private theorem box30328_14_gram396_run : box30328_14_gram394_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram396_run0 :=
  box30328_14_gram396_run0_eq

def box30328_14_gram396 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram396_checked : box30328_14_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram394_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram396_run (by decide +kernel)

def box30328_14_gram394 : Tree 12 := .split 14 0xb0a5807387b0b2a0a0b5b0a5807387b0a0b5b0a58073b075a0522150 0 7 (137029133327610) box30328_14_gram395 box30328_14_gram396
private theorem box30328_14_gram394_checked : box30328_14_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram386_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram394_run box30328_14_gram394_left_eq box30328_14_gram394_right_eq box30328_14_gram395_checked box30328_14_gram396_checked

def box30328_14_gram386 : Tree 12 := .split 1 0xba75 0 5 (183382146069542) box30328_14_gram387 box30328_14_gram394
private theorem box30328_14_gram386_checked : box30328_14_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram384_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram386_run box30328_14_gram386_left_eq box30328_14_gram386_right_eq box30328_14_gram387_checked box30328_14_gram394_checked

def box30328_14_gram384 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram385 box30328_14_gram386
private theorem box30328_14_gram384_checked : box30328_14_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram383_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram384_run box30328_14_gram384_left_eq box30328_14_gram384_right_eq box30328_14_gram385_checked box30328_14_gram386_checked

private def box30328_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram383_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram397_run0 : Option (Grid 12) := box30328_14_gram397_run0Rows.map Grid.ofRows
private theorem box30328_14_gram397_run0_eq : (box30328_14_gram383_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram397_run0 := by decide +kernel

private theorem box30328_14_gram397_run : box30328_14_gram383_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram397_run0 :=
  box30328_14_gram397_run0_eq

def box30328_14_gram397 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram397_checked : box30328_14_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram383_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram397_run (by decide +kernel)

def box30328_14_gram383 : Tree 12 := .split 0 0x0 0 7 (160205639698576) box30328_14_gram384 box30328_14_gram397
theorem box30328_14_gram383_checked : box30328_14_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram327_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram383_run box30328_14_gram383_left_eq box30328_14_gram383_right_eq box30328_14_gram384_checked box30328_14_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
