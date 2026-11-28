module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram395_run : box30328_16_gram339_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram339_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram339_right

private def box30328_16_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_right 0 0 0 7 (160753824860104) false).map Grid.toRows)
private def box30328_16_gram395_left : Option (Grid 12) := box30328_16_gram395_leftRows.map Grid.ofRows
private theorem box30328_16_gram395_left_eq : splitChild? row30328Orientation.signs box30328_16_gram339_right 0 0 0 7 (160753824860104) false = box30328_16_gram395_left := by decide +kernel

private def box30328_16_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_right 0 0 0 7 (160753824860104) true).map Grid.toRows)
private def box30328_16_gram395_right : Option (Grid 12) := box30328_16_gram395_rightRows.map Grid.ofRows
private theorem box30328_16_gram395_right_eq : splitChild? row30328Orientation.signs box30328_16_gram339_right 0 0 0 7 (160753824860104) true = box30328_16_gram395_right := by decide +kernel

private def box30328_16_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram395_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_16_gram396_run0 : Option (Grid 12) := box30328_16_gram396_run0Rows.map Grid.ofRows
private theorem box30328_16_gram396_run0_eq : (box30328_16_gram395_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_16_gram396_run0 := by decide +kernel

private theorem box30328_16_gram396_run : box30328_16_gram395_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_16_gram396_run0 :=
  box30328_16_gram396_run0_eq

private def box30328_16_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram396_run0 0 0 5 7 (-163718317599947) false).map Grid.toRows)
private def box30328_16_gram396_left : Option (Grid 12) := box30328_16_gram396_leftRows.map Grid.ofRows
private theorem box30328_16_gram396_left_eq : splitChild? row30328Orientation.signs box30328_16_gram396_run0 0 0 5 7 (-163718317599947) false = box30328_16_gram396_left := by decide +kernel

private def box30328_16_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram396_run0 0 0 5 7 (-163718317599947) true).map Grid.toRows)
private def box30328_16_gram396_right : Option (Grid 12) := box30328_16_gram396_rightRows.map Grid.ofRows
private theorem box30328_16_gram396_right_eq : splitChild? row30328Orientation.signs box30328_16_gram396_run0 0 0 5 7 (-163718317599947) true = box30328_16_gram396_right := by decide +kernel

private def box30328_16_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram396_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram397_run0 : Option (Grid 12) := box30328_16_gram397_run0Rows.map Grid.ofRows
private theorem box30328_16_gram397_run0_eq : (box30328_16_gram396_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram397_run0 := by decide +kernel

private theorem box30328_16_gram397_run : box30328_16_gram396_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram397_run0 :=
  box30328_16_gram397_run0_eq

def box30328_16_gram397 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram397_checked : box30328_16_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram396_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram397_run (by decide +kernel)

private def box30328_16_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram396_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_16_gram398_run0 : Option (Grid 12) := box30328_16_gram398_run0Rows.map Grid.ofRows
private theorem box30328_16_gram398_run0_eq : (box30328_16_gram396_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_16_gram398_run0 := by decide +kernel

private theorem box30328_16_gram398_run : box30328_16_gram396_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_16_gram398_run0 :=
  box30328_16_gram398_run0_eq

private def box30328_16_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram398_run0 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram398_left : Option (Grid 12) := box30328_16_gram398_leftRows.map Grid.ofRows
private theorem box30328_16_gram398_left_eq : splitChild? row30328Orientation.signs box30328_16_gram398_run0 0 0 0 5 (183840956603773) false = box30328_16_gram398_left := by decide +kernel

private def box30328_16_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram398_run0 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram398_right : Option (Grid 12) := box30328_16_gram398_rightRows.map Grid.ofRows
private theorem box30328_16_gram398_right_eq : splitChild? row30328Orientation.signs box30328_16_gram398_run0 0 0 0 5 (183840956603773) true = box30328_16_gram398_right := by decide +kernel

private def box30328_16_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram398_left.bind (run row30328Orientation.signs 5 0xa0b5b0a7b0a5b2512150))).map Grid.toRows)
private def box30328_16_gram399_run0 : Option (Grid 12) := box30328_16_gram399_run0Rows.map Grid.ofRows
private theorem box30328_16_gram399_run0_eq : (box30328_16_gram398_left.bind (run row30328Orientation.signs 5 0xa0b5b0a7b0a5b2512150)) = box30328_16_gram399_run0 := by decide +kernel

private theorem box30328_16_gram399_run : box30328_16_gram398_left.bind (run row30328Orientation.signs 5 0xa0b5b0a7b0a5b2512150) = box30328_16_gram399_run0 :=
  box30328_16_gram399_run0_eq

private def box30328_16_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram399_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram399_left : Option (Grid 12) := box30328_16_gram399_leftRows.map Grid.ofRows
private theorem box30328_16_gram399_left_eq : splitChild? row30328Orientation.signs box30328_16_gram399_run0 0 0 0 7 (137666693116435) false = box30328_16_gram399_left := by decide +kernel

private def box30328_16_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram399_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram399_right : Option (Grid 12) := box30328_16_gram399_rightRows.map Grid.ofRows
private theorem box30328_16_gram399_right_eq : splitChild? row30328Orientation.signs box30328_16_gram399_run0 0 0 0 7 (137666693116435) true = box30328_16_gram399_right := by decide +kernel

private def box30328_16_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram399_left.bind (run row30328Orientation.signs 2 0x3270b0a7))).map Grid.toRows)
private def box30328_16_gram400_run0 : Option (Grid 12) := box30328_16_gram400_run0Rows.map Grid.ofRows
private theorem box30328_16_gram400_run0_eq : (box30328_16_gram399_left.bind (run row30328Orientation.signs 2 0x3270b0a7)) = box30328_16_gram400_run0 := by decide +kernel

private theorem box30328_16_gram400_run : box30328_16_gram399_left.bind (run row30328Orientation.signs 2 0x3270b0a7) = box30328_16_gram400_run0 :=
  box30328_16_gram400_run0_eq

private def box30328_16_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram400_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram400_left : Option (Grid 12) := box30328_16_gram400_leftRows.map Grid.ofRows
private theorem box30328_16_gram400_left_eq : splitChild? row30328Orientation.signs box30328_16_gram400_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram400_left := by decide +kernel

private def box30328_16_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram400_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram400_right : Option (Grid 12) := box30328_16_gram400_rightRows.map Grid.ofRows
private theorem box30328_16_gram400_right_eq : splitChild? row30328Orientation.signs box30328_16_gram400_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram400_right := by decide +kernel

private def box30328_16_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram400_left.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b572b58253b3a2a37287b086a0b2a032a08230a8b7a2b572b5a0b58073a853a372b052605287b0b2a032a0b0a7a0b5b0a5ba75b075a6726572a372537032707250))).map Grid.toRows)
private def box30328_16_gram401_run0 : Option (Grid 12) := box30328_16_gram401_run0Rows.map Grid.ofRows
private theorem box30328_16_gram401_run0_eq : (box30328_16_gram400_left.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b572b58253b3a2a37287b086a0b2a032a08230a8b7a2b572b5a0b58073a853a372b052605287b0b2a032a0b0a7a0b5b0a5ba75b075a6726572a372537032707250)) = box30328_16_gram401_run0 := by decide +kernel

private def box30328_16_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram401_run0.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b5))).map Grid.toRows)
private def box30328_16_gram401_run32 : Option (Grid 12) := box30328_16_gram401_run32Rows.map Grid.ofRows
private theorem box30328_16_gram401_run32_eq : (box30328_16_gram401_run0.bind (run row30328Orientation.signs 32 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b5)) = box30328_16_gram401_run32 := by decide +kernel

private def box30328_16_gram401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram401_run32.bind (run row30328Orientation.signs 4 0x60b8b08780b6b086))).map Grid.toRows)
private def box30328_16_gram401_run64 : Option (Grid 12) := box30328_16_gram401_run64Rows.map Grid.ofRows
private theorem box30328_16_gram401_run64_eq : (box30328_16_gram401_run32.bind (run row30328Orientation.signs 4 0x60b8b08780b6b086)) = box30328_16_gram401_run64 := by decide +kernel

private theorem box30328_16_gram401_run : box30328_16_gram400_left.bind (run row30328Orientation.signs 68 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b572b58253b3a2a37287b086a0b2a032a08230a8b7a2b572b5a0b58073a853a372b052605287b0b2a032a0b0a7a0b5b0a5ba75b075a6726572a372537032707250) = box30328_16_gram401_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b572b58253b3a2a37287b086a0b2a032a08230a8b7a2b572b5a0b58073a853a372b052605287b0b2a032a0b0a7a0b5b0a5ba75b075a6726572a372537032707250 box30328_16_gram401_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b5 box30328_16_gram401_run32_eq (box30328_16_gram401_run64_eq))

def box30328_16_gram401 : Tree 12 := .close 68 0x60b8b08780b6b08686758765708380736073b05280526052873287b032a08730652063b882b6a2b58673807360738253b3a26572a372637280526052b2a032a0652063b882b6a2b572b58253b3a2a37287b086a0b2a032a08230a8b7a2b572b5a0b58073a853a372b052605287b0b2a032a0b0a7a0b5b0a5ba75b075a6726572a372537032707250
private theorem box30328_16_gram401_checked : box30328_16_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram400_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram401_run (by decide +kernel)

private def box30328_16_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram400_right.bind (run row30328Orientation.signs 32 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram402_run0 : Option (Grid 12) := box30328_16_gram402_run0Rows.map Grid.ofRows
private theorem box30328_16_gram402_run0_eq : (box30328_16_gram400_right.bind (run row30328Orientation.signs 32 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_16_gram402_run0 := by decide +kernel

private def box30328_16_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram402_run0.bind (run row30328Orientation.signs 32 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052))).map Grid.toRows)
private def box30328_16_gram402_run32 : Option (Grid 12) := box30328_16_gram402_run32Rows.map Grid.ofRows
private theorem box30328_16_gram402_run32_eq : (box30328_16_gram402_run0.bind (run row30328Orientation.signs 32 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052)) = box30328_16_gram402_run32 := by decide +kernel

private def box30328_16_gram402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram402_run32.bind (run row30328Orientation.signs 18 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b5))).map Grid.toRows)
private def box30328_16_gram402_run64 : Option (Grid 12) := box30328_16_gram402_run64Rows.map Grid.ofRows
private theorem box30328_16_gram402_run64_eq : (box30328_16_gram402_run32.bind (run row30328Orientation.signs 18 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b5)) = box30328_16_gram402_run64 := by decide +kernel

private theorem box30328_16_gram402_run : box30328_16_gram400_right.bind (run row30328Orientation.signs 82 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_16_gram402_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_16_gram402_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052 box30328_16_gram402_run32_eq (box30328_16_gram402_run64_eq))

private def box30328_16_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram402_run64 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram402_left : Option (Grid 12) := box30328_16_gram402_leftRows.map Grid.ofRows
private theorem box30328_16_gram402_left_eq : splitChild? row30328Orientation.signs box30328_16_gram402_run64 0 0 0 5 (172297390731938) false = box30328_16_gram402_left := by decide +kernel

private def box30328_16_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram402_run64 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram402_right : Option (Grid 12) := box30328_16_gram402_rightRows.map Grid.ofRows
private theorem box30328_16_gram402_right_eq : splitChild? row30328Orientation.signs box30328_16_gram402_run64 0 0 0 5 (172297390731938) true = box30328_16_gram402_right := by decide +kernel

private def box30328_16_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram402_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0b31063b8867380736372b05287b0b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b05287b0b2a072a032a0b31063b8a0b5b0a5a372b352b05282305310))).map Grid.toRows)
private def box30328_16_gram403_run0 : Option (Grid 12) := box30328_16_gram403_run0Rows.map Grid.ofRows
private theorem box30328_16_gram403_run0_eq : (box30328_16_gram402_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0b31063b8867380736372b05287b0b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b05287b0b2a072a032a0b31063b8a0b5b0a5a372b352b05282305310)) = box30328_16_gram403_run0 := by decide +kernel

private def box30328_16_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram403_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0))).map Grid.toRows)
private def box30328_16_gram403_run32 : Option (Grid 12) := box30328_16_gram403_run32Rows.map Grid.ofRows
private theorem box30328_16_gram403_run32_eq : (box30328_16_gram403_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0)) = box30328_16_gram403_run32 := by decide +kernel

private theorem box30328_16_gram403_run : box30328_16_gram402_left.bind (run row30328Orientation.signs 64 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0b31063b8867380736372b05287b0b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b05287b0b2a072a032a0b31063b8a0b5b0a5a372b352b05282305310) = box30328_16_gram403_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0b31063b8867380736372b05287b0b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b05287b0b2a072a032a0b31063b8a0b5b0a5a372b352b05282305310 box30328_16_gram403_run0_eq (box30328_16_gram403_run32_eq)

def box30328_16_gram403 : Tree 12 := .close 64 0x76535382653263b882b6865382536532652063b886736073b31063b8867363726072b05287b0b2a072a032a063b8a3b753b7a2b5a0b5b0a58673807387b0b2a0b31063b8867380736372b05287b0b2a072a032a0b31063b8a3b7a2b5a0b5b0a586736372b05287b0b2a072a032a0b31063b8a0b5b0a5a372b352b05282305310
private theorem box30328_16_gram403_checked : box30328_16_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram402_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram403_run (by decide +kernel)

private def box30328_16_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram402_right.bind (run row30328Orientation.signs 25 0x8073876280527632853232a063b882b686738253a372637287b072a032a08230b31063b8a0b5b0a586738073875363725310))).map Grid.toRows)
private def box30328_16_gram404_run0 : Option (Grid 12) := box30328_16_gram404_run0Rows.map Grid.ofRows
private theorem box30328_16_gram404_run0_eq : (box30328_16_gram402_right.bind (run row30328Orientation.signs 25 0x8073876280527632853232a063b882b686738253a372637287b072a032a08230b31063b8a0b5b0a586738073875363725310)) = box30328_16_gram404_run0 := by decide +kernel

private theorem box30328_16_gram404_run : box30328_16_gram402_right.bind (run row30328Orientation.signs 25 0x8073876280527632853232a063b882b686738253a372637287b072a032a08230b31063b8a0b5b0a586738073875363725310) = box30328_16_gram404_run0 :=
  box30328_16_gram404_run0_eq

def box30328_16_gram404 : Tree 12 := .close 25 0x8073876280527632853232a063b882b686738253a372637287b072a032a08230b31063b8a0b5b0a586738073875363725310
private theorem box30328_16_gram404_checked : box30328_16_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram402_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram404_run (by decide +kernel)

def box30328_16_gram402 : Tree 12 := .split 82 0x63b8b310b1a5a175a17272a031707130a2b5a0b571a5a1723172b2a072a032a07130a2b571a5a372a1723172b052b2a072a032a07130a2b5a0b571a5a1723172b052b2a072a032a0713071a5b0a5a372a172317232a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75 0 5 (172297390731938) box30328_16_gram403 box30328_16_gram404
private theorem box30328_16_gram402_checked : box30328_16_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram400_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram402_run box30328_16_gram402_left_eq box30328_16_gram402_right_eq box30328_16_gram403_checked box30328_16_gram404_checked

def box30328_16_gram400 : Tree 12 := .split 2 0x3270b0a7 5 7 (-142113432226200) box30328_16_gram401 box30328_16_gram402
private theorem box30328_16_gram400_checked : box30328_16_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram399_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram400_run box30328_16_gram400_left_eq box30328_16_gram400_right_eq box30328_16_gram401_checked box30328_16_gram402_checked

private def box30328_16_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram399_right.bind (run row30328Orientation.signs 32 0x8073805287b082b680b6b076b0a58073605287b086a065a0b2a0a85082508230a8b7b076a0b5b0a58073a6726572605287b065a072a0a0b5b0a5b075a073807365726072327072507230))).map Grid.toRows)
private def box30328_16_gram405_run0 : Option (Grid 12) := box30328_16_gram405_run0Rows.map Grid.ofRows
private theorem box30328_16_gram405_run0_eq : (box30328_16_gram399_right.bind (run row30328Orientation.signs 32 0x8073805287b082b680b6b076b0a58073605287b086a065a0b2a0a85082508230a8b7b076a0b5b0a58073a6726572605287b065a072a0a0b5b0a5b075a073807365726072327072507230)) = box30328_16_gram405_run0 := by decide +kernel

private def box30328_16_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram405_run0.bind (run row30328Orientation.signs 5 0x8073805287b082b680b6))).map Grid.toRows)
private def box30328_16_gram405_run32 : Option (Grid 12) := box30328_16_gram405_run32Rows.map Grid.ofRows
private theorem box30328_16_gram405_run32_eq : (box30328_16_gram405_run0.bind (run row30328Orientation.signs 5 0x8073805287b082b680b6)) = box30328_16_gram405_run32 := by decide +kernel

private theorem box30328_16_gram405_run : box30328_16_gram399_right.bind (run row30328Orientation.signs 37 0x8073805287b082b680b6b076b0a58073605287b086a065a0b2a0a85082508230a8b7b076a0b5b0a58073a6726572605287b065a072a0a0b5b0a5b075a073807365726072327072507230) = box30328_16_gram405_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8073805287b082b680b6b076b0a58073605287b086a065a0b2a0a85082508230a8b7b076a0b5b0a58073a6726572605287b065a072a0a0b5b0a5b075a073807365726072327072507230 box30328_16_gram405_run0_eq (box30328_16_gram405_run32_eq)

def box30328_16_gram405 : Tree 12 := .close 37 0x8073805287b082b680b6b076b0a58073605287b086a065a0b2a0a85082508230a8b7b076a0b5b0a58073a6726572605287b065a072a0a0b5b0a5b075a073807365726072327072507230
private theorem box30328_16_gram405_checked : box30328_16_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram405_run (by decide +kernel)

def box30328_16_gram399 : Tree 12 := .split 5 0xa0b5b0a7b0a5b2512150 0 7 (137666693116435) box30328_16_gram400 box30328_16_gram405
private theorem box30328_16_gram399_checked : box30328_16_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram398_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram399_run box30328_16_gram399_left_eq box30328_16_gram399_right_eq box30328_16_gram400_checked box30328_16_gram405_checked

private def box30328_16_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram398_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram406_run0 : Option (Grid 12) := box30328_16_gram406_run0Rows.map Grid.ofRows
private theorem box30328_16_gram406_run0_eq : (box30328_16_gram398_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram406_run0 := by decide +kernel

private theorem box30328_16_gram406_run : box30328_16_gram398_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram406_run0 :=
  box30328_16_gram406_run0_eq

def box30328_16_gram406 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram406_checked : box30328_16_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram398_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram406_run (by decide +kernel)

def box30328_16_gram398 : Tree 12 := .split 2 0x65a7ba75 0 5 (183840956603773) box30328_16_gram399 box30328_16_gram406
private theorem box30328_16_gram398_checked : box30328_16_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram398_run box30328_16_gram398_left_eq box30328_16_gram398_right_eq box30328_16_gram399_checked box30328_16_gram406_checked

def box30328_16_gram396 : Tree 12 := .split 1 0x8073 5 7 (-163718317599947) box30328_16_gram397 box30328_16_gram398
private theorem box30328_16_gram396_checked : box30328_16_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram396_run box30328_16_gram396_left_eq box30328_16_gram396_right_eq box30328_16_gram397_checked box30328_16_gram398_checked

private def box30328_16_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram395_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram407_run0 : Option (Grid 12) := box30328_16_gram407_run0Rows.map Grid.ofRows
private theorem box30328_16_gram407_run0_eq : (box30328_16_gram395_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram407_run0 := by decide +kernel

private theorem box30328_16_gram407_run : box30328_16_gram395_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram407_run0 :=
  box30328_16_gram407_run0_eq

def box30328_16_gram407 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram407_checked : box30328_16_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram407_run (by decide +kernel)

def box30328_16_gram395 : Tree 12 := .split 0 0x0 0 7 (160753824860104) box30328_16_gram396 box30328_16_gram407
theorem box30328_16_gram395_checked : box30328_16_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram339_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram395_run box30328_16_gram395_left_eq box30328_16_gram395_right_eq box30328_16_gram396_checked box30328_16_gram407_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
