module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram221_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_6_gram263_run0 : Option (Grid 12) := box30328_6_gram263_run0Rows.map Grid.ofRows
private theorem box30328_6_gram263_run0_eq : (box30328_6_gram221_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_6_gram263_run0 := by decide +kernel

private theorem box30328_6_gram263_run : box30328_6_gram221_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_6_gram263_run0 :=
  box30328_6_gram263_run0_eq

private def box30328_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram263_run0 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram263_left : Option (Grid 12) := box30328_6_gram263_leftRows.map Grid.ofRows
private theorem box30328_6_gram263_left_eq : splitChild? row30328Orientation.signs box30328_6_gram263_run0 0 0 0 7 (158017747898744) false = box30328_6_gram263_left := by decide +kernel

private def box30328_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram263_run0 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram263_right : Option (Grid 12) := box30328_6_gram263_rightRows.map Grid.ofRows
private theorem box30328_6_gram263_right_eq : splitChild? row30328Orientation.signs box30328_6_gram263_run0 0 0 0 7 (158017747898744) true = box30328_6_gram263_right := by decide +kernel

private theorem box30328_6_gram264_run : box30328_6_gram263_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram263_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram263_left

private def box30328_6_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram263_left 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram264_left : Option (Grid 12) := box30328_6_gram264_leftRows.map Grid.ofRows
private theorem box30328_6_gram264_left_eq : splitChild? row30328Orientation.signs box30328_6_gram263_left 0 0 5 7 (-159776755304081) false = box30328_6_gram264_left := by decide +kernel

private def box30328_6_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram263_left 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram264_right : Option (Grid 12) := box30328_6_gram264_rightRows.map Grid.ofRows
private theorem box30328_6_gram264_right_eq : splitChild? row30328Orientation.signs box30328_6_gram263_left 0 0 5 7 (-159776755304081) true = box30328_6_gram264_right := by decide +kernel

private def box30328_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram264_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram265_run0 : Option (Grid 12) := box30328_6_gram265_run0Rows.map Grid.ofRows
private theorem box30328_6_gram265_run0_eq : (box30328_6_gram264_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram265_run0 := by decide +kernel

private theorem box30328_6_gram265_run : box30328_6_gram264_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram265_run0 :=
  box30328_6_gram265_run0_eq

def box30328_6_gram265 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram265_checked : box30328_6_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram265_run (by decide +kernel)

private def box30328_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram264_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_6_gram266_run0 : Option (Grid 12) := box30328_6_gram266_run0Rows.map Grid.ofRows
private theorem box30328_6_gram266_run0_eq : (box30328_6_gram264_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_6_gram266_run0 := by decide +kernel

private theorem box30328_6_gram266_run : box30328_6_gram264_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_6_gram266_run0 :=
  box30328_6_gram266_run0_eq

private def box30328_6_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram266_run0 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram266_left : Option (Grid 12) := box30328_6_gram266_leftRows.map Grid.ofRows
private theorem box30328_6_gram266_left_eq : splitChild? row30328Orientation.signs box30328_6_gram266_run0 0 0 0 5 (181549328355761) false = box30328_6_gram266_left := by decide +kernel

private def box30328_6_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram266_run0 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram266_right : Option (Grid 12) := box30328_6_gram266_rightRows.map Grid.ofRows
private theorem box30328_6_gram266_right_eq : splitChild? row30328Orientation.signs box30328_6_gram266_run0 0 0 0 5 (181549328355761) true = box30328_6_gram266_right := by decide +kernel

private def box30328_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram266_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_6_gram267_run0 : Option (Grid 12) := box30328_6_gram267_run0Rows.map Grid.ofRows
private theorem box30328_6_gram267_run0_eq : (box30328_6_gram266_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_6_gram267_run0 := by decide +kernel

private theorem box30328_6_gram267_run : box30328_6_gram266_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_6_gram267_run0 :=
  box30328_6_gram267_run0_eq

private def box30328_6_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram267_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram267_left : Option (Grid 12) := box30328_6_gram267_leftRows.map Grid.ofRows
private theorem box30328_6_gram267_left_eq : splitChild? row30328Orientation.signs box30328_6_gram267_run0 0 0 0 7 (134486167441727) false = box30328_6_gram267_left := by decide +kernel

private def box30328_6_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram267_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram267_right : Option (Grid 12) := box30328_6_gram267_rightRows.map Grid.ofRows
private theorem box30328_6_gram267_right_eq : splitChild? row30328Orientation.signs box30328_6_gram267_run0 0 0 0 7 (134486167441727) true = box30328_6_gram267_right := by decide +kernel

private def box30328_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram267_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0))).map Grid.toRows)
private def box30328_6_gram268_run0 : Option (Grid 12) := box30328_6_gram268_run0Rows.map Grid.ofRows
private theorem box30328_6_gram268_run0_eq : (box30328_6_gram267_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0)) = box30328_6_gram268_run0 := by decide +kernel

private theorem box30328_6_gram268_run : box30328_6_gram267_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0) = box30328_6_gram268_run0 :=
  box30328_6_gram268_run0_eq

private def box30328_6_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram268_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram268_left : Option (Grid 12) := box30328_6_gram268_leftRows.map Grid.ofRows
private theorem box30328_6_gram268_left_eq : splitChild? row30328Orientation.signs box30328_6_gram268_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram268_left := by decide +kernel

private def box30328_6_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram268_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram268_right : Option (Grid 12) := box30328_6_gram268_rightRows.map Grid.ofRows
private theorem box30328_6_gram268_right_eq : splitChild? row30328Orientation.signs box30328_6_gram268_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram268_right := by decide +kernel

private def box30328_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram268_left.bind (run row30328Orientation.signs 32 0x63b88670a0b580738753b3a26072b05282305310a8b7807387b0b2a032a031707130a372317271a5807387b0a1b032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram269_run0 : Option (Grid 12) := box30328_6_gram269_run0Rows.map Grid.ofRows
private theorem box30328_6_gram269_run0_eq : (box30328_6_gram268_left.bind (run row30328Orientation.signs 32 0x63b88670a0b580738753b3a26072b05282305310a8b7807387b0b2a032a031707130a372317271a5807387b0a1b032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75)) = box30328_6_gram269_run0 := by decide +kernel

private def box30328_6_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram269_run0.bind (run row30328Orientation.signs 2 0x63b88670))).map Grid.toRows)
private def box30328_6_gram269_run32 : Option (Grid 12) := box30328_6_gram269_run32Rows.map Grid.ofRows
private theorem box30328_6_gram269_run32_eq : (box30328_6_gram269_run0.bind (run row30328Orientation.signs 2 0x63b88670)) = box30328_6_gram269_run32 := by decide +kernel

private theorem box30328_6_gram269_run : box30328_6_gram268_left.bind (run row30328Orientation.signs 34 0x63b88670a0b580738753b3a26072b05282305310a8b7807387b0b2a032a031707130a372317271a5807387b0a1b032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75) = box30328_6_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b88670a0b580738753b3a26072b05282305310a8b7807387b0b2a032a031707130a372317271a5807387b0a1b032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75 box30328_6_gram269_run0_eq (box30328_6_gram269_run32_eq)

private def box30328_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram269_run32 0 0 0 5 (169783538127252) false).map Grid.toRows)
private def box30328_6_gram269_left : Option (Grid 12) := box30328_6_gram269_leftRows.map Grid.ofRows
private theorem box30328_6_gram269_left_eq : splitChild? row30328Orientation.signs box30328_6_gram269_run32 0 0 0 5 (169783538127252) false = box30328_6_gram269_left := by decide +kernel

private def box30328_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram269_run32 0 0 0 5 (169783538127252) true).map Grid.toRows)
private def box30328_6_gram269_right : Option (Grid 12) := box30328_6_gram269_rightRows.map Grid.ofRows
private theorem box30328_6_gram269_right_eq : splitChild? row30328Orientation.signs box30328_6_gram269_run32 0 0 0 5 (169783538127252) true = box30328_6_gram269_right := by decide +kernel

private def box30328_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram269_left.bind (run row30328Orientation.signs 32 0x87628732763282b663857263865382535382653232a0652063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052a8b0b2a072a032a0a2b5a0b580738753a372b052b2a072a032a05310))).map Grid.toRows)
private def box30328_6_gram270_run0 : Option (Grid 12) := box30328_6_gram270_run0Rows.map Grid.ofRows
private theorem box30328_6_gram270_run0_eq : (box30328_6_gram269_left.bind (run row30328Orientation.signs 32 0x87628732763282b663857263865382535382653232a0652063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052a8b0b2a072a032a0a2b5a0b580738753a372b052b2a072a032a05310)) = box30328_6_gram270_run0 := by decide +kernel

private def box30328_6_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram270_run0.bind (run row30328Orientation.signs 12 0x87628732763282b663857263865382535382653232a06520))).map Grid.toRows)
private def box30328_6_gram270_run32 : Option (Grid 12) := box30328_6_gram270_run32Rows.map Grid.ofRows
private theorem box30328_6_gram270_run32_eq : (box30328_6_gram270_run0.bind (run row30328Orientation.signs 12 0x87628732763282b663857263865382535382653232a06520)) = box30328_6_gram270_run32 := by decide +kernel

private theorem box30328_6_gram270_run : box30328_6_gram269_left.bind (run row30328Orientation.signs 44 0x87628732763282b663857263865382535382653232a0652063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052a8b0b2a072a032a0a2b5a0b580738753a372b052b2a072a032a05310) = box30328_6_gram270_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x87628732763282b663857263865382535382653232a0652063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052a8b0b2a072a032a0a2b5a0b580738753a372b052b2a072a032a05310 box30328_6_gram270_run0_eq (box30328_6_gram270_run32_eq)

def box30328_6_gram270 : Tree 12 := .close 44 0x87628732763282b663857263865382535382653232a0652063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052a8b0b2a072a032a0a2b5a0b580738753a372b052b2a072a032a05310
private theorem box30328_6_gram270_checked : box30328_6_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram270_run (by decide +kernel)

private def box30328_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram269_right.bind (run row30328Orientation.signs 22 0x852082b680b68073876287b086a082b6a0b5b0a586738073a85387538253a672a3726372607232a072505310))).map Grid.toRows)
private def box30328_6_gram271_run0 : Option (Grid 12) := box30328_6_gram271_run0Rows.map Grid.ofRows
private theorem box30328_6_gram271_run0_eq : (box30328_6_gram269_right.bind (run row30328Orientation.signs 22 0x852082b680b68073876287b086a082b6a0b5b0a586738073a85387538253a672a3726372607232a072505310)) = box30328_6_gram271_run0 := by decide +kernel

private theorem box30328_6_gram271_run : box30328_6_gram269_right.bind (run row30328Orientation.signs 22 0x852082b680b68073876287b086a082b6a0b5b0a586738073a85387538253a672a3726372607232a072505310) = box30328_6_gram271_run0 :=
  box30328_6_gram271_run0_eq

def box30328_6_gram271 : Tree 12 := .close 22 0x852082b680b68073876287b086a082b6a0b5b0a586738073a85387538253a672a3726372607232a072505310
private theorem box30328_6_gram271_checked : box30328_6_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram271_run (by decide +kernel)

def box30328_6_gram269 : Tree 12 := .split 34 0x63b88670a0b580738753b3a26072b05282305310a8b7807387b0b2a032a031707130a372317271a5807387b0a1b032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75 0 5 (169783538127252) box30328_6_gram270 box30328_6_gram271
private theorem box30328_6_gram269_checked : box30328_6_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram269_run box30328_6_gram269_left_eq box30328_6_gram269_right_eq box30328_6_gram270_checked box30328_6_gram271_checked

private def box30328_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram268_right.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram272_run0 : Option (Grid 12) := box30328_6_gram272_run0Rows.map Grid.ofRows
private theorem box30328_6_gram272_run0_eq : (box30328_6_gram268_right.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75)) = box30328_6_gram272_run0 := by decide +kernel

private def box30328_6_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram272_run0.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b5))).map Grid.toRows)
private def box30328_6_gram272_run32 : Option (Grid 12) := box30328_6_gram272_run32Rows.map Grid.ofRows
private theorem box30328_6_gram272_run32_eq : (box30328_6_gram272_run0.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b5)) = box30328_6_gram272_run32 := by decide +kernel

private def box30328_6_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram272_run32.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8))).map Grid.toRows)
private def box30328_6_gram272_run64 : Option (Grid 12) := box30328_6_gram272_run64Rows.map Grid.ofRows
private theorem box30328_6_gram272_run64_eq : (box30328_6_gram272_run32.bind (run row30328Orientation.signs 32 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8)) = box30328_6_gram272_run64 := by decide +kernel

private def box30328_6_gram272_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram272_run64.bind (run row30328Orientation.signs 8 0x32766385726565837263865363727632))).map Grid.toRows)
private def box30328_6_gram272_run96 : Option (Grid 12) := box30328_6_gram272_run96Rows.map Grid.ofRows
private theorem box30328_6_gram272_run96_eq : (box30328_6_gram272_run64.bind (run row30328Orientation.signs 8 0x32766385726565837263865363727632)) = box30328_6_gram272_run96 := by decide +kernel

private theorem box30328_6_gram272_run : box30328_6_gram268_right.bind (run row30328Orientation.signs 104 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75) = box30328_6_gram272_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75 box30328_6_gram272_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b5 box30328_6_gram272_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8 box30328_6_gram272_run64_eq (box30328_6_gram272_run96_eq)))

def box30328_6_gram272 : Tree 12 := .close 104 0x32766385726565837263865363727632653272a032a063b8a3b753b7a2b586736372b271a05172a032a0b31063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27131707130b310b1a571a5b0a5a172317232a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75
private theorem box30328_6_gram272_checked : box30328_6_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram268_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram272_run (by decide +kernel)

def box30328_6_gram268 : Tree 12 := .split 5 0x71303120a372327072a0 5 7 (-137124678549732) box30328_6_gram269 box30328_6_gram272
private theorem box30328_6_gram268_checked : box30328_6_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram268_run box30328_6_gram268_left_eq box30328_6_gram268_right_eq box30328_6_gram269_checked box30328_6_gram272_checked

private def box30328_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram267_right.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0713071a531a2a372a172a07272a0327071307120a0b5b0a531a26572a372a17272a032a0a3707130a12071203120b0a7a0b5b0a5b075a0738073327072507230))).map Grid.toRows)
private def box30328_6_gram273_run0 : Option (Grid 12) := box30328_6_gram273_run0Rows.map Grid.ofRows
private theorem box30328_6_gram273_run0_eq : (box30328_6_gram267_right.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0713071a531a2a372a172a07272a0327071307120a0b5b0a531a26572a372a17272a032a0a3707130a12071203120b0a7a0b5b0a5b075a0738073327072507230)) = box30328_6_gram273_run0 := by decide +kernel

private def box30328_6_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram273_run0.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0))).map Grid.toRows)
private def box30328_6_gram273_run32 : Option (Grid 12) := box30328_6_gram273_run32Rows.map Grid.ofRows
private theorem box30328_6_gram273_run32_eq : (box30328_6_gram273_run0.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0)) = box30328_6_gram273_run32 := by decide +kernel

private def box30328_6_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram273_run32.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310))).map Grid.toRows)
private def box30328_6_gram273_run64 : Option (Grid 12) := box30328_6_gram273_run64Rows.map Grid.ofRows
private theorem box30328_6_gram273_run64_eq : (box30328_6_gram273_run32.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310)) = box30328_6_gram273_run64 := by decide +kernel

private def box30328_6_gram273_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram273_run64.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a0))).map Grid.toRows)
private def box30328_6_gram273_run96 : Option (Grid 12) := box30328_6_gram273_run96Rows.map Grid.ofRows
private theorem box30328_6_gram273_run96_eq : (box30328_6_gram273_run64.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a0)) = box30328_6_gram273_run96 := by decide +kernel

private def box30328_6_gram273_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram273_run96.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253))).map Grid.toRows)
private def box30328_6_gram273_run128 : Option (Grid 12) := box30328_6_gram273_run128Rows.map Grid.ofRows
private theorem box30328_6_gram273_run128_eq : (box30328_6_gram273_run96.bind (run row30328Orientation.signs 32 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253)) = box30328_6_gram273_run128 := by decide +kernel

private def box30328_6_gram273_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram273_run128.bind (run row30328Orientation.signs 6 0x80b780b6b086b0a5a0858073))).map Grid.toRows)
private def box30328_6_gram273_run160 : Option (Grid 12) := box30328_6_gram273_run160Rows.map Grid.ofRows
private theorem box30328_6_gram273_run160_eq : (box30328_6_gram273_run128.bind (run row30328Orientation.signs 6 0x80b780b6b086b0a5a0858073)) = box30328_6_gram273_run160 := by decide +kernel

private theorem box30328_6_gram273_run : box30328_6_gram267_right.bind (run row30328Orientation.signs 166 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0713071a531a2a372a172a07272a0327071307120a0b5b0a531a26572a372a17272a032a0a3707130a12071203120b0a7a0b5b0a5b075a0738073327072507230) = box30328_6_gram273_run160 :=
  run_from_eq row30328Orientation.signs 32 134 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0713071a531a2a372a172a07272a0327071307120a0b5b0a531a26572a372a17272a032a0a3707130a12071203120b0a7a0b5b0a5b075a0738073327072507230 box30328_6_gram273_run0_eq (run_from_eq row30328Orientation.signs 32 102 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0 box30328_6_gram273_run32_eq (run_from_eq row30328Orientation.signs 32 70 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310 box30328_6_gram273_run64_eq (run_from_eq row30328Orientation.signs 32 38 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a0 box30328_6_gram273_run96_eq (run_from_eq row30328Orientation.signs 32 6 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253 box30328_6_gram273_run128_eq (box30328_6_gram273_run160_eq)))))

def box30328_6_gram273 : Tree 12 := .close 166 0x80b780b6b086b0a5a08580736073867280526052a832873287b0873063b882b6b376b0a56583807382538052b271a05187b086a065a053a072a032a0a83063b882b6b37671a5b0a5a8538253a672a3726372a17280526052b271a05186a065a053a072a032a063b882b6b37671a5a873a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823063b871a5a873a853a6726572a372a1726052a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a07130b310531071a5b0a56572a372a1723172b0526052b271a05165a072a032a0713071a5a372a17231726052a05172a032a07130652071a5a17231726052a05172a032a0713071a531a2a372a172a07272a0327071307120a0b5b0a531a26572a372a17272a032a0a3707130a12071203120b0a7a0b5b0a5b075a0738073327072507230
private theorem box30328_6_gram273_checked : box30328_6_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram273_run (by decide +kernel)

def box30328_6_gram267 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (134486167441727) box30328_6_gram268 box30328_6_gram273
private theorem box30328_6_gram267_checked : box30328_6_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram267_run box30328_6_gram267_left_eq box30328_6_gram267_right_eq box30328_6_gram268_checked box30328_6_gram273_checked

private def box30328_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram266_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_6_gram274_run0 : Option (Grid 12) := box30328_6_gram274_run0Rows.map Grid.ofRows
private theorem box30328_6_gram274_run0_eq : (box30328_6_gram266_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_6_gram274_run0 := by decide +kernel

private theorem box30328_6_gram274_run : box30328_6_gram266_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_6_gram274_run0 :=
  box30328_6_gram274_run0_eq

private def box30328_6_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram274_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram274_left : Option (Grid 12) := box30328_6_gram274_leftRows.map Grid.ofRows
private theorem box30328_6_gram274_left_eq : splitChild? row30328Orientation.signs box30328_6_gram274_run0 0 0 0 7 (134486167441727) false = box30328_6_gram274_left := by decide +kernel

private def box30328_6_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram274_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram274_right : Option (Grid 12) := box30328_6_gram274_rightRows.map Grid.ofRows
private theorem box30328_6_gram274_right_eq : splitChild? row30328Orientation.signs box30328_6_gram274_run0 0 0 0 7 (134486167441727) true = box30328_6_gram274_right := by decide +kernel

private def box30328_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram274_left.bind (run row30328Orientation.signs 32 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a07130a0b571a5a372a1723172b052b27172a032a0a0b571a5b0a5a372a17271303120b0a771a5a13232a0a37272a032a0a370))).map Grid.toRows)
private def box30328_6_gram275_run0 : Option (Grid 12) := box30328_6_gram275_run0Rows.map Grid.ofRows
private theorem box30328_6_gram275_run0_eq : (box30328_6_gram274_left.bind (run row30328Orientation.signs 32 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a07130a0b571a5a372a1723172b052b27172a032a0a0b571a5b0a5a372a17271303120b0a771a5a13232a0a37272a032a0a370)) = box30328_6_gram275_run0 := by decide +kernel

private def box30328_6_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram275_run0.bind (run row30328Orientation.signs 13 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5))).map Grid.toRows)
private def box30328_6_gram275_run32 : Option (Grid 12) := box30328_6_gram275_run32Rows.map Grid.ofRows
private theorem box30328_6_gram275_run32_eq : (box30328_6_gram275_run0.bind (run row30328Orientation.signs 13 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5)) = box30328_6_gram275_run32 := by decide +kernel

private theorem box30328_6_gram275_run : box30328_6_gram274_left.bind (run row30328Orientation.signs 45 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a07130a0b571a5a372a1723172b052b27172a032a0a0b571a5b0a5a372a17271303120b0a771a5a13232a0a37272a032a0a370) = box30328_6_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a07130a0b571a5a372a1723172b052b27172a032a0a0b571a5b0a5a372a17271303120b0a771a5a13232a0a37272a032a0a370 box30328_6_gram275_run0_eq (box30328_6_gram275_run32_eq)

private def box30328_6_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram275_run32 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram275_left : Option (Grid 12) := box30328_6_gram275_leftRows.map Grid.ofRows
private theorem box30328_6_gram275_left_eq : splitChild? row30328Orientation.signs box30328_6_gram275_run32 0 0 5 7 (-137124678549732) false = box30328_6_gram275_left := by decide +kernel

private def box30328_6_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram275_run32 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram275_right : Option (Grid 12) := box30328_6_gram275_rightRows.map Grid.ofRows
private theorem box30328_6_gram275_right_eq : splitChild? row30328Orientation.signs box30328_6_gram275_run32 0 0 5 7 (-137124678549732) true = box30328_6_gram275_right := by decide +kernel

private def box30328_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram275_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram276_run0 : Option (Grid 12) := box30328_6_gram276_run0Rows.map Grid.ofRows
private theorem box30328_6_gram276_run0_eq : (box30328_6_gram275_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram276_run0 := by decide +kernel

private theorem box30328_6_gram276_run : box30328_6_gram275_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram276_run0 :=
  box30328_6_gram276_run0_eq

def box30328_6_gram276 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram276_checked : box30328_6_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram276_run (by decide +kernel)

private def box30328_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram275_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a37263726072b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a175a3726372a1723172b052b27172a032a071306520))).map Grid.toRows)
private def box30328_6_gram277_run0 : Option (Grid 12) := box30328_6_gram277_run0Rows.map Grid.ofRows
private theorem box30328_6_gram277_run0_eq : (box30328_6_gram275_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a37263726072b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a175a3726372a1723172b052b27172a032a071306520)) = box30328_6_gram277_run0 := by decide +kernel

private def box30328_6_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram277_run0.bind (run row30328Orientation.signs 32 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a372))).map Grid.toRows)
private def box30328_6_gram277_run32 : Option (Grid 12) := box30328_6_gram277_run32Rows.map Grid.ofRows
private theorem box30328_6_gram277_run32_eq : (box30328_6_gram277_run0.bind (run row30328Orientation.signs 32 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a372)) = box30328_6_gram277_run32 := by decide +kernel

private def box30328_6_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram277_run32.bind (run row30328Orientation.signs 8 0x632060b832a8a8b782b680b6a2b5b0a5))).map Grid.toRows)
private def box30328_6_gram277_run64 : Option (Grid 12) := box30328_6_gram277_run64Rows.map Grid.ofRows
private theorem box30328_6_gram277_run64_eq : (box30328_6_gram277_run32.bind (run row30328Orientation.signs 8 0x632060b832a8a8b782b680b6a2b5b0a5)) = box30328_6_gram277_run64 := by decide +kernel

private theorem box30328_6_gram277_run : box30328_6_gram275_right.bind (run row30328Orientation.signs 72 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a37263726072b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a175a3726372a1723172b052b27172a032a071306520) = box30328_6_gram277_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a37263726072b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a175a3726372a1723172b052b27172a032a071306520 box30328_6_gram277_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a372 box30328_6_gram277_run32_eq (box30328_6_gram277_run64_eq))

def box30328_6_gram277 : Tree 12 := .close 72 0x632060b832a8a8b782b680b6a2b5b0a5a0858765807360738653b0a2a3726372876280526052a8326532b2a082a072a032a086706520531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a37263726072b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a175a3726372a1723172b052b27172a032a071306520
private theorem box30328_6_gram277_checked : box30328_6_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram277_run (by decide +kernel)

def box30328_6_gram275 : Tree 12 := .split 45 0xa0b571a5a372a17231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a07130a0b571a5a372a1723172b052b27172a032a0a0b571a5b0a5a372a17271303120b0a771a5a13232a0a37272a032a0a370 5 7 (-137124678549732) box30328_6_gram276 box30328_6_gram277
private theorem box30328_6_gram275_checked : box30328_6_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram274_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram275_run box30328_6_gram275_left_eq box30328_6_gram275_right_eq box30328_6_gram276_checked box30328_6_gram277_checked

private def box30328_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram274_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram278_run0 : Option (Grid 12) := box30328_6_gram278_run0Rows.map Grid.ofRows
private theorem box30328_6_gram278_run0_eq : (box30328_6_gram274_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram278_run0 := by decide +kernel

private theorem box30328_6_gram278_run : box30328_6_gram274_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram278_run0 :=
  box30328_6_gram278_run0_eq

def box30328_6_gram278 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram278_checked : box30328_6_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram278_run (by decide +kernel)

def box30328_6_gram274 : Tree 12 := .split 2 0xa0522150 0 7 (134486167441727) box30328_6_gram275 box30328_6_gram278
private theorem box30328_6_gram274_checked : box30328_6_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram274_run box30328_6_gram274_left_eq box30328_6_gram274_right_eq box30328_6_gram275_checked box30328_6_gram278_checked

def box30328_6_gram266 : Tree 12 := .split 1 0xba75 0 5 (181549328355761) box30328_6_gram267 box30328_6_gram274
private theorem box30328_6_gram266_checked : box30328_6_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram266_run box30328_6_gram266_left_eq box30328_6_gram266_right_eq box30328_6_gram267_checked box30328_6_gram274_checked

def box30328_6_gram264 : Tree 12 := .split 0 0x0 5 7 (-159776755304081) box30328_6_gram265 box30328_6_gram266
private theorem box30328_6_gram264_checked : box30328_6_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram264_run box30328_6_gram264_left_eq box30328_6_gram264_right_eq box30328_6_gram265_checked box30328_6_gram266_checked

private def box30328_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram263_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram279_run0 : Option (Grid 12) := box30328_6_gram279_run0Rows.map Grid.ofRows
private theorem box30328_6_gram279_run0_eq : (box30328_6_gram263_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram279_run0 := by decide +kernel

private theorem box30328_6_gram279_run : box30328_6_gram263_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram279_run0 :=
  box30328_6_gram279_run0_eq

def box30328_6_gram279 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram279_checked : box30328_6_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram279_run (by decide +kernel)

def box30328_6_gram263 : Tree 12 := .split 1 0xa052 0 7 (158017747898744) box30328_6_gram264 box30328_6_gram279
theorem box30328_6_gram263_checked : box30328_6_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram263_run box30328_6_gram263_left_eq box30328_6_gram263_right_eq box30328_6_gram264_checked box30328_6_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
