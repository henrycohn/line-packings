module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram421_left.bind (run row30328Orientation.signs 4 0xa1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram422_run0 : Option (Grid 12) := box30328_29_gram422_run0Rows.map Grid.ofRows
private theorem box30328_29_gram422_run0_eq : (box30328_29_gram421_left.bind (run row30328Orientation.signs 4 0xa1b5a0b5b2a5ba75)) = box30328_29_gram422_run0 := by decide +kernel

private theorem box30328_29_gram422_run : box30328_29_gram421_left.bind (run row30328Orientation.signs 4 0xa1b5a0b5b2a5ba75) = box30328_29_gram422_run0 :=
  box30328_29_gram422_run0_eq

private def box30328_29_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram422_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram422_left : Option (Grid 12) := box30328_29_gram422_leftRows.map Grid.ofRows
private theorem box30328_29_gram422_left_eq : splitChild? row30328Orientation.signs box30328_29_gram422_run0 0 0 0 7 (108078129635756) false = box30328_29_gram422_left := by decide +kernel

private def box30328_29_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram422_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram422_right : Option (Grid 12) := box30328_29_gram422_rightRows.map Grid.ofRows
private theorem box30328_29_gram422_right_eq : splitChild? row30328Orientation.signs box30328_29_gram422_run0 0 0 0 7 (108078129635756) true = box30328_29_gram422_right := by decide +kernel

private def box30328_29_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram422_left.bind (run row30328Orientation.signs 2 0x327072a0))).map Grid.toRows)
private def box30328_29_gram423_run0 : Option (Grid 12) := box30328_29_gram423_run0Rows.map Grid.ofRows
private theorem box30328_29_gram423_run0_eq : (box30328_29_gram422_left.bind (run row30328Orientation.signs 2 0x327072a0)) = box30328_29_gram423_run0 := by decide +kernel

private theorem box30328_29_gram423_run : box30328_29_gram422_left.bind (run row30328Orientation.signs 2 0x327072a0) = box30328_29_gram423_run0 :=
  box30328_29_gram423_run0_eq

private def box30328_29_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram423_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram423_left : Option (Grid 12) := box30328_29_gram423_leftRows.map Grid.ofRows
private theorem box30328_29_gram423_left_eq : splitChild? row30328Orientation.signs box30328_29_gram423_run0 0 0 0 5 (153078703905422) false = box30328_29_gram423_left := by decide +kernel

private def box30328_29_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram423_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram423_right : Option (Grid 12) := box30328_29_gram423_rightRows.map Grid.ofRows
private theorem box30328_29_gram423_right_eq : splitChild? row30328Orientation.signs box30328_29_gram423_run0 0 0 0 5 (153078703905422) true = box30328_29_gram423_right := by decide +kernel

private def box30328_29_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram423_left.bind (run row30328Orientation.signs 32 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram424_run0 : Option (Grid 12) := box30328_29_gram424_run0Rows.map Grid.ofRows
private theorem box30328_29_gram424_run0_eq : (box30328_29_gram423_left.bind (run row30328Orientation.signs 32 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150)) = box30328_29_gram424_run0 := by decide +kernel

private def box30328_29_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram424_run0.bind (run row30328Orientation.signs 32 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051))).map Grid.toRows)
private def box30328_29_gram424_run32 : Option (Grid 12) := box30328_29_gram424_run32Rows.map Grid.ofRows
private theorem box30328_29_gram424_run32_eq : (box30328_29_gram424_run0.bind (run row30328Orientation.signs 32 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051)) = box30328_29_gram424_run32 := by decide +kernel

private def box30328_29_gram424_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram424_run32.bind (run row30328Orientation.signs 15 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172))).map Grid.toRows)
private def box30328_29_gram424_run64 : Option (Grid 12) := box30328_29_gram424_run64Rows.map Grid.ofRows
private theorem box30328_29_gram424_run64_eq : (box30328_29_gram424_run32.bind (run row30328Orientation.signs 15 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172)) = box30328_29_gram424_run64 := by decide +kernel

private theorem box30328_29_gram424_run : box30328_29_gram423_left.bind (run row30328Orientation.signs 79 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150) = box30328_29_gram424_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150 box30328_29_gram424_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051 box30328_29_gram424_run32_eq (box30328_29_gram424_run64_eq))

private def box30328_29_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram424_run64 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram424_left : Option (Grid 12) := box30328_29_gram424_leftRows.map Grid.ofRows
private theorem box30328_29_gram424_left_eq : splitChild? row30328Orientation.signs box30328_29_gram424_run64 0 0 5 7 (-159402334219390) false = box30328_29_gram424_left := by decide +kernel

private def box30328_29_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram424_run64 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram424_right : Option (Grid 12) := box30328_29_gram424_rightRows.map Grid.ofRows
private theorem box30328_29_gram424_right_eq : splitChild? row30328Orientation.signs box30328_29_gram424_run64 0 0 5 7 (-159402334219390) true = box30328_29_gram424_right := by decide +kernel

private def box30328_29_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram424_left.bind (run row30328Orientation.signs 32 0x85208276768572858675658380737263538265728762805287328532653272a063b882b6a2b5b27586538253637265325310321063b853b78673b370317063b871a5b0a5ba758673827387536372b35253103210))).map Grid.toRows)
private def box30328_29_gram425_run0 : Option (Grid 12) := box30328_29_gram425_run0Rows.map Grid.ofRows
private theorem box30328_29_gram425_run0_eq : (box30328_29_gram424_left.bind (run row30328Orientation.signs 32 0x85208276768572858675658380737263538265728762805287328532653272a063b882b6a2b5b27586538253637265325310321063b853b78673b370317063b871a5b0a5ba758673827387536372b35253103210)) = box30328_29_gram425_run0 := by decide +kernel

private def box30328_29_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram425_run0.bind (run row30328Orientation.signs 10 0x8520827676857285867565838073726353826572))).map Grid.toRows)
private def box30328_29_gram425_run32 : Option (Grid 12) := box30328_29_gram425_run32Rows.map Grid.ofRows
private theorem box30328_29_gram425_run32_eq : (box30328_29_gram425_run0.bind (run row30328Orientation.signs 10 0x8520827676857285867565838073726353826572)) = box30328_29_gram425_run32 := by decide +kernel

private theorem box30328_29_gram425_run : box30328_29_gram424_left.bind (run row30328Orientation.signs 42 0x85208276768572858675658380737263538265728762805287328532653272a063b882b6a2b5b27586538253637265325310321063b853b78673b370317063b871a5b0a5ba758673827387536372b35253103210) = box30328_29_gram425_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x85208276768572858675658380737263538265728762805287328532653272a063b882b6a2b5b27586538253637265325310321063b853b78673b370317063b871a5b0a5ba758673827387536372b35253103210 box30328_29_gram425_run0_eq (box30328_29_gram425_run32_eq)

def box30328_29_gram425 : Tree 12 := .close 42 0x85208276768572858675658380737263538265728762805287328532653272a063b882b6a2b5b27586538253637265325310321063b853b78673b370317063b871a5b0a5ba758673827387536372b35253103210
private theorem box30328_29_gram425_checked : box30328_29_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram425_run (by decide +kernel)

private def box30328_29_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram424_right.bind (run row30328Orientation.signs 32 0x807387628052763272a063b882b6a2b5b27586538253657286a072a05310321063b8a2b58673a8536372607231708230b3107210a8b772b5b1a571a5ba75b275a17580738753a67253103210))).map Grid.toRows)
private def box30328_29_gram426_run0 : Option (Grid 12) := box30328_29_gram426_run0Rows.map Grid.ofRows
private theorem box30328_29_gram426_run0_eq : (box30328_29_gram424_right.bind (run row30328Orientation.signs 32 0x807387628052763272a063b882b6a2b5b27586538253657286a072a05310321063b8a2b58673a8536372607231708230b3107210a8b772b5b1a571a5ba75b275a17580738753a67253103210)) = box30328_29_gram426_run0 := by decide +kernel

private def box30328_29_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram426_run0.bind (run row30328Orientation.signs 6 0x807387628052763272a063b8))).map Grid.toRows)
private def box30328_29_gram426_run32 : Option (Grid 12) := box30328_29_gram426_run32Rows.map Grid.ofRows
private theorem box30328_29_gram426_run32_eq : (box30328_29_gram426_run0.bind (run row30328Orientation.signs 6 0x807387628052763272a063b8)) = box30328_29_gram426_run32 := by decide +kernel

private theorem box30328_29_gram426_run : box30328_29_gram424_right.bind (run row30328Orientation.signs 38 0x807387628052763272a063b882b6a2b5b27586538253657286a072a05310321063b8a2b58673a8536372607231708230b3107210a8b772b5b1a571a5ba75b275a17580738753a67253103210) = box30328_29_gram426_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x807387628052763272a063b882b6a2b5b27586538253657286a072a05310321063b8a2b58673a8536372607231708230b3107210a8b772b5b1a571a5ba75b275a17580738753a67253103210 box30328_29_gram426_run0_eq (box30328_29_gram426_run32_eq)

def box30328_29_gram426 : Tree 12 := .close 38 0x807387628052763272a063b882b6a2b5b27586538253657286a072a05310321063b8a2b58673a8536372607231708230b3107210a8b772b5b1a571a5ba75b275a17580738753a67253103210
private theorem box30328_29_gram426_checked : box30328_29_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram426_run (by decide +kernel)

def box30328_29_gram424 : Tree 12 := .split 79 0x3170317271b072a032a0a372a072b071a05171b072a0327072b571a5a172a072b052b271a05172a072b5a0b5a172b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150 5 7 (-159402334219390) box30328_29_gram425 box30328_29_gram426
private theorem box30328_29_gram424_checked : box30328_29_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram423_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram424_run box30328_29_gram424_left_eq box30328_29_gram424_right_eq box30328_29_gram425_checked box30328_29_gram426_checked

private def box30328_29_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram423_right.bind (run row30328Orientation.signs 28 0xb052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a5b05271502150))).map Grid.toRows)
private def box30328_29_gram427_run0 : Option (Grid 12) := box30328_29_gram427_run0Rows.map Grid.ofRows
private theorem box30328_29_gram427_run0_eq : (box30328_29_gram423_right.bind (run row30328Orientation.signs 28 0xb052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a5b05271502150)) = box30328_29_gram427_run0 := by decide +kernel

private theorem box30328_29_gram427_run : box30328_29_gram423_right.bind (run row30328Orientation.signs 28 0xb052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a5b05271502150) = box30328_29_gram427_run0 :=
  box30328_29_gram427_run0_eq

private def box30328_29_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram427_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram427_left : Option (Grid 12) := box30328_29_gram427_leftRows.map Grid.ofRows
private theorem box30328_29_gram427_left_eq : splitChild? row30328Orientation.signs box30328_29_gram427_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram427_left := by decide +kernel

private def box30328_29_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram427_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram427_right : Option (Grid 12) := box30328_29_gram427_rightRows.map Grid.ofRows
private theorem box30328_29_gram427_right_eq : splitChild? row30328Orientation.signs box30328_29_gram427_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram427_right := by decide +kernel

private def box30328_29_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram427_left.bind (run row30328Orientation.signs 32 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0b3a0b2a032a03170b1a5b0a5a853a3723172b0526052b2a072a032a0a370a2b5a0b5a6726572b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_29_gram428_run0 : Option (Grid 12) := box30328_29_gram428_run0Rows.map Grid.ofRows
private theorem box30328_29_gram428_run0_eq : (box30328_29_gram427_left.bind (run row30328Orientation.signs 32 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0b3a0b2a032a03170b1a5b0a5a853a3723172b0526052b2a072a032a0a370a2b5a0b5a6726572b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370)) = box30328_29_gram428_run0 := by decide +kernel

private def box30328_29_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram428_run0.bind (run row30328Orientation.signs 29 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0))).map Grid.toRows)
private def box30328_29_gram428_run32 : Option (Grid 12) := box30328_29_gram428_run32Rows.map Grid.ofRows
private theorem box30328_29_gram428_run32_eq : (box30328_29_gram428_run0.bind (run row30328Orientation.signs 29 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0)) = box30328_29_gram428_run32 := by decide +kernel

private theorem box30328_29_gram428_run : box30328_29_gram427_left.bind (run row30328Orientation.signs 61 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0b3a0b2a032a03170b1a5b0a5a853a3723172b0526052b2a072a032a0a370a2b5a0b5a6726572b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370) = box30328_29_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0b3a0b2a032a03170b1a5b0a5a853a3723172b0526052b2a072a032a0a370a2b5a0b5a6726572b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370 box30328_29_gram428_run0_eq (box30328_29_gram428_run32_eq)

def box30328_29_gram428 : Tree 12 := .close 61 0x652065876073873063b886538052653263b853b782b6b3a5867380738753825382a0b37063705310321063b882b6b0a563a2b052a051a1b086a0b3a0b2a032a03170b1a5b0a5a853a3723172b0526052b2a072a032a0a370a2b5a0b5a6726572b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_29_gram428_checked : box30328_29_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram427_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram428_run (by decide +kernel)

private def box30328_29_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram427_right.bind (run row30328Orientation.signs 32 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052a05171b072a032a03170a2b5a0b5b1a5b275a17563a2a6726572a3723172b052a051a1b071b072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_29_gram429_run0 : Option (Grid 12) := box30328_29_gram429_run0Rows.map Grid.ofRows
private theorem box30328_29_gram429_run0_eq : (box30328_29_gram427_right.bind (run row30328Orientation.signs 32 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052a05171b072a032a03170a2b5a0b5b1a5b275a17563a2a6726572a3723172b052a051a1b071b072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175)) = box30328_29_gram429_run0 := by decide +kernel

private def box30328_29_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram429_run0.bind (run row30328Orientation.signs 32 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052))).map Grid.toRows)
private def box30328_29_gram429_run32 : Option (Grid 12) := box30328_29_gram429_run32Rows.map Grid.ofRows
private theorem box30328_29_gram429_run32_eq : (box30328_29_gram429_run0.bind (run row30328Orientation.signs 32 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052)) = box30328_29_gram429_run32 := by decide +kernel

private def box30328_29_gram429_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram429_run32.bind (run row30328Orientation.signs 12 0x875287307286827676858675876580737263825353828052))).map Grid.toRows)
private def box30328_29_gram429_run64 : Option (Grid 12) := box30328_29_gram429_run64Rows.map Grid.ofRows
private theorem box30328_29_gram429_run64_eq : (box30328_29_gram429_run32.bind (run row30328Orientation.signs 12 0x875287307286827676858675876580737263825353828052)) = box30328_29_gram429_run64 := by decide +kernel

private theorem box30328_29_gram429_run : box30328_29_gram427_right.bind (run row30328Orientation.signs 76 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052a05171b072a032a03170a2b5a0b5b1a5b275a17563a2a6726572a3723172b052a051a1b071b072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175) = box30328_29_gram429_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052a05171b072a032a03170a2b5a0b5b1a5b275a17563a2a6726572a3723172b052a051a1b071b072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175 box30328_29_gram429_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052 box30328_29_gram429_run32_eq (box30328_29_gram429_run64_eq))

def box30328_29_gram429 : Tree 12 := .close 76 0x8752873072868276768586758765807372638253538280528732653263b882b68653825365726532b3a0637063b886738273875363a2a372a0726072b052a051b3a072a0637053103210a2b5b275a175a372a0726072b052a05171b072a032a03170a2b5a0b5b1a5b275a17563a2a6726572a3723172b052a051a1b071b072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175
private theorem box30328_29_gram429_checked : box30328_29_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram427_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram429_run (by decide +kernel)

def box30328_29_gram427 : Tree 12 := .split 28 0xb052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a5b05271502150 5 7 (-159402334219390) box30328_29_gram428 box30328_29_gram429
private theorem box30328_29_gram427_checked : box30328_29_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram423_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram427_run box30328_29_gram427_left_eq box30328_29_gram427_right_eq box30328_29_gram428_checked box30328_29_gram429_checked

def box30328_29_gram423 : Tree 12 := .split 2 0x327072a0 0 5 (153078703905422) box30328_29_gram424 box30328_29_gram427
private theorem box30328_29_gram423_checked : box30328_29_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram422_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram423_run box30328_29_gram423_left_eq box30328_29_gram423_right_eq box30328_29_gram424_checked box30328_29_gram427_checked

private def box30328_29_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram422_right.bind (run row30328Orientation.signs 4 0xa073637232707230))).map Grid.toRows)
private def box30328_29_gram430_run0 : Option (Grid 12) := box30328_29_gram430_run0Rows.map Grid.ofRows
private theorem box30328_29_gram430_run0_eq : (box30328_29_gram422_right.bind (run row30328Orientation.signs 4 0xa073637232707230)) = box30328_29_gram430_run0 := by decide +kernel

private theorem box30328_29_gram430_run : box30328_29_gram422_right.bind (run row30328Orientation.signs 4 0xa073637232707230) = box30328_29_gram430_run0 :=
  box30328_29_gram430_run0_eq

private def box30328_29_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram430_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram430_left : Option (Grid 12) := box30328_29_gram430_leftRows.map Grid.ofRows
private theorem box30328_29_gram430_left_eq : splitChild? row30328Orientation.signs box30328_29_gram430_run0 0 0 0 5 (153078703905422) false = box30328_29_gram430_left := by decide +kernel

private def box30328_29_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram430_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram430_right : Option (Grid 12) := box30328_29_gram430_rightRows.map Grid.ofRows
private theorem box30328_29_gram430_right_eq : splitChild? row30328Orientation.signs box30328_29_gram430_run0 0 0 0 5 (153078703905422) true = box30328_29_gram430_right := by decide +kernel

private def box30328_29_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram430_left.bind (run row30328Orientation.signs 32 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a0a0b5b052b2a072a0a0b5b0a5b052712031202150))).map Grid.toRows)
private def box30328_29_gram431_run0 : Option (Grid 12) := box30328_29_gram431_run0Rows.map Grid.ofRows
private theorem box30328_29_gram431_run0_eq : (box30328_29_gram430_left.bind (run row30328Orientation.signs 32 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a0a0b5b052b2a072a0a0b5b0a5b052712031202150)) = box30328_29_gram431_run0 := by decide +kernel

private def box30328_29_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram431_run0.bind (run row30328Orientation.signs 32 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372))).map Grid.toRows)
private def box30328_29_gram431_run32 : Option (Grid 12) := box30328_29_gram431_run32Rows.map Grid.ofRows
private theorem box30328_29_gram431_run32_eq : (box30328_29_gram431_run0.bind (run row30328Orientation.signs 32 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372)) = box30328_29_gram431_run32 := by decide +kernel

private def box30328_29_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram431_run32.bind (run row30328Orientation.signs 6 0xa37232a0a372a1b0b2a072a0))).map Grid.toRows)
private def box30328_29_gram431_run64 : Option (Grid 12) := box30328_29_gram431_run64Rows.map Grid.ofRows
private theorem box30328_29_gram431_run64_eq : (box30328_29_gram431_run32.bind (run row30328Orientation.signs 6 0xa37232a0a372a1b0b2a072a0)) = box30328_29_gram431_run64 := by decide +kernel

private theorem box30328_29_gram431_run : box30328_29_gram430_left.bind (run row30328Orientation.signs 70 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a0a0b5b052b2a072a0a0b5b0a5b052712031202150) = box30328_29_gram431_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a0a0b5b052b2a072a0a0b5b0a5b052712031202150 box30328_29_gram431_run0_eq (run_from_eq row30328Orientation.signs 32 6 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372 box30328_29_gram431_run32_eq (box30328_29_gram431_run64_eq))

private def box30328_29_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram431_run64 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram431_left : Option (Grid 12) := box30328_29_gram431_leftRows.map Grid.ofRows
private theorem box30328_29_gram431_left_eq : splitChild? row30328Orientation.signs box30328_29_gram431_run64 0 0 5 7 (-159402334219390) false = box30328_29_gram431_left := by decide +kernel

private def box30328_29_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram431_run64 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram431_right : Option (Grid 12) := box30328_29_gram431_rightRows.map Grid.ofRows
private theorem box30328_29_gram431_right_eq : splitChild? row30328Orientation.signs box30328_29_gram431_run64 0 0 5 7 (-159402334219390) true = box30328_29_gram431_right := by decide +kernel

private def box30328_29_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram431_left.bind (run row30328Orientation.signs 32 0x605265876073873263b882b6865382536532321063b886a06370317082308073a853875363a2a6723172605271b072a032a0a8b7a3b753b78753b37053b7a2b56572b3a0b2a0a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram432_run0 : Option (Grid 12) := box30328_29_gram432_run0Rows.map Grid.ofRows
private theorem box30328_29_gram432_run0_eq : (box30328_29_gram431_left.bind (run row30328Orientation.signs 32 0x605265876073873263b882b6865382536532321063b886a06370317082308073a853875363a2a6723172605271b072a032a0a8b7a3b753b78753b37053b7a2b56572b3a0b2a0a0b571a5b0a5ba75)) = box30328_29_gram432_run0 := by decide +kernel

private def box30328_29_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram432_run0.bind (run row30328Orientation.signs 7 0x605265876073873263b882b68653))).map Grid.toRows)
private def box30328_29_gram432_run32 : Option (Grid 12) := box30328_29_gram432_run32Rows.map Grid.ofRows
private theorem box30328_29_gram432_run32_eq : (box30328_29_gram432_run0.bind (run row30328Orientation.signs 7 0x605265876073873263b882b68653)) = box30328_29_gram432_run32 := by decide +kernel

private theorem box30328_29_gram432_run : box30328_29_gram431_left.bind (run row30328Orientation.signs 39 0x605265876073873263b882b6865382536532321063b886a06370317082308073a853875363a2a6723172605271b072a032a0a8b7a3b753b78753b37053b7a2b56572b3a0b2a0a0b571a5b0a5ba75) = box30328_29_gram432_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x605265876073873263b882b6865382536532321063b886a06370317082308073a853875363a2a6723172605271b072a032a0a8b7a3b753b78753b37053b7a2b56572b3a0b2a0a0b571a5b0a5ba75 box30328_29_gram432_run0_eq (box30328_29_gram432_run32_eq)

def box30328_29_gram432 : Tree 12 := .close 39 0x605265876073873263b882b6865382536532321063b886a06370317082308073a853875363a2a6723172605271b072a032a0a8b7a3b753b78753b37053b7a2b56572b3a0b2a0a0b571a5b0a5ba75
private theorem box30328_29_gram432_checked : box30328_29_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram431_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram432_run (by decide +kernel)

private def box30328_29_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram431_right.bind (run row30328Orientation.signs 32 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230531032108073a8538753a672b3a031705310a8b7a3b753b787533172607271b0b3a072a032a05310a3b753b7b3a7a2b572b5a0b571a5b0a5ba753172b3a032a0))).map Grid.toRows)
private def box30328_29_gram433_run0 : Option (Grid 12) := box30328_29_gram433_run0Rows.map Grid.ofRows
private theorem box30328_29_gram433_run0_eq : (box30328_29_gram431_right.bind (run row30328Orientation.signs 32 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230531032108073a8538753a672b3a031705310a8b7a3b753b787533172607271b0b3a072a032a05310a3b753b7b3a7a2b572b5a0b571a5b0a5ba753172b3a032a0)) = box30328_29_gram433_run0 := by decide +kernel

private def box30328_29_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram433_run0.bind (run row30328Orientation.signs 18 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230))).map Grid.toRows)
private def box30328_29_gram433_run32 : Option (Grid 12) := box30328_29_gram433_run32Rows.map Grid.ofRows
private theorem box30328_29_gram433_run32_eq : (box30328_29_gram433_run0.bind (run row30328Orientation.signs 18 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230)) = box30328_29_gram433_run32 := by decide +kernel

private theorem box30328_29_gram433_run : box30328_29_gram431_right.bind (run row30328Orientation.signs 50 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230531032108073a8538753a672b3a031705310a8b7a3b753b787533172607271b0b3a072a032a05310a3b753b7b3a7a2b572b5a0b571a5b0a5ba753172b3a032a0) = box30328_29_gram433_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230531032108073a8538753a672b3a031705310a8b7a3b753b787533172607271b0b3a072a032a05310a3b753b7b3a7a2b572b5a0b571a5b0a5ba753172b3a032a0 box30328_29_gram433_run0_eq (box30328_29_gram433_run32_eq)

def box30328_29_gram433 : Tree 12 := .close 50 0x807387628052763263b882b6865382536372653272a063b853b7a2b586a0b2a0b3708230531032108073a8538753a672b3a031705310a8b7a3b753b787533172607271b0b3a072a032a05310a3b753b7b3a7a2b572b5a0b571a5b0a5ba753172b3a032a0
private theorem box30328_29_gram433_checked : box30328_29_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram431_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram433_run (by decide +kernel)

def box30328_29_gram431 : Tree 12 := .split 70 0xa37232a0a372a1b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a0a0b5b052b2a072a0a0b5b0a5b052712031202150 5 7 (-159402334219390) box30328_29_gram432 box30328_29_gram433
private theorem box30328_29_gram431_checked : box30328_29_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram430_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram431_run box30328_29_gram431_left_eq box30328_29_gram431_right_eq box30328_29_gram432_checked box30328_29_gram433_checked

private def box30328_29_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram430_right.bind (run row30328Orientation.signs 10 0xb2a0a0b5b052b2a072a08230a0b5b0a58073b052))).map Grid.toRows)
private def box30328_29_gram434_run0 : Option (Grid 12) := box30328_29_gram434_run0Rows.map Grid.ofRows
private theorem box30328_29_gram434_run0_eq : (box30328_29_gram430_right.bind (run row30328Orientation.signs 10 0xb2a0a0b5b052b2a072a08230a0b5b0a58073b052)) = box30328_29_gram434_run0 := by decide +kernel

private theorem box30328_29_gram434_run : box30328_29_gram430_right.bind (run row30328Orientation.signs 10 0xb2a0a0b5b052b2a072a08230a0b5b0a58073b052) = box30328_29_gram434_run0 :=
  box30328_29_gram434_run0_eq

private def box30328_29_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram434_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram434_left : Option (Grid 12) := box30328_29_gram434_leftRows.map Grid.ofRows
private theorem box30328_29_gram434_left_eq : splitChild? row30328Orientation.signs box30328_29_gram434_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram434_left := by decide +kernel

private def box30328_29_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram434_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram434_right : Option (Grid 12) := box30328_29_gram434_rightRows.map Grid.ofRows
private theorem box30328_29_gram434_right_eq : splitChild? row30328Orientation.signs box30328_29_gram434_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram434_right := by decide +kernel

private def box30328_29_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram434_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram435_run0 : Option (Grid 12) := box30328_29_gram435_run0Rows.map Grid.ofRows
private theorem box30328_29_gram435_run0_eq : (box30328_29_gram434_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram435_run0 := by decide +kernel

private theorem box30328_29_gram435_run : box30328_29_gram434_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram435_run0 :=
  box30328_29_gram435_run0_eq

def box30328_29_gram435 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram435_checked : box30328_29_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram434_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram435_run (by decide +kernel)

private def box30328_29_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram434_right.bind (run row30328Orientation.signs 32 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0b2a032a0a2b5a0b5a8758073a85363a2a6726572a372b052605287b0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370))).map Grid.toRows)
private def box30328_29_gram436_run0 : Option (Grid 12) := box30328_29_gram436_run0Rows.map Grid.ofRows
private theorem box30328_29_gram436_run0_eq : (box30328_29_gram434_right.bind (run row30328Orientation.signs 32 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0b2a032a0a2b5a0b5a8758073a85363a2a6726572a372b052605287b0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370)) = box30328_29_gram436_run0 := by decide +kernel

private def box30328_29_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram436_run0.bind (run row30328Orientation.signs 32 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0))).map Grid.toRows)
private def box30328_29_gram436_run32 : Option (Grid 12) := box30328_29_gram436_run32Rows.map Grid.ofRows
private theorem box30328_29_gram436_run32_eq : (box30328_29_gram436_run0.bind (run row30328Orientation.signs 32 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0)) = box30328_29_gram436_run32 := by decide +kernel

private def box30328_29_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram436_run32.bind (run row30328Orientation.signs 11 0x70636052652063b8658786b0b3a08670873080736073))).map Grid.toRows)
private def box30328_29_gram436_run64 : Option (Grid 12) := box30328_29_gram436_run64Rows.map Grid.ofRows
private theorem box30328_29_gram436_run64_eq : (box30328_29_gram436_run32.bind (run row30328Orientation.signs 11 0x70636052652063b8658786b0b3a08670873080736073)) = box30328_29_gram436_run64 := by decide +kernel

private theorem box30328_29_gram436_run : box30328_29_gram434_right.bind (run row30328Orientation.signs 75 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0b2a032a0a2b5a0b5a8758073a85363a2a6726572a372b052605287b0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370) = box30328_29_gram436_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0b2a032a0a2b5a0b5a8758073a85363a2a6726572a372b052605287b0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370 box30328_29_gram436_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0 box30328_29_gram436_run32_eq (box30328_29_gram436_run64_eq))

def box30328_29_gram436 : Tree 12 := .close 75 0x70636052652063b8658786b0b3a086708730807360738052605287b063b882b6867380738253b052805287b0b3a032a0637063b882536572a372805286a0b3a072a032a0825082b6a2b58073a3726052a8b087b086a0b2a032a0a2b5a0b5a8758073a85363a2a6726572a372b052605287b0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370
private theorem box30328_29_gram436_checked : box30328_29_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram436_run (by decide +kernel)

def box30328_29_gram434 : Tree 12 := .split 10 0xb2a0a0b5b052b2a072a08230a0b5b0a58073b052 5 7 (-159402334219390) box30328_29_gram435 box30328_29_gram436
private theorem box30328_29_gram434_checked : box30328_29_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram430_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram434_run box30328_29_gram434_left_eq box30328_29_gram434_right_eq box30328_29_gram435_checked box30328_29_gram436_checked

def box30328_29_gram430 : Tree 12 := .split 4 0xa073637232707230 0 5 (153078703905422) box30328_29_gram431 box30328_29_gram434
private theorem box30328_29_gram430_checked : box30328_29_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram422_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram430_run box30328_29_gram430_left_eq box30328_29_gram430_right_eq box30328_29_gram431_checked box30328_29_gram434_checked

def box30328_29_gram422 : Tree 12 := .split 4 0xa1b5a0b5b2a5ba75 0 7 (108078129635756) box30328_29_gram423 box30328_29_gram430
theorem box30328_29_gram422_checked : box30328_29_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram422_run box30328_29_gram422_left_eq box30328_29_gram422_right_eq box30328_29_gram423_checked box30328_29_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
