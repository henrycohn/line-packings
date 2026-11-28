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
private def box30328_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram178_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_9_gram179_run0 : Option (Grid 12) := box30328_9_gram179_run0Rows.map Grid.ofRows
private theorem box30328_9_gram179_run0_eq : (box30328_9_gram178_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_9_gram179_run0 := by decide +kernel

private theorem box30328_9_gram179_run : box30328_9_gram178_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_9_gram179_run0 :=
  box30328_9_gram179_run0_eq

private def box30328_9_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram179_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram179_left : Option (Grid 12) := box30328_9_gram179_leftRows.map Grid.ofRows
private theorem box30328_9_gram179_left_eq : splitChild? row30328Orientation.signs box30328_9_gram179_run0 0 0 0 5 (182236180419090) false = box30328_9_gram179_left := by decide +kernel

private def box30328_9_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram179_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram179_right : Option (Grid 12) := box30328_9_gram179_rightRows.map Grid.ofRows
private theorem box30328_9_gram179_right_eq : splitChild? row30328Orientation.signs box30328_9_gram179_run0 0 0 0 5 (182236180419090) true = box30328_9_gram179_right := by decide +kernel

private def box30328_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram179_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_9_gram180_run0 : Option (Grid 12) := box30328_9_gram180_run0Rows.map Grid.ofRows
private theorem box30328_9_gram180_run0_eq : (box30328_9_gram179_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_9_gram180_run0 := by decide +kernel

private theorem box30328_9_gram180_run : box30328_9_gram179_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_9_gram180_run0 :=
  box30328_9_gram180_run0_eq

private def box30328_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram180_left : Option (Grid 12) := box30328_9_gram180_leftRows.map Grid.ofRows
private theorem box30328_9_gram180_left_eq : splitChild? row30328Orientation.signs box30328_9_gram180_run0 0 0 0 7 (88640651402743) false = box30328_9_gram180_left := by decide +kernel

private def box30328_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram180_right : Option (Grid 12) := box30328_9_gram180_rightRows.map Grid.ofRows
private theorem box30328_9_gram180_right_eq : splitChild? row30328Orientation.signs box30328_9_gram180_run0 0 0 0 7 (88640651402743) true = box30328_9_gram180_right := by decide +kernel

private theorem box30328_9_gram181_run : box30328_9_gram180_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram180_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram180_left

private def box30328_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_left 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram181_left : Option (Grid 12) := box30328_9_gram181_leftRows.map Grid.ofRows
private theorem box30328_9_gram181_left_eq : splitChild? row30328Orientation.signs box30328_9_gram180_left 0 0 5 7 (-183278791363246) false = box30328_9_gram181_left := by decide +kernel

private def box30328_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_left 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram181_right : Option (Grid 12) := box30328_9_gram181_rightRows.map Grid.ofRows
private theorem box30328_9_gram181_right_eq : splitChild? row30328Orientation.signs box30328_9_gram180_left 0 0 5 7 (-183278791363246) true = box30328_9_gram181_right := by decide +kernel

private def box30328_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram181_left.bind (run row30328Orientation.signs 29 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram182_run0 : Option (Grid 12) := box30328_9_gram182_run0Rows.map Grid.ofRows
private theorem box30328_9_gram182_run0_eq : (box30328_9_gram181_left.bind (run row30328Orientation.signs 29 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_9_gram182_run0 := by decide +kernel

private theorem box30328_9_gram182_run : box30328_9_gram181_left.bind (run row30328Orientation.signs 29 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_9_gram182_run0 :=
  box30328_9_gram182_run0_eq

private def box30328_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram182_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram182_left : Option (Grid 12) := box30328_9_gram182_leftRows.map Grid.ofRows
private theorem box30328_9_gram182_left_eq : splitChild? row30328Orientation.signs box30328_9_gram182_run0 0 0 0 5 (170536739292046) false = box30328_9_gram182_left := by decide +kernel

private def box30328_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram182_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram182_right : Option (Grid 12) := box30328_9_gram182_rightRows.map Grid.ofRows
private theorem box30328_9_gram182_right_eq : splitChild? row30328Orientation.signs box30328_9_gram182_run0 0 0 0 5 (170536739292046) true = box30328_9_gram182_right := by decide +kernel

private def box30328_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram182_left.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b7a2b5a0b5b1a5b0a5a3726172b052a2b1a051ba21a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b1a2b052a2b1a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_9_gram183_run0 : Option (Grid 12) := box30328_9_gram183_run0Rows.map Grid.ofRows
private theorem box30328_9_gram183_run0_eq : (box30328_9_gram182_left.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b7a2b5a0b5b1a5b0a5a3726172b052a2b1a051ba21a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b1a2b052a2b1a051ba21a1b0b2a02150)) = box30328_9_gram183_run0 := by decide +kernel

private def box30328_9_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram183_run0.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b3703170))).map Grid.toRows)
private def box30328_9_gram183_run32 : Option (Grid 12) := box30328_9_gram183_run32Rows.map Grid.ofRows
private theorem box30328_9_gram183_run32_eq : (box30328_9_gram183_run0.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b3703170)) = box30328_9_gram183_run32 := by decide +kernel

private def box30328_9_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram183_run32.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072))).map Grid.toRows)
private def box30328_9_gram183_run64 : Option (Grid 12) := box30328_9_gram183_run64Rows.map Grid.ofRows
private theorem box30328_9_gram183_run64_eq : (box30328_9_gram183_run32.bind (run row30328Orientation.signs 32 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072)) = box30328_9_gram183_run64 := by decide +kernel

private def box30328_9_gram183_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram183_run64.bind (run row30328Orientation.signs 3 0x5082853232a0))).map Grid.toRows)
private def box30328_9_gram183_run96 : Option (Grid 12) := box30328_9_gram183_run96Rows.map Grid.ofRows
private theorem box30328_9_gram183_run96_eq : (box30328_9_gram183_run64.bind (run row30328Orientation.signs 3 0x5082853232a0)) = box30328_9_gram183_run96 := by decide +kernel

private theorem box30328_9_gram183_run : box30328_9_gram182_left.bind (run row30328Orientation.signs 99 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b7a2b5a0b5b1a5b0a5a3726172b052a2b1a051ba21a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b1a2b052a2b1a051ba21a1b0b2a02150) = box30328_9_gram183_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b7a2b5a0b5b1a5b0a5a3726172b052a2b1a051ba21a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b1a2b052a2b1a051ba21a1b0b2a02150 box30328_9_gram183_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b3703170 box30328_9_gram183_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072 box30328_9_gram183_run64_eq (box30328_9_gram183_run96_eq)))

def box30328_9_gram183 : Tree 12 := .close 99 0x5082853232a082b6a0b580738653a253825365b2a37263728762b052a051a1b086a0b2a072a032a063b853b782b6a0b5b1a5b0a586738073a8538753a2538253a37263726072b052a051ba21a6b0a1b0b2a082a072a032a0b370531063b853b7a2b5a0b5b1a5b0a582738073a8538753a372b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b7a2b5a0b5b1a5b0a5a3726172b052a2b1a051ba21a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b1a2b052a2b1a051ba21a1b0b2a02150
private theorem box30328_9_gram183_checked : box30328_9_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram183_run (by decide +kernel)

private def box30328_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram182_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram184_run0 : Option (Grid 12) := box30328_9_gram184_run0Rows.map Grid.ofRows
private theorem box30328_9_gram184_run0_eq : (box30328_9_gram182_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram184_run0 := by decide +kernel

private theorem box30328_9_gram184_run : box30328_9_gram182_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram184_run0 :=
  box30328_9_gram184_run0_eq

def box30328_9_gram184 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram184_checked : box30328_9_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram184_run (by decide +kernel)

def box30328_9_gram182 : Tree 12 := .split 29 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (170536739292046) box30328_9_gram183 box30328_9_gram184
private theorem box30328_9_gram182_checked : box30328_9_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram182_run box30328_9_gram182_left_eq box30328_9_gram182_right_eq box30328_9_gram183_checked box30328_9_gram184_checked

private def box30328_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram181_right.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram185_run0 : Option (Grid 12) := box30328_9_gram185_run0Rows.map Grid.ofRows
private theorem box30328_9_gram185_run0_eq : (box30328_9_gram181_right.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_9_gram185_run0 := by decide +kernel

private def box30328_9_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram185_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072))).map Grid.toRows)
private def box30328_9_gram185_run32 : Option (Grid 12) := box30328_9_gram185_run32Rows.map Grid.ofRows
private theorem box30328_9_gram185_run32_eq : (box30328_9_gram185_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072)) = box30328_9_gram185_run32 := by decide +kernel

private def box30328_9_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram185_run32.bind (run row30328Orientation.signs 31 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2))).map Grid.toRows)
private def box30328_9_gram185_run64 : Option (Grid 12) := box30328_9_gram185_run64Rows.map Grid.ofRows
private theorem box30328_9_gram185_run64_eq : (box30328_9_gram185_run32.bind (run row30328Orientation.signs 31 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2)) = box30328_9_gram185_run64 := by decide +kernel

private theorem box30328_9_gram185_run : box30328_9_gram181_right.bind (run row30328Orientation.signs 95 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_9_gram185_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_9_gram185_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072 box30328_9_gram185_run32_eq (box30328_9_gram185_run64_eq))

def box30328_9_gram185 : Tree 12 := .close 95 0x61a9918498729172817261728732a6b0a1b032a082b686738753a253825397a2a37272a032a063b853b792a6867382738753b3706370b310531063b8b3a2a672a3726072b05286b1b071a051a6b0a1b071b0b2a072a032a03170a37261723172a07272a032a0a372a0726072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75
private theorem box30328_9_gram185_checked : box30328_9_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram185_run (by decide +kernel)

def box30328_9_gram181 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram182 box30328_9_gram185
private theorem box30328_9_gram181_checked : box30328_9_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram181_run box30328_9_gram181_left_eq box30328_9_gram181_right_eq box30328_9_gram182_checked box30328_9_gram185_checked

private theorem box30328_9_gram186_run : box30328_9_gram180_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram180_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram180_right

private def box30328_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_right 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram186_left : Option (Grid 12) := box30328_9_gram186_leftRows.map Grid.ofRows
private theorem box30328_9_gram186_left_eq : splitChild? row30328Orientation.signs box30328_9_gram180_right 0 0 5 7 (-183278791363246) false = box30328_9_gram186_left := by decide +kernel

private def box30328_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram180_right 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram186_right : Option (Grid 12) := box30328_9_gram186_rightRows.map Grid.ofRows
private theorem box30328_9_gram186_right_eq : splitChild? row30328Orientation.signs box30328_9_gram180_right 0 0 5 7 (-183278791363246) true = box30328_9_gram186_right := by decide +kernel

private def box30328_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram186_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram187_run0 : Option (Grid 12) := box30328_9_gram187_run0Rows.map Grid.ofRows
private theorem box30328_9_gram187_run0_eq : (box30328_9_gram186_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram187_run0 := by decide +kernel

private theorem box30328_9_gram187_run : box30328_9_gram186_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram187_run0 :=
  box30328_9_gram187_run0_eq

def box30328_9_gram187 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram187_checked : box30328_9_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram187_run (by decide +kernel)

private def box30328_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram186_right.bind (run row30328Orientation.signs 13 0xa0b5b052a051a1b0b2a0b052b2a0a0b5b0a5b052a051a1b5ba75))).map Grid.toRows)
private def box30328_9_gram188_run0 : Option (Grid 12) := box30328_9_gram188_run0Rows.map Grid.ofRows
private theorem box30328_9_gram188_run0_eq : (box30328_9_gram186_right.bind (run row30328Orientation.signs 13 0xa0b5b052a051a1b0b2a0b052b2a0a0b5b0a5b052a051a1b5ba75)) = box30328_9_gram188_run0 := by decide +kernel

private theorem box30328_9_gram188_run : box30328_9_gram186_right.bind (run row30328Orientation.signs 13 0xa0b5b052a051a1b0b2a0b052b2a0a0b5b0a5b052a051a1b5ba75) = box30328_9_gram188_run0 :=
  box30328_9_gram188_run0_eq

private def box30328_9_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram188_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram188_left : Option (Grid 12) := box30328_9_gram188_leftRows.map Grid.ofRows
private theorem box30328_9_gram188_left_eq : splitChild? row30328Orientation.signs box30328_9_gram188_run0 0 0 0 5 (170536739292046) false = box30328_9_gram188_left := by decide +kernel

private def box30328_9_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram188_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram188_right : Option (Grid 12) := box30328_9_gram188_rightRows.map Grid.ofRows
private theorem box30328_9_gram188_right_eq : splitChild? row30328Orientation.signs box30328_9_gram188_run0 0 0 0 5 (170536739292046) true = box30328_9_gram188_right := by decide +kernel

private def box30328_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram188_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b37031706520a0b5b0a58073a37231726072b052a1b071b0b3a0b2a072a032a0a372b052a05187b0a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_9_gram189_run0 : Option (Grid 12) := box30328_9_gram189_run0Rows.map Grid.ofRows
private theorem box30328_9_gram189_run0_eq : (box30328_9_gram188_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b37031706520a0b5b0a58073a37231726072b052a1b071b0b3a0b2a072a032a0a372b052a05187b0a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_9_gram189_run0 := by decide +kernel

private def box30328_9_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram189_run0.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b3703170))).map Grid.toRows)
private def box30328_9_gram189_run32 : Option (Grid 12) := box30328_9_gram189_run32Rows.map Grid.ofRows
private theorem box30328_9_gram189_run32_eq : (box30328_9_gram189_run0.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b3703170)) = box30328_9_gram189_run32 := by decide +kernel

private def box30328_9_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram189_run32.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_9_gram189_run64 : Option (Grid 12) := box30328_9_gram189_run64Rows.map Grid.ofRows
private theorem box30328_9_gram189_run64_eq : (box30328_9_gram189_run32.bind (run row30328Orientation.signs 1 0x8520)) = box30328_9_gram189_run64 := by decide +kernel

private theorem box30328_9_gram189_run : box30328_9_gram188_left.bind (run row30328Orientation.signs 65 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b37031706520a0b5b0a58073a37231726072b052a1b071b0b3a0b2a072a032a0a372b052a05187b0a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_9_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b37031706520a0b5b0a58073a37231726072b052a1b071b0b3a0b2a072a032a0a372b052a05187b0a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150 box30328_9_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b3703170 box30328_9_gram189_run32_eq (box30328_9_gram189_run64_eq))

def box30328_9_gram189 : Tree 12 := .close 65 0x852082b68073865387628052653232a063b882b672b58253a372637286a0b2a032a082308073a8538753a672a3725310a8b753b772b5a051ba2187b032a0b37031706520a0b5b0a58073a37231726072b052a1b071b0b3a0b2a072a032a0a372b052a05187b0a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150
private theorem box30328_9_gram189_checked : box30328_9_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram189_run (by decide +kernel)

private def box30328_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram188_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram190_run0 : Option (Grid 12) := box30328_9_gram190_run0Rows.map Grid.ofRows
private theorem box30328_9_gram190_run0_eq : (box30328_9_gram188_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram190_run0 := by decide +kernel

private theorem box30328_9_gram190_run : box30328_9_gram188_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram190_run0 :=
  box30328_9_gram190_run0_eq

def box30328_9_gram190 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram190_checked : box30328_9_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram190_run (by decide +kernel)

def box30328_9_gram188 : Tree 12 := .split 13 0xa0b5b052a051a1b0b2a0b052b2a0a0b5b0a5b052a051a1b5ba75 0 5 (170536739292046) box30328_9_gram189 box30328_9_gram190
private theorem box30328_9_gram188_checked : box30328_9_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram186_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram188_run box30328_9_gram188_left_eq box30328_9_gram188_right_eq box30328_9_gram189_checked box30328_9_gram190_checked

def box30328_9_gram186 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram187 box30328_9_gram188
private theorem box30328_9_gram186_checked : box30328_9_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram186_run box30328_9_gram186_left_eq box30328_9_gram186_right_eq box30328_9_gram187_checked box30328_9_gram188_checked

def box30328_9_gram180 : Tree 12 := .split 2 0x61202150 0 7 (88640651402743) box30328_9_gram181 box30328_9_gram186
private theorem box30328_9_gram180_checked : box30328_9_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram180_run box30328_9_gram180_left_eq box30328_9_gram180_right_eq box30328_9_gram181_checked box30328_9_gram186_checked

private def box30328_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram179_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_9_gram191_run0 : Option (Grid 12) := box30328_9_gram191_run0Rows.map Grid.ofRows
private theorem box30328_9_gram191_run0_eq : (box30328_9_gram179_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_9_gram191_run0 := by decide +kernel

private theorem box30328_9_gram191_run : box30328_9_gram179_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_9_gram191_run0 :=
  box30328_9_gram191_run0_eq

private def box30328_9_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram191_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram191_left : Option (Grid 12) := box30328_9_gram191_leftRows.map Grid.ofRows
private theorem box30328_9_gram191_left_eq : splitChild? row30328Orientation.signs box30328_9_gram191_run0 0 0 0 7 (88640651402743) false = box30328_9_gram191_left := by decide +kernel

private def box30328_9_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram191_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram191_right : Option (Grid 12) := box30328_9_gram191_rightRows.map Grid.ofRows
private theorem box30328_9_gram191_right_eq : splitChild? row30328Orientation.signs box30328_9_gram191_run0 0 0 0 7 (88640651402743) true = box30328_9_gram191_right := by decide +kernel

private theorem box30328_9_gram192_run : box30328_9_gram191_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram191_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram191_left

private def box30328_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram191_left 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram192_left : Option (Grid 12) := box30328_9_gram192_leftRows.map Grid.ofRows
private theorem box30328_9_gram192_left_eq : splitChild? row30328Orientation.signs box30328_9_gram191_left 0 0 5 7 (-183278791363246) false = box30328_9_gram192_left := by decide +kernel

private def box30328_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram191_left 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram192_right : Option (Grid 12) := box30328_9_gram192_rightRows.map Grid.ofRows
private theorem box30328_9_gram192_right_eq : splitChild? row30328Orientation.signs box30328_9_gram191_left 0 0 5 7 (-183278791363246) true = box30328_9_gram192_right := by decide +kernel

private def box30328_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram192_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram193_run0 : Option (Grid 12) := box30328_9_gram193_run0Rows.map Grid.ofRows
private theorem box30328_9_gram193_run0_eq : (box30328_9_gram192_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram193_run0 := by decide +kernel

private theorem box30328_9_gram193_run : box30328_9_gram192_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram193_run0 :=
  box30328_9_gram193_run0_eq

def box30328_9_gram193 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram193_checked : box30328_9_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram193_run (by decide +kernel)

private def box30328_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram192_right.bind (run row30328Orientation.signs 27 0x72b5a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_9_gram194_run0 : Option (Grid 12) := box30328_9_gram194_run0Rows.map Grid.ofRows
private theorem box30328_9_gram194_run0_eq : (box30328_9_gram192_right.bind (run row30328Orientation.signs 27 0x72b5a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75b075)) = box30328_9_gram194_run0 := by decide +kernel

private theorem box30328_9_gram194_run : box30328_9_gram192_right.bind (run row30328Orientation.signs 27 0x72b5a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75b075) = box30328_9_gram194_run0 :=
  box30328_9_gram194_run0_eq

private def box30328_9_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram194_run0 0 0 0 5 (193935621546133) false).map Grid.toRows)
private def box30328_9_gram194_left : Option (Grid 12) := box30328_9_gram194_leftRows.map Grid.ofRows
private theorem box30328_9_gram194_left_eq : splitChild? row30328Orientation.signs box30328_9_gram194_run0 0 0 0 5 (193935621546133) false = box30328_9_gram194_left := by decide +kernel

private def box30328_9_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram194_run0 0 0 0 5 (193935621546133) true).map Grid.toRows)
private def box30328_9_gram194_right : Option (Grid 12) := box30328_9_gram194_rightRows.map Grid.ofRows
private theorem box30328_9_gram194_right_eq : splitChild? row30328Orientation.signs box30328_9_gram194_run0 0 0 0 5 (193935621546133) true = box30328_9_gram194_right := by decide +kernel

private def box30328_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram194_left.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0b310531092a6a2b5a0b5b1a5b0a531727152b0527251a051ba21a1b0b2a03270a2b5a0b5b1a5b0a5a1727152b052a2b1b2717251a051ba21a1b0537071502150))).map Grid.toRows)
private def box30328_9_gram195_run0 : Option (Grid 12) := box30328_9_gram195_run0Rows.map Grid.ofRows
private theorem box30328_9_gram195_run0_eq : (box30328_9_gram194_left.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0b310531092a6a2b5a0b5b1a5b0a531727152b0527251a051ba21a1b0b2a03270a2b5a0b5b1a5b0a5a1727152b052a2b1b2717251a051ba21a1b0537071502150)) = box30328_9_gram195_run0 := by decide +kernel

private def box30328_9_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram195_run0.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0))).map Grid.toRows)
private def box30328_9_gram195_run32 : Option (Grid 12) := box30328_9_gram195_run32Rows.map Grid.ofRows
private theorem box30328_9_gram195_run32_eq : (box30328_9_gram195_run0.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0)) = box30328_9_gram195_run32 := by decide +kernel

private def box30328_9_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram195_run32.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b29172))).map Grid.toRows)
private def box30328_9_gram195_run64 : Option (Grid 12) := box30328_9_gram195_run64Rows.map Grid.ofRows
private theorem box30328_9_gram195_run64_eq : (box30328_9_gram195_run32.bind (run row30328Orientation.signs 32 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b29172)) = box30328_9_gram195_run64 := by decide +kernel

private def box30328_9_gram195_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram195_run64.bind (run row30328Orientation.signs 4 0x6520651061a960b8))).map Grid.toRows)
private def box30328_9_gram195_run96 : Option (Grid 12) := box30328_9_gram195_run96Rows.map Grid.ofRows
private theorem box30328_9_gram195_run96_eq : (box30328_9_gram195_run64.bind (run row30328Orientation.signs 4 0x6520651061a960b8)) = box30328_9_gram195_run96 := by decide +kernel

private theorem box30328_9_gram195_run : box30328_9_gram194_left.bind (run row30328Orientation.signs 100 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0b310531092a6a2b5a0b5b1a5b0a531727152b0527251a051ba21a1b0b2a03270a2b5a0b5b1a5b0a5a1727152b052a2b1b2717251a051ba21a1b0537071502150) = box30328_9_gram195_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0b310531092a6a2b5a0b5b1a5b0a531727152b0527251a051ba21a1b0b2a03270a2b5a0b5b1a5b0a5a1727152b052a2b1b2717251a051ba21a1b0537071502150 box30328_9_gram195_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0 box30328_9_gram195_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b29172 box30328_9_gram195_run64_eq (box30328_9_gram195_run96_eq)))

def box30328_9_gram195 : Tree 12 := .close 100 0x6520651061a960b880b6b0a5807387538653b0a2a67265726372a17260727152a2b1b2617261a051a6b0a1b0b2a072a032a0531061a963b8a3b753b7a2b5a0b5b1a5b0a565b2917261726072b052a051ba21a6b0a1b071b0b2a072a08670b3703170b31031b792a6a2b5a0b5b1a571a5b0a58073875397a2a6726072b0527251a051ba21a1b0b2a0b310531092a6a2b5a0b5b1a5b0a531727152b0527251a051ba21a1b0b2a03270a2b5a0b5b1a5b0a5a1727152b052a2b1b2717251a051ba21a1b0537071502150
private theorem box30328_9_gram195_checked : box30328_9_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram195_run (by decide +kernel)

private def box30328_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram194_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram196_run0 : Option (Grid 12) := box30328_9_gram196_run0Rows.map Grid.ofRows
private theorem box30328_9_gram196_run0_eq : (box30328_9_gram194_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram196_run0 := by decide +kernel

private theorem box30328_9_gram196_run : box30328_9_gram194_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram196_run0 :=
  box30328_9_gram196_run0_eq

def box30328_9_gram196 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram196_checked : box30328_9_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram194_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram196_run (by decide +kernel)

def box30328_9_gram194 : Tree 12 := .split 27 0x72b5a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75b075 0 5 (193935621546133) box30328_9_gram195 box30328_9_gram196
private theorem box30328_9_gram194_checked : box30328_9_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram192_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram194_run box30328_9_gram194_left_eq box30328_9_gram194_right_eq box30328_9_gram195_checked box30328_9_gram196_checked

def box30328_9_gram192 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram193 box30328_9_gram194
private theorem box30328_9_gram192_checked : box30328_9_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram192_run box30328_9_gram192_left_eq box30328_9_gram192_right_eq box30328_9_gram193_checked box30328_9_gram194_checked

private def box30328_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram191_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram197_run0 : Option (Grid 12) := box30328_9_gram197_run0Rows.map Grid.ofRows
private theorem box30328_9_gram197_run0_eq : (box30328_9_gram191_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram197_run0 := by decide +kernel

private theorem box30328_9_gram197_run : box30328_9_gram191_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram197_run0 :=
  box30328_9_gram197_run0_eq

def box30328_9_gram197 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram197_checked : box30328_9_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram191_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram197_run (by decide +kernel)

def box30328_9_gram191 : Tree 12 := .split 2 0x61202150 0 7 (88640651402743) box30328_9_gram192 box30328_9_gram197
private theorem box30328_9_gram191_checked : box30328_9_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram191_run box30328_9_gram191_left_eq box30328_9_gram191_right_eq box30328_9_gram192_checked box30328_9_gram197_checked

def box30328_9_gram179 : Tree 12 := .split 2 0xb2a5ba75 0 5 (182236180419090) box30328_9_gram180 box30328_9_gram191
theorem box30328_9_gram179_checked : box30328_9_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram179_run box30328_9_gram179_left_eq box30328_9_gram179_right_eq box30328_9_gram180_checked box30328_9_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
