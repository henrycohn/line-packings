module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram179_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
private def box30328_26_gram187_run0 : Option (Grid 12) := box30328_26_gram187_run0Rows.map Grid.ofRows
private theorem box30328_26_gram187_run0_eq : (box30328_26_gram179_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_26_gram187_run0 := by decide +kernel

private theorem box30328_26_gram187_run : box30328_26_gram179_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_26_gram187_run0 :=
  box30328_26_gram187_run0_eq

private def box30328_26_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram187_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram187_left : Option (Grid 12) := box30328_26_gram187_leftRows.map Grid.ofRows
private theorem box30328_26_gram187_left_eq : splitChild? row30328Orientation.signs box30328_26_gram187_run0 0 0 0 7 (50318914074800) false = box30328_26_gram187_left := by decide +kernel

private def box30328_26_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram187_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram187_right : Option (Grid 12) := box30328_26_gram187_rightRows.map Grid.ofRows
private theorem box30328_26_gram187_right_eq : splitChild? row30328Orientation.signs box30328_26_gram187_run0 0 0 0 7 (50318914074800) true = box30328_26_gram187_right := by decide +kernel

private def box30328_26_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram187_left.bind (run row30328Orientation.signs 32 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051a1b071b072a0ba70a670a270b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_26_gram188_run0 : Option (Grid 12) := box30328_26_gram188_run0Rows.map Grid.ofRows
private theorem box30328_26_gram188_run0_eq : (box30328_26_gram187_left.bind (run row30328Orientation.signs 32 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051a1b071b072a0ba70a670a270b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120)) = box30328_26_gram188_run0 := by decide +kernel

private def box30328_26_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram188_run0.bind (run row30328Orientation.signs 32 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051))).map Grid.toRows)
private def box30328_26_gram188_run32 : Option (Grid 12) := box30328_26_gram188_run32Rows.map Grid.ofRows
private theorem box30328_26_gram188_run32_eq : (box30328_26_gram188_run0.bind (run row30328Orientation.signs 32 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051)) = box30328_26_gram188_run32 := by decide +kernel

private def box30328_26_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram188_run32.bind (run row30328Orientation.signs 27 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b2))).map Grid.toRows)
private def box30328_26_gram188_run64 : Option (Grid 12) := box30328_26_gram188_run64Rows.map Grid.ofRows
private theorem box30328_26_gram188_run64_eq : (box30328_26_gram188_run32.bind (run row30328Orientation.signs 27 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b2)) = box30328_26_gram188_run64 := by decide +kernel

private theorem box30328_26_gram188_run : box30328_26_gram187_left.bind (run row30328Orientation.signs 91 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051a1b071b072a0ba70a670a270b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120) = box30328_26_gram188_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051a1b071b072a0ba70a670a270b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120 box30328_26_gram188_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051 box30328_26_gram188_run32_eq (box30328_26_gram188_run64_eq))

def box30328_26_gram188 : Tree 12 := .close 91 0x40a990b6a4966472a072607274b1b4a142a1b07142514051a6b0b9a02170a4605460741021ba64a942a990a79276907672b571a565b297a2b0a290a270a260a2a6726572a0726072a451a051a6b076b075b065b0a1b0b2a072a0ba70a270b17092a672b571a5a672a0726072b05254b1b271b071a051a1b071b072a0ba70a670a270b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120
private theorem box30328_26_gram188_checked : box30328_26_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram187_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram188_run (by decide +kernel)

private theorem box30328_26_gram189_run : box30328_26_gram187_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram187_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram187_right

private def box30328_26_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram187_right 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram189_left : Option (Grid 12) := box30328_26_gram189_leftRows.map Grid.ofRows
private theorem box30328_26_gram189_left_eq : splitChild? row30328Orientation.signs box30328_26_gram187_right 0 0 5 7 (-188398786697939) false = box30328_26_gram189_left := by decide +kernel

private def box30328_26_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram187_right 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram189_right : Option (Grid 12) := box30328_26_gram189_rightRows.map Grid.ofRows
private theorem box30328_26_gram189_right_eq : splitChild? row30328Orientation.signs box30328_26_gram187_right 0 0 5 7 (-188398786697939) true = box30328_26_gram189_right := by decide +kernel

private def box30328_26_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram189_left.bind (run row30328Orientation.signs 23 0xa0726072b071a051a1b0b2a072a072b571a5a072b052a051a1b0b2a072a0a072b052a05172b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram190_run0 : Option (Grid 12) := box30328_26_gram190_run0Rows.map Grid.ofRows
private theorem box30328_26_gram190_run0_eq : (box30328_26_gram189_left.bind (run row30328Orientation.signs 23 0xa0726072b071a051a1b0b2a072a072b571a5a072b052a051a1b0b2a072a0a072b052a05172b5a1b5b2a5b0a5ba75)) = box30328_26_gram190_run0 := by decide +kernel

private theorem box30328_26_gram190_run : box30328_26_gram189_left.bind (run row30328Orientation.signs 23 0xa0726072b071a051a1b0b2a072a072b571a5a072b052a051a1b0b2a072a0a072b052a05172b5a1b5b2a5b0a5ba75) = box30328_26_gram190_run0 :=
  box30328_26_gram190_run0_eq

private def box30328_26_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram190_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram190_left : Option (Grid 12) := box30328_26_gram190_leftRows.map Grid.ofRows
private theorem box30328_26_gram190_left_eq : splitChild? row30328Orientation.signs box30328_26_gram190_run0 0 0 0 5 (152183712950925) false = box30328_26_gram190_left := by decide +kernel

private def box30328_26_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram190_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram190_right : Option (Grid 12) := box30328_26_gram190_rightRows.map Grid.ofRows
private theorem box30328_26_gram190_right_eq : splitChild? row30328Orientation.signs box30328_26_gram190_run0 0 0 0 5 (152183712950925) true = box30328_26_gram190_right := by decide +kernel

private def box30328_26_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram190_left.bind (run row30328Orientation.signs 32 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a032a0a37261726072605276b065b032a092a6a672a3726072a6b076b0a1b071b0b2a072a032a0ba50a0b5b0a5a37272a032a0ba70a370a270b170b052a0512150))).map Grid.toRows)
private def box30328_26_gram191_run0 : Option (Grid 12) := box30328_26_gram191_run0Rows.map Grid.ofRows
private theorem box30328_26_gram191_run0_eq : (box30328_26_gram190_left.bind (run row30328Orientation.signs 32 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a032a0a37261726072605276b065b032a092a6a672a3726072a6b076b0a1b071b0b2a072a032a0ba50a0b5b0a5a37272a032a0ba70a370a270b170b052a0512150)) = box30328_26_gram191_run0 := by decide +kernel

private def box30328_26_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram191_run0.bind (run row30328Orientation.signs 14 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a0))).map Grid.toRows)
private def box30328_26_gram191_run32 : Option (Grid 12) := box30328_26_gram191_run32Rows.map Grid.ofRows
private theorem box30328_26_gram191_run32_eq : (box30328_26_gram191_run0.bind (run row30328Orientation.signs 14 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a0)) = box30328_26_gram191_run32 := by decide +kernel

private theorem box30328_26_gram191_run : box30328_26_gram190_left.bind (run row30328Orientation.signs 46 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a032a0a37261726072605276b065b032a092a6a672a3726072a6b076b0a1b071b0b2a072a032a0ba50a0b5b0a5a37272a032a0ba70a370a270b170b052a0512150) = box30328_26_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a032a0a37261726072605276b065b032a092a6a672a3726072a6b076b0a1b071b0b2a072a032a0ba50a0b5b0a5a37272a032a0ba70a370a270b170b052a0512150 box30328_26_gram191_run0_eq (box30328_26_gram191_run32_eq)

private def box30328_26_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram191_run32 0 0 0 7 (61637225061036) false).map Grid.toRows)
private def box30328_26_gram191_left : Option (Grid 12) := box30328_26_gram191_leftRows.map Grid.ofRows
private theorem box30328_26_gram191_left_eq : splitChild? row30328Orientation.signs box30328_26_gram191_run32 0 0 0 7 (61637225061036) false = box30328_26_gram191_left := by decide +kernel

private def box30328_26_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram191_run32 0 0 0 7 (61637225061036) true).map Grid.toRows)
private def box30328_26_gram191_right : Option (Grid 12) := box30328_26_gram191_rightRows.map Grid.ofRows
private theorem box30328_26_gram191_right_eq : splitChild? row30328Orientation.signs box30328_26_gram191_run32 0 0 0 7 (61637225061036) true = box30328_26_gram191_right := by decide +kernel

private def box30328_26_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram191_left.bind (run row30328Orientation.signs 30 0x918498729172873297a072a032a0a3708730813082b680b692769076865397a290a260a2a6726572a0726072b071a6b0b2a072a0ba706370a2703170))).map Grid.toRows)
private def box30328_26_gram192_run0 : Option (Grid 12) := box30328_26_gram192_run0Rows.map Grid.ofRows
private theorem box30328_26_gram192_run0_eq : (box30328_26_gram191_left.bind (run row30328Orientation.signs 30 0x918498729172873297a072a032a0a3708730813082b680b692769076865397a290a260a2a6726572a0726072b071a6b0b2a072a0ba706370a2703170)) = box30328_26_gram192_run0 := by decide +kernel

private theorem box30328_26_gram192_run : box30328_26_gram191_left.bind (run row30328Orientation.signs 30 0x918498729172873297a072a032a0a3708730813082b680b692769076865397a290a260a2a6726572a0726072b071a6b0b2a072a0ba706370a2703170) = box30328_26_gram192_run0 :=
  box30328_26_gram192_run0_eq

def box30328_26_gram192 : Tree 12 := .close 30 0x918498729172873297a072a032a0a3708730813082b680b692769076865397a290a260a2a6726572a0726072b071a6b0b2a072a0ba706370a2703170
private theorem box30328_26_gram192_checked : box30328_26_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram191_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram192_run (by decide +kernel)

private def box30328_26_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram191_right.bind (run row30328Orientation.signs 32 0x61a9918498729172617287b076b097a08730813082b6865390a280526052653263b882b692a686538253a6b063705310321063b853b782b68653607276b0b37063703170))).map Grid.toRows)
private def box30328_26_gram193_run0 : Option (Grid 12) := box30328_26_gram193_run0Rows.map Grid.ofRows
private theorem box30328_26_gram193_run0_eq : (box30328_26_gram191_right.bind (run row30328Orientation.signs 32 0x61a9918498729172617287b076b097a08730813082b6865390a280526052653263b882b692a686538253a6b063705310321063b853b782b68653607276b0b37063703170)) = box30328_26_gram193_run0 := by decide +kernel

private def box30328_26_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram193_run0.bind (run row30328Orientation.signs 2 0x61a99184))).map Grid.toRows)
private def box30328_26_gram193_run32 : Option (Grid 12) := box30328_26_gram193_run32Rows.map Grid.ofRows
private theorem box30328_26_gram193_run32_eq : (box30328_26_gram193_run0.bind (run row30328Orientation.signs 2 0x61a99184)) = box30328_26_gram193_run32 := by decide +kernel

private theorem box30328_26_gram193_run : box30328_26_gram191_right.bind (run row30328Orientation.signs 34 0x61a9918498729172617287b076b097a08730813082b6865390a280526052653263b882b692a686538253a6b063705310321063b853b782b68653607276b0b37063703170) = box30328_26_gram193_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x61a9918498729172617287b076b097a08730813082b6865390a280526052653263b882b692a686538253a6b063705310321063b853b782b68653607276b0b37063703170 box30328_26_gram193_run0_eq (box30328_26_gram193_run32_eq)

def box30328_26_gram193 : Tree 12 := .close 34 0x61a9918498729172617287b076b097a08730813082b6865390a280526052653263b882b692a686538253a6b063705310321063b853b782b68653607276b0b37063703170
private theorem box30328_26_gram193_checked : box30328_26_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram191_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram193_run (by decide +kernel)

def box30328_26_gram191 : Tree 12 := .split 46 0x53b7b3a0a372637232a031b7a37232a0a37232a0a37286b165b0b3a032a0a37261726072605276b065b032a092a6a672a3726072a6b076b0a1b071b0b2a072a032a0ba50a0b5b0a5a37272a032a0ba70a370a270b170b052a0512150 0 7 (61637225061036) box30328_26_gram192 box30328_26_gram193
private theorem box30328_26_gram191_checked : box30328_26_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram190_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram191_run box30328_26_gram191_left_eq box30328_26_gram191_right_eq box30328_26_gram192_checked box30328_26_gram193_checked

private def box30328_26_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram190_right.bind (run row30328Orientation.signs 32 0x92a6a67263726072b052a051a6b0a1b0b2a072a032a0a0b5b0a5b052a051a1b0b2a0ba70a370ba50a0b56072b052a051a1b0b2a072a0b0a5ba70b052b271a05165a02150))).map Grid.toRows)
private def box30328_26_gram194_run0 : Option (Grid 12) := box30328_26_gram194_run0Rows.map Grid.ofRows
private theorem box30328_26_gram194_run0_eq : (box30328_26_gram190_right.bind (run row30328Orientation.signs 32 0x92a6a67263726072b052a051a6b0a1b0b2a072a032a0a0b5b0a5b052a051a1b0b2a0ba70a370ba50a0b56072b052a051a1b0b2a072a0b0a5ba70b052b271a05165a02150)) = box30328_26_gram194_run0 := by decide +kernel

private def box30328_26_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram194_run0.bind (run row30328Orientation.signs 2 0x92a6a672))).map Grid.toRows)
private def box30328_26_gram194_run32 : Option (Grid 12) := box30328_26_gram194_run32Rows.map Grid.ofRows
private theorem box30328_26_gram194_run32_eq : (box30328_26_gram194_run0.bind (run row30328Orientation.signs 2 0x92a6a672)) = box30328_26_gram194_run32 := by decide +kernel

private theorem box30328_26_gram194_run : box30328_26_gram190_right.bind (run row30328Orientation.signs 34 0x92a6a67263726072b052a051a6b0a1b0b2a072a032a0a0b5b0a5b052a051a1b0b2a0ba70a370ba50a0b56072b052a051a1b0b2a072a0b0a5ba70b052b271a05165a02150) = box30328_26_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x92a6a67263726072b052a051a6b0a1b0b2a072a032a0a0b5b0a5b052a051a1b0b2a0ba70a370ba50a0b56072b052a051a1b0b2a072a0b0a5ba70b052b271a05165a02150 box30328_26_gram194_run0_eq (box30328_26_gram194_run32_eq)

private def box30328_26_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram194_run32 0 0 0 7 (61637225061036) false).map Grid.toRows)
private def box30328_26_gram194_left : Option (Grid 12) := box30328_26_gram194_leftRows.map Grid.ofRows
private theorem box30328_26_gram194_left_eq : splitChild? row30328Orientation.signs box30328_26_gram194_run32 0 0 0 7 (61637225061036) false = box30328_26_gram194_left := by decide +kernel

private def box30328_26_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram194_run32 0 0 0 7 (61637225061036) true).map Grid.toRows)
private def box30328_26_gram194_right : Option (Grid 12) := box30328_26_gram194_rightRows.map Grid.ofRows
private theorem box30328_26_gram194_right_eq : splitChild? row30328Orientation.signs box30328_26_gram194_run32 0 0 0 7 (61637225061036) true = box30328_26_gram194_right := by decide +kernel

private def box30328_26_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram194_left.bind (run row30328Orientation.signs 32 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b076b065b0a1b097a072a0ba70b3706370a270b170ba50b31053b731b7a0b5b0a590a26372a0726072b052b271a05176b0a1b071b0b3a072a0ba70a370a270b170))).map Grid.toRows)
private def box30328_26_gram195_run0 : Option (Grid 12) := box30328_26_gram195_run0Rows.map Grid.ofRows
private theorem box30328_26_gram195_run0_eq : (box30328_26_gram194_left.bind (run row30328Orientation.signs 32 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b076b065b0a1b097a072a0ba70b3706370a270b170ba50b31053b731b7a0b5b0a590a26372a0726072b052b271a05176b0a1b071b0b3a072a0ba70a370a270b170)) = box30328_26_gram195_run0 := by decide +kernel

private def box30328_26_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram195_run0.bind (run row30328Orientation.signs 18 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b0))).map Grid.toRows)
private def box30328_26_gram195_run32 : Option (Grid 12) := box30328_26_gram195_run32Rows.map Grid.ofRows
private theorem box30328_26_gram195_run32_eq : (box30328_26_gram195_run0.bind (run row30328Orientation.signs 18 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b0)) = box30328_26_gram195_run32 := by decide +kernel

private theorem box30328_26_gram195_run : box30328_26_gram194_left.bind (run row30328Orientation.signs 50 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b076b065b0a1b097a072a0ba70b3706370a270b170ba50b31053b731b7a0b5b0a590a26372a0726072b052b271a05176b0a1b071b0b3a072a0ba70a370a270b170) = box30328_26_gram195_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b076b065b0a1b097a072a0ba70b3706370a270b170ba50b31053b731b7a0b5b0a590a26372a0726072b052b271a05176b0a1b071b0b3a072a0ba70a370a270b170 box30328_26_gram195_run0_eq (box30328_26_gram195_run32_eq)

def box30328_26_gram195 : Tree 12 := .close 50 0x6341431064a961a940a963b843b831b790a690768653a672917261726072a451a051a6b076b065b0a1b097a072a0ba70b3706370a270b170ba50b31053b731b7a0b5b0a590a26372a0726072b052b271a05176b0a1b071b0b3a072a0ba70a370a270b170
private theorem box30328_26_gram195_checked : box30328_26_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram195_run (by decide +kernel)

private def box30328_26_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram194_right.bind (run row30328Orientation.signs 32 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6865382536532405163b882b680738753865386b165b063705310321043b853b76172607276b074b0b2a0b37031703120a0b5b0a571b0b3a072a0ba70a3703270))).map Grid.toRows)
private def box30328_26_gram196_run0 : Option (Grid 12) := box30328_26_gram196_run0Rows.map Grid.ofRows
private theorem box30328_26_gram196_run0_eq : (box30328_26_gram194_right.bind (run row30328Orientation.signs 32 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6865382536532405163b882b680738753865386b165b063705310321043b853b76172607276b074b0b2a0b37031703120a0b5b0a571b0b3a072a0ba70a3703270)) = box30328_26_gram196_run0 := by decide +kernel

private def box30328_26_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram196_run0.bind (run row30328Orientation.signs 32 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6))).map Grid.toRows)
private def box30328_26_gram196_run32 : Option (Grid 12) := box30328_26_gram196_run32Rows.map Grid.ofRows
private theorem box30328_26_gram196_run32_eq : (box30328_26_gram196_run0.bind (run row30328Orientation.signs 32 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6)) = box30328_26_gram196_run32 := by decide +kernel

private def box30328_26_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram196_run32.bind (run row30328Orientation.signs 2 0x63413170))).map Grid.toRows)
private def box30328_26_gram196_run64 : Option (Grid 12) := box30328_26_gram196_run64Rows.map Grid.ofRows
private theorem box30328_26_gram196_run64_eq : (box30328_26_gram196_run32.bind (run row30328Orientation.signs 2 0x63413170)) = box30328_26_gram196_run64 := by decide +kernel

private theorem box30328_26_gram196_run : box30328_26_gram194_right.bind (run row30328Orientation.signs 66 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6865382536532405163b882b680738753865386b165b063705310321043b853b76172607276b074b0b2a0b37031703120a0b5b0a571b0b3a072a0ba70a3703270) = box30328_26_gram196_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6865382536532405163b882b680738753865386b165b063705310321043b853b76172607276b074b0b2a0b37031703120a0b5b0a571b0b3a072a0ba70a3703270 box30328_26_gram196_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6 box30328_26_gram196_run32_eq (box30328_26_gram196_run64_eq))

def box30328_26_gram196 : Tree 12 := .close 66 0x63413170431064a963b840b6b486b0a58653647171b061b0a4807480a870a850873064a974838073653287b0a6b076b0a480ba70a870a850a8308730b052805263b882b6865382536532405163b882b680738753865386b165b063705310321043b853b76172607276b074b0b2a0b37031703120a0b5b0a571b0b3a072a0ba70a3703270
private theorem box30328_26_gram196_checked : box30328_26_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram194_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram196_run (by decide +kernel)

def box30328_26_gram194 : Tree 12 := .split 34 0x92a6a67263726072b052a051a6b0a1b0b2a072a032a0a0b5b0a5b052a051a1b0b2a0ba70a370ba50a0b56072b052a051a1b0b2a072a0b0a5ba70b052b271a05165a02150 0 7 (61637225061036) box30328_26_gram195 box30328_26_gram196
private theorem box30328_26_gram194_checked : box30328_26_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram190_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram194_run box30328_26_gram194_left_eq box30328_26_gram194_right_eq box30328_26_gram195_checked box30328_26_gram196_checked

def box30328_26_gram190 : Tree 12 := .split 23 0xa0726072b071a051a1b0b2a072a072b571a5a072b052a051a1b0b2a072a0a072b052a05172b5a1b5b2a5b0a5ba75 0 5 (152183712950925) box30328_26_gram191 box30328_26_gram194
private theorem box30328_26_gram190_checked : box30328_26_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram190_run box30328_26_gram190_left_eq box30328_26_gram190_right_eq box30328_26_gram191_checked box30328_26_gram194_checked

private def box30328_26_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram189_right.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a07120b0a7a072b052a05172b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram197_run0 : Option (Grid 12) := box30328_26_gram197_run0Rows.map Grid.ofRows
private theorem box30328_26_gram197_run0_eq : (box30328_26_gram189_right.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a07120b0a7a072b052a05172b5a1b5b2a571a5ba75)) = box30328_26_gram197_run0 := by decide +kernel

private def box30328_26_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram197_run0.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a072))).map Grid.toRows)
private def box30328_26_gram197_run32 : Option (Grid 12) := box30328_26_gram197_run32Rows.map Grid.ofRows
private theorem box30328_26_gram197_run32_eq : (box30328_26_gram197_run0.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a072)) = box30328_26_gram197_run32 := by decide +kernel

private def box30328_26_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram197_run32.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a0))).map Grid.toRows)
private def box30328_26_gram197_run64 : Option (Grid 12) := box30328_26_gram197_run64Rows.map Grid.ofRows
private theorem box30328_26_gram197_run64_eq : (box30328_26_gram197_run32.bind (run row30328Orientation.signs 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a0)) = box30328_26_gram197_run64 := by decide +kernel

private theorem box30328_26_gram197_run : box30328_26_gram189_right.bind (run row30328Orientation.signs 96 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a07120b0a7a072b052a05172b5a1b5b2a571a5ba75) = box30328_26_gram197_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a07120b0a7a072b052a05172b5a1b5b2a571a5ba75 box30328_26_gram197_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a072 box30328_26_gram197_run32_eq (box30328_26_gram197_run64_eq))

def box30328_26_gram197 : Tree 12 := .close 96 0x7632634132a03160431064a961a940a963b843b831b790a691769076865397a290a2a6726572a372637291726172a0726072a451a051a6b076b0a1b071b072a032a0ba70a270b170b310531053b731b792a697a2a672a372a0726072b052b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a07120b0a7a072b052a05172b5a1b5b2a571a5ba75
private theorem box30328_26_gram197_checked : box30328_26_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram197_run (by decide +kernel)

def box30328_26_gram189 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram190 box30328_26_gram197
private theorem box30328_26_gram189_checked : box30328_26_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram189_run box30328_26_gram189_left_eq box30328_26_gram189_right_eq box30328_26_gram190_checked box30328_26_gram197_checked

def box30328_26_gram187 : Tree 12 := .split 5 0xa0b5b052a05140512150 0 7 (50318914074800) box30328_26_gram188 box30328_26_gram189
theorem box30328_26_gram187_checked : box30328_26_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram187_run box30328_26_gram187_left_eq box30328_26_gram187_right_eq box30328_26_gram188_checked box30328_26_gram189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
