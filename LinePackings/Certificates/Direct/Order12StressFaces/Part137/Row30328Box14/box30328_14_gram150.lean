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
private def box30328_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram124_right.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_14_gram150_run0 : Option (Grid 12) := box30328_14_gram150_run0Rows.map Grid.ofRows
private theorem box30328_14_gram150_run0_eq : (box30328_14_gram124_right.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_14_gram150_run0 := by decide +kernel

private theorem box30328_14_gram150_run : box30328_14_gram124_right.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_14_gram150_run0 :=
  box30328_14_gram150_run0_eq

private def box30328_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram150_left : Option (Grid 12) := box30328_14_gram150_leftRows.map Grid.ofRows
private theorem box30328_14_gram150_left_eq : splitChild? row30328Orientation.signs box30328_14_gram150_run0 0 0 0 7 (90676120585678) false = box30328_14_gram150_left := by decide +kernel

private def box30328_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram150_right : Option (Grid 12) := box30328_14_gram150_rightRows.map Grid.ofRows
private theorem box30328_14_gram150_right_eq : splitChild? row30328Orientation.signs box30328_14_gram150_run0 0 0 0 7 (90676120585678) true = box30328_14_gram150_right := by decide +kernel

private theorem box30328_14_gram151_run : box30328_14_gram150_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram150_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram150_left

private def box30328_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram151_left : Option (Grid 12) := box30328_14_gram151_leftRows.map Grid.ofRows
private theorem box30328_14_gram151_left_eq : splitChild? row30328Orientation.signs box30328_14_gram150_left 0 0 5 7 (-184730199710416) false = box30328_14_gram151_left := by decide +kernel

private def box30328_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram151_right : Option (Grid 12) := box30328_14_gram151_rightRows.map Grid.ofRows
private theorem box30328_14_gram151_right_eq : splitChild? row30328Orientation.signs box30328_14_gram150_left 0 0 5 7 (-184730199710416) true = box30328_14_gram151_right := by decide +kernel

private def box30328_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram151_left.bind (run row30328Orientation.signs 32 0xa372a051a1b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a07232a0a37072b5a0b571a5b052a051a1b0b2a072a0a0b5b052a051a8b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram152_run0 : Option (Grid 12) := box30328_14_gram152_run0Rows.map Grid.ofRows
private theorem box30328_14_gram152_run0_eq : (box30328_14_gram151_left.bind (run row30328Orientation.signs 32 0xa372a051a1b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a07232a0a37072b5a0b571a5b052a051a1b0b2a072a0a0b5b052a051a8b5a1b5b2a5b0a5ba75)) = box30328_14_gram152_run0 := by decide +kernel

private def box30328_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram152_run0.bind (run row30328Orientation.signs 3 0xa372a051a1b0))).map Grid.toRows)
private def box30328_14_gram152_run32 : Option (Grid 12) := box30328_14_gram152_run32Rows.map Grid.ofRows
private theorem box30328_14_gram152_run32_eq : (box30328_14_gram152_run0.bind (run row30328Orientation.signs 3 0xa372a051a1b0)) = box30328_14_gram152_run32 := by decide +kernel

private theorem box30328_14_gram152_run : box30328_14_gram151_left.bind (run row30328Orientation.signs 35 0xa372a051a1b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a07232a0a37072b5a0b571a5b052a051a1b0b2a072a0a0b5b052a051a8b5a1b5b2a5b0a5ba75) = box30328_14_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa372a051a1b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a07232a0a37072b5a0b571a5b052a051a1b0b2a072a0a0b5b052a051a8b5a1b5b2a5b0a5ba75 box30328_14_gram152_run0_eq (box30328_14_gram152_run32_eq)

private def box30328_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram152_run32 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram152_left : Option (Grid 12) := box30328_14_gram152_leftRows.map Grid.ofRows
private theorem box30328_14_gram152_left_eq : splitChild? row30328Orientation.signs box30328_14_gram152_run32 0 0 0 5 (148617386513093) false = box30328_14_gram152_left := by decide +kernel

private def box30328_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram152_run32 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram152_right : Option (Grid 12) := box30328_14_gram152_rightRows.map Grid.ofRows
private theorem box30328_14_gram152_right_eq : splitChild? row30328Orientation.signs box30328_14_gram152_run32 0 0 0 5 (148617386513093) true = box30328_14_gram152_right := by decide +kernel

private def box30328_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram152_left.bind (run row30328Orientation.signs 32 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853a672a37261726072a6b0a1b071b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a565b26072b27171b072a0ba70b370b0a5a372b052a051b3a032a02150))).map Grid.toRows)
private def box30328_14_gram153_run0 : Option (Grid 12) := box30328_14_gram153_run0Rows.map Grid.ofRows
private theorem box30328_14_gram153_run0_eq : (box30328_14_gram152_left.bind (run row30328Orientation.signs 32 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853a672a37261726072a6b0a1b071b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a565b26072b27171b072a0ba70b370b0a5a372b052a051b3a032a02150)) = box30328_14_gram153_run0 := by decide +kernel

private def box30328_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram153_run0.bind (run row30328Orientation.signs 32 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853))).map Grid.toRows)
private def box30328_14_gram153_run32 : Option (Grid 12) := box30328_14_gram153_run32Rows.map Grid.ofRows
private theorem box30328_14_gram153_run32_eq : (box30328_14_gram153_run0.bind (run row30328Orientation.signs 32 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853)) = box30328_14_gram153_run32 := by decide +kernel

private def box30328_14_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram153_run32.bind (run row30328Orientation.signs 12 0x6051602161a9918498728732653287b032a0813063b882b6))).map Grid.toRows)
private def box30328_14_gram153_run64 : Option (Grid 12) := box30328_14_gram153_run64Rows.map Grid.ofRows
private theorem box30328_14_gram153_run64_eq : (box30328_14_gram153_run32.bind (run row30328Orientation.signs 12 0x6051602161a9918498728732653287b032a0813063b882b6)) = box30328_14_gram153_run64 := by decide +kernel

private theorem box30328_14_gram153_run : box30328_14_gram152_left.bind (run row30328Orientation.signs 76 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853a672a37261726072a6b0a1b071b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a565b26072b27171b072a0ba70b370b0a5a372b052a051b3a032a02150) = box30328_14_gram153_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853a672a37261726072a6b0a1b071b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a565b26072b27171b072a0ba70b370b0a5a372b052a051b3a032a02150 box30328_14_gram153_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853 box30328_14_gram153_run32_eq (box30328_14_gram153_run64_eq))

def box30328_14_gram153 : Tree 12 := .close 76 0x6051602161a9918498728732653287b032a0813063b882b6865382535382a3728052653263b882b6865363729172653297a032a063b8865390a2a372637232a086ba63b892a6a853a372a6b065b032a0531086ba53b7a853a672a37261726072a6b0a1b071b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a565b26072b27171b072a0ba70b370b0a5a372b052a051b3a032a02150
private theorem box30328_14_gram153_checked : box30328_14_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram153_run (by decide +kernel)

private def box30328_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram152_right.bind (run row30328Orientation.signs 32 0x82738073a8538753531053b7b3703170312065b071b032a0a0b5b0a565b2a672a37263726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052b271a051b3a032a02150))).map Grid.toRows)
private def box30328_14_gram154_run0 : Option (Grid 12) := box30328_14_gram154_run0Rows.map Grid.ofRows
private theorem box30328_14_gram154_run0_eq : (box30328_14_gram152_right.bind (run row30328Orientation.signs 32 0x82738073a8538753531053b7b3703170312065b071b032a0a0b5b0a565b2a672a37263726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052b271a051b3a032a02150)) = box30328_14_gram154_run0 := by decide +kernel

private def box30328_14_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram154_run0.bind (run row30328Orientation.signs 2 0x82738073))).map Grid.toRows)
private def box30328_14_gram154_run32 : Option (Grid 12) := box30328_14_gram154_run32Rows.map Grid.ofRows
private theorem box30328_14_gram154_run32_eq : (box30328_14_gram154_run0.bind (run row30328Orientation.signs 2 0x82738073)) = box30328_14_gram154_run32 := by decide +kernel

private theorem box30328_14_gram154_run : box30328_14_gram152_right.bind (run row30328Orientation.signs 34 0x82738073a8538753531053b7b3703170312065b071b032a0a0b5b0a565b2a672a37263726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052b271a051b3a032a02150) = box30328_14_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x82738073a8538753531053b7b3703170312065b071b032a0a0b5b0a565b2a672a37263726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052b271a051b3a032a02150 box30328_14_gram154_run0_eq (box30328_14_gram154_run32_eq)

private def box30328_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram154_run32 0 0 0 7 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram154_left : Option (Grid 12) := box30328_14_gram154_leftRows.map Grid.ofRows
private theorem box30328_14_gram154_left_eq : splitChild? row30328Orientation.signs box30328_14_gram154_run32 0 0 0 7 (79087867400195) false = box30328_14_gram154_left := by decide +kernel

private def box30328_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram154_run32 0 0 0 7 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram154_right : Option (Grid 12) := box30328_14_gram154_rightRows.map Grid.ofRows
private theorem box30328_14_gram154_right_eq : splitChild? row30328Orientation.signs box30328_14_gram154_run32 0 0 0 7 (79087867400195) true = box30328_14_gram154_right := by decide +kernel

private def box30328_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram154_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873276b071b097a072a032a090a782b68653a2538253b1a290a263705310321063b853b792a6a0b5b0a5867365b2a672a372a1726072b052a2b1b271a051a6b0a1b071b072a0ba70b3706370a2703170))).map Grid.toRows)
private def box30328_14_gram155_run0 : Option (Grid 12) := box30328_14_gram155_run0Rows.map Grid.ofRows
private theorem box30328_14_gram155_run0_eq : (box30328_14_gram154_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873276b071b097a072a032a090a782b68653a2538253b1a290a263705310321063b853b792a6a0b5b0a5867365b2a672a372a1726072b052a2b1b271a051a6b0a1b071b072a0ba70b3706370a2703170)) = box30328_14_gram155_run0 := by decide +kernel

private def box30328_14_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram155_run0.bind (run row30328Orientation.signs 13 0x91849872917281728762873276b071b097a072a032a090a782b6))).map Grid.toRows)
private def box30328_14_gram155_run32 : Option (Grid 12) := box30328_14_gram155_run32Rows.map Grid.ofRows
private theorem box30328_14_gram155_run32_eq : (box30328_14_gram155_run0.bind (run row30328Orientation.signs 13 0x91849872917281728762873276b071b097a072a032a090a782b6)) = box30328_14_gram155_run32 := by decide +kernel

private theorem box30328_14_gram155_run : box30328_14_gram154_left.bind (run row30328Orientation.signs 45 0x91849872917281728762873276b071b097a072a032a090a782b68653a2538253b1a290a263705310321063b853b792a6a0b5b0a5867365b2a672a372a1726072b052a2b1b271a051a6b0a1b071b072a0ba70b3706370a2703170) = box30328_14_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x91849872917281728762873276b071b097a072a032a090a782b68653a2538253b1a290a263705310321063b853b792a6a0b5b0a5867365b2a672a372a1726072b052a2b1b271a051a6b0a1b071b072a0ba70b3706370a2703170 box30328_14_gram155_run0_eq (box30328_14_gram155_run32_eq)

def box30328_14_gram155 : Tree 12 := .close 45 0x91849872917281728762873276b071b097a072a032a090a782b68653a2538253b1a290a263705310321063b853b792a6a0b5b0a5867365b2a672a372a1726072b052a2b1b271a051a6b0a1b071b072a0ba70b3706370a2703170
private theorem box30328_14_gram155_checked : box30328_14_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram155_run (by decide +kernel)

private def box30328_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram154_right.bind (run row30328Orientation.signs 25 0x8073805285708750873082b6807386538052653263b882b687538653825386a05310321063b853b7807386a0b37063703170))).map Grid.toRows)
private def box30328_14_gram156_run0 : Option (Grid 12) := box30328_14_gram156_run0Rows.map Grid.ofRows
private theorem box30328_14_gram156_run0_eq : (box30328_14_gram154_right.bind (run row30328Orientation.signs 25 0x8073805285708750873082b6807386538052653263b882b687538653825386a05310321063b853b7807386a0b37063703170)) = box30328_14_gram156_run0 := by decide +kernel

private theorem box30328_14_gram156_run : box30328_14_gram154_right.bind (run row30328Orientation.signs 25 0x8073805285708750873082b6807386538052653263b882b687538653825386a05310321063b853b7807386a0b37063703170) = box30328_14_gram156_run0 :=
  box30328_14_gram156_run0_eq

def box30328_14_gram156 : Tree 12 := .close 25 0x8073805285708750873082b6807386538052653263b882b687538653825386a05310321063b853b7807386a0b37063703170
private theorem box30328_14_gram156_checked : box30328_14_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram156_run (by decide +kernel)

def box30328_14_gram154 : Tree 12 := .split 34 0x82738073a8538753531053b7b3703170312065b071b032a0a0b5b0a565b2a672a37263726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052b271a051b3a032a02150 0 7 (79087867400195) box30328_14_gram155 box30328_14_gram156
private theorem box30328_14_gram154_checked : box30328_14_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram154_run box30328_14_gram154_left_eq box30328_14_gram154_right_eq box30328_14_gram155_checked box30328_14_gram156_checked

def box30328_14_gram152 : Tree 12 := .split 35 0xa372a051a1b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a07232a0a37072b5a0b571a5b052a051a1b0b2a072a0a0b5b052a051a8b5a1b5b2a5b0a5ba75 0 5 (148617386513093) box30328_14_gram153 box30328_14_gram154
private theorem box30328_14_gram152_checked : box30328_14_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram152_run box30328_14_gram152_left_eq box30328_14_gram152_right_eq box30328_14_gram153_checked box30328_14_gram154_checked

private def box30328_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram151_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072b052b271b071a051a1b071b0b3a072a0a370327072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram157_run0 : Option (Grid 12) := box30328_14_gram157_run0Rows.map Grid.ofRows
private theorem box30328_14_gram157_run0_eq : (box30328_14_gram151_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072b052b271b071a051a1b071b0b3a072a0a370327072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75)) = box30328_14_gram157_run0 := by decide +kernel

private def box30328_14_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram157_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072))).map Grid.toRows)
private def box30328_14_gram157_run32 : Option (Grid 12) := box30328_14_gram157_run32Rows.map Grid.ofRows
private theorem box30328_14_gram157_run32_eq : (box30328_14_gram157_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072)) = box30328_14_gram157_run32 := by decide +kernel

private def box30328_14_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram157_run32.bind (run row30328Orientation.signs 14 0x9184987291728172873282b6865397a2531063b831b792a686738273))).map Grid.toRows)
private def box30328_14_gram157_run64 : Option (Grid 12) := box30328_14_gram157_run64Rows.map Grid.ofRows
private theorem box30328_14_gram157_run64_eq : (box30328_14_gram157_run32.bind (run row30328Orientation.signs 14 0x9184987291728172873282b6865397a2531063b831b792a686738273)) = box30328_14_gram157_run64 := by decide +kernel

private theorem box30328_14_gram157_run : box30328_14_gram151_right.bind (run row30328Orientation.signs 78 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072b052b271b071a051a1b071b0b3a072a0a370327072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75) = box30328_14_gram157_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072b052b271b071a051a1b071b0b3a072a0a370327072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75 box30328_14_gram157_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072 box30328_14_gram157_run32_eq (box30328_14_gram157_run64_eq))

def box30328_14_gram157 : Tree 12 := .close 78 0x9184987291728172873282b6865397a2531063b831b792a686738273a6726372a6b065b072a032a0ba70a270b17053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0b1703170b31031b7a372a0726072b052b271b071a051a1b071b0b3a072a0a370327072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75
private theorem box30328_14_gram157_checked : box30328_14_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram157_run (by decide +kernel)

def box30328_14_gram151 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram152 box30328_14_gram157
private theorem box30328_14_gram151_checked : box30328_14_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram151_run box30328_14_gram151_left_eq box30328_14_gram151_right_eq box30328_14_gram152_checked box30328_14_gram157_checked

private theorem box30328_14_gram158_run : box30328_14_gram150_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram150_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram150_right

private def box30328_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_right 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram158_left : Option (Grid 12) := box30328_14_gram158_leftRows.map Grid.ofRows
private theorem box30328_14_gram158_left_eq : splitChild? row30328Orientation.signs box30328_14_gram150_right 0 0 5 7 (-184730199710416) false = box30328_14_gram158_left := by decide +kernel

private def box30328_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram150_right 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram158_right : Option (Grid 12) := box30328_14_gram158_rightRows.map Grid.ofRows
private theorem box30328_14_gram158_right_eq : splitChild? row30328Orientation.signs box30328_14_gram150_right 0 0 5 7 (-184730199710416) true = box30328_14_gram158_right := by decide +kernel

private def box30328_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram158_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a370a051a1b0a0b5b0a5b052b2a5ba75))).map Grid.toRows)
private def box30328_14_gram159_run0 : Option (Grid 12) := box30328_14_gram159_run0Rows.map Grid.ofRows
private theorem box30328_14_gram159_run0_eq : (box30328_14_gram158_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a370a051a1b0a0b5b0a5b052b2a5ba75)) = box30328_14_gram159_run0 := by decide +kernel

private theorem box30328_14_gram159_run : box30328_14_gram158_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a370a051a1b0a0b5b0a5b052b2a5ba75) = box30328_14_gram159_run0 :=
  box30328_14_gram159_run0_eq

private def box30328_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram159_run0 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram159_left : Option (Grid 12) := box30328_14_gram159_leftRows.map Grid.ofRows
private theorem box30328_14_gram159_left_eq : splitChild? row30328Orientation.signs box30328_14_gram159_run0 0 0 0 5 (148617386513093) false = box30328_14_gram159_left := by decide +kernel

private def box30328_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram159_run0 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram159_right : Option (Grid 12) := box30328_14_gram159_rightRows.map Grid.ofRows
private theorem box30328_14_gram159_right_eq : splitChild? row30328Orientation.signs box30328_14_gram159_run0 0 0 0 5 (148617386513093) true = box30328_14_gram159_right := by decide +kernel

private def box30328_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram159_left.bind (run row30328Orientation.signs 21 0x32a0a37232a0a37232a0a372605265b032a0a372605272b571a5b2a032a0a0b5b0a5b052a051b3a02150))).map Grid.toRows)
private def box30328_14_gram160_run0 : Option (Grid 12) := box30328_14_gram160_run0Rows.map Grid.ofRows
private theorem box30328_14_gram160_run0_eq : (box30328_14_gram159_left.bind (run row30328Orientation.signs 21 0x32a0a37232a0a37232a0a372605265b032a0a372605272b571a5b2a032a0a0b5b0a5b052a051b3a02150)) = box30328_14_gram160_run0 := by decide +kernel

private theorem box30328_14_gram160_run : box30328_14_gram159_left.bind (run row30328Orientation.signs 21 0x32a0a37232a0a37232a0a372605265b032a0a372605272b571a5b2a032a0a0b5b0a5b052a051b3a02150) = box30328_14_gram160_run0 :=
  box30328_14_gram160_run0_eq

private def box30328_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram160_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram160_left : Option (Grid 12) := box30328_14_gram160_leftRows.map Grid.ofRows
private theorem box30328_14_gram160_left_eq : splitChild? row30328Orientation.signs box30328_14_gram160_run0 0 0 0 7 (102264373771161) false = box30328_14_gram160_left := by decide +kernel

private def box30328_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram160_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram160_right : Option (Grid 12) := box30328_14_gram160_rightRows.map Grid.ofRows
private theorem box30328_14_gram160_right_eq : splitChild? row30328Orientation.signs box30328_14_gram160_run0 0 0 0 7 (102264373771161) true = box30328_14_gram160_right := by decide +kernel

private def box30328_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram160_left.bind (run row30328Orientation.signs 21 0x63b886a082308073a8538753a372315053103210a8b753b787b38753a67272a0b3705370317071503120))).map Grid.toRows)
private def box30328_14_gram161_run0 : Option (Grid 12) := box30328_14_gram161_run0Rows.map Grid.ofRows
private theorem box30328_14_gram161_run0_eq : (box30328_14_gram160_left.bind (run row30328Orientation.signs 21 0x63b886a082308073a8538753a372315053103210a8b753b787b38753a67272a0b3705370317071503120)) = box30328_14_gram161_run0 := by decide +kernel

private theorem box30328_14_gram161_run : box30328_14_gram160_left.bind (run row30328Orientation.signs 21 0x63b886a082308073a8538753a372315053103210a8b753b787b38753a67272a0b3705370317071503120) = box30328_14_gram161_run0 :=
  box30328_14_gram161_run0_eq

private def box30328_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram161_run0 0 0 5 7 (-195644426075463) false).map Grid.toRows)
private def box30328_14_gram161_left : Option (Grid 12) := box30328_14_gram161_leftRows.map Grid.ofRows
private theorem box30328_14_gram161_left_eq : splitChild? row30328Orientation.signs box30328_14_gram161_run0 0 0 5 7 (-195644426075463) false = box30328_14_gram161_left := by decide +kernel

private def box30328_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram161_run0 0 0 5 7 (-195644426075463) true).map Grid.toRows)
private def box30328_14_gram161_right : Option (Grid 12) := box30328_14_gram161_rightRows.map Grid.ofRows
private theorem box30328_14_gram161_right_eq : splitChild? row30328Orientation.signs box30328_14_gram161_run0 0 0 5 7 (-195644426075463) true = box30328_14_gram161_right := by decide +kernel

private def box30328_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram161_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram162_run0 : Option (Grid 12) := box30328_14_gram162_run0Rows.map Grid.ofRows
private theorem box30328_14_gram162_run0_eq : (box30328_14_gram161_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram162_run0 := by decide +kernel

private theorem box30328_14_gram162_run : box30328_14_gram161_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram162_run0 :=
  box30328_14_gram162_run0_eq

def box30328_14_gram162 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram162_checked : box30328_14_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram162_run (by decide +kernel)

private def box30328_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram161_right.bind (run row30328Orientation.signs 32 0x307676b5638565836073538263726052853265325310321063b882b66583865365b2637286a0b2a032a0a370317053b772b5a0b571a5b0a5ba758073a8538753a25382535370))).map Grid.toRows)
private def box30328_14_gram163_run0 : Option (Grid 12) := box30328_14_gram163_run0Rows.map Grid.ofRows
private theorem box30328_14_gram163_run0_eq : (box30328_14_gram161_right.bind (run row30328Orientation.signs 32 0x307676b5638565836073538263726052853265325310321063b882b66583865365b2637286a0b2a032a0a370317053b772b5a0b571a5b0a5ba758073a8538753a25382535370)) = box30328_14_gram163_run0 := by decide +kernel

private def box30328_14_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram163_run0.bind (run row30328Orientation.signs 3 0x307676b56385))).map Grid.toRows)
private def box30328_14_gram163_run32 : Option (Grid 12) := box30328_14_gram163_run32Rows.map Grid.ofRows
private theorem box30328_14_gram163_run32_eq : (box30328_14_gram163_run0.bind (run row30328Orientation.signs 3 0x307676b56385)) = box30328_14_gram163_run32 := by decide +kernel

private theorem box30328_14_gram163_run : box30328_14_gram161_right.bind (run row30328Orientation.signs 35 0x307676b5638565836073538263726052853265325310321063b882b66583865365b2637286a0b2a032a0a370317053b772b5a0b571a5b0a5ba758073a8538753a25382535370) = box30328_14_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x307676b5638565836073538263726052853265325310321063b882b66583865365b2637286a0b2a032a0a370317053b772b5a0b571a5b0a5ba758073a8538753a25382535370 box30328_14_gram163_run0_eq (box30328_14_gram163_run32_eq)

def box30328_14_gram163 : Tree 12 := .close 35 0x307676b5638565836073538263726052853265325310321063b882b66583865365b2637286a0b2a032a0a370317053b772b5a0b571a5b0a5ba758073a8538753a25382535370
private theorem box30328_14_gram163_checked : box30328_14_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram163_run (by decide +kernel)

def box30328_14_gram161 : Tree 12 := .split 21 0x63b886a082308073a8538753a372315053103210a8b753b787b38753a67272a0b3705370317071503120 5 7 (-195644426075463) box30328_14_gram162 box30328_14_gram163
private theorem box30328_14_gram161_checked : box30328_14_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram161_run box30328_14_gram161_left_eq box30328_14_gram161_right_eq box30328_14_gram162_checked box30328_14_gram163_checked

private def box30328_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram160_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram164_run0 : Option (Grid 12) := box30328_14_gram164_run0Rows.map Grid.ofRows
private theorem box30328_14_gram164_run0_eq : (box30328_14_gram160_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram164_run0 := by decide +kernel

private theorem box30328_14_gram164_run : box30328_14_gram160_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram164_run0 :=
  box30328_14_gram164_run0_eq

def box30328_14_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram164_checked : box30328_14_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram164_run (by decide +kernel)

def box30328_14_gram160 : Tree 12 := .split 21 0x32a0a37232a0a37232a0a372605265b032a0a372605272b571a5b2a032a0a0b5b0a5b052a051b3a02150 0 7 (102264373771161) box30328_14_gram161 box30328_14_gram164
private theorem box30328_14_gram160_checked : box30328_14_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram160_run box30328_14_gram160_left_eq box30328_14_gram160_right_eq box30328_14_gram161_checked box30328_14_gram164_checked

private def box30328_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram159_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram165_run0 : Option (Grid 12) := box30328_14_gram165_run0Rows.map Grid.ofRows
private theorem box30328_14_gram165_run0_eq : (box30328_14_gram159_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram165_run0 := by decide +kernel

private theorem box30328_14_gram165_run : box30328_14_gram159_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram165_run0 :=
  box30328_14_gram165_run0_eq

def box30328_14_gram165 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram165_checked : box30328_14_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram165_run (by decide +kernel)

def box30328_14_gram159 : Tree 12 := .split 11 0xa0b5b052b2a0a370a051a1b0a0b5b0a5b052b2a5ba75 0 5 (148617386513093) box30328_14_gram160 box30328_14_gram165
private theorem box30328_14_gram159_checked : box30328_14_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram159_run box30328_14_gram159_left_eq box30328_14_gram159_right_eq box30328_14_gram160_checked box30328_14_gram165_checked

private def box30328_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram158_right.bind (run row30328Orientation.signs 32 0xa372a051a1b032a0a37272a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram166_run0 : Option (Grid 12) := box30328_14_gram166_run0Rows.map Grid.ofRows
private theorem box30328_14_gram166_run0_eq : (box30328_14_gram158_right.bind (run row30328Orientation.signs 32 0xa372a051a1b032a0a37272a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_14_gram166_run0 := by decide +kernel

private def box30328_14_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram166_run0.bind (run row30328Orientation.signs 7 0xa372a051a1b032a0a37272a032a0))).map Grid.toRows)
private def box30328_14_gram166_run32 : Option (Grid 12) := box30328_14_gram166_run32Rows.map Grid.ofRows
private theorem box30328_14_gram166_run32_eq : (box30328_14_gram166_run0.bind (run row30328Orientation.signs 7 0xa372a051a1b032a0a37272a032a0)) = box30328_14_gram166_run32 := by decide +kernel

private theorem box30328_14_gram166_run : box30328_14_gram158_right.bind (run row30328Orientation.signs 39 0xa372a051a1b032a0a37272a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_14_gram166_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa372a051a1b032a0a37272a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_14_gram166_run0_eq (box30328_14_gram166_run32_eq)

private def box30328_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram166_run32 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram166_left : Option (Grid 12) := box30328_14_gram166_leftRows.map Grid.ofRows
private theorem box30328_14_gram166_left_eq : splitChild? row30328Orientation.signs box30328_14_gram166_run32 0 0 0 5 (148617386513093) false = box30328_14_gram166_left := by decide +kernel

private def box30328_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram166_run32 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram166_right : Option (Grid 12) := box30328_14_gram166_rightRows.map Grid.ofRows
private theorem box30328_14_gram166_right_eq : splitChild? row30328Orientation.signs box30328_14_gram166_run32 0 0 0 5 (148617386513093) true = box30328_14_gram166_right := by decide +kernel

private def box30328_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram166_left.bind (run row30328Orientation.signs 14 0x8753531053b73170b073317271b0b3a072a032a03120b052a0512150))).map Grid.toRows)
private def box30328_14_gram167_run0 : Option (Grid 12) := box30328_14_gram167_run0Rows.map Grid.ofRows
private theorem box30328_14_gram167_run0_eq : (box30328_14_gram166_left.bind (run row30328Orientation.signs 14 0x8753531053b73170b073317271b0b3a072a032a03120b052a0512150)) = box30328_14_gram167_run0 := by decide +kernel

private theorem box30328_14_gram167_run : box30328_14_gram166_left.bind (run row30328Orientation.signs 14 0x8753531053b73170b073317271b0b3a072a032a03120b052a0512150) = box30328_14_gram167_run0 :=
  box30328_14_gram167_run0_eq

private def box30328_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram167_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram167_left : Option (Grid 12) := box30328_14_gram167_leftRows.map Grid.ofRows
private theorem box30328_14_gram167_left_eq : splitChild? row30328Orientation.signs box30328_14_gram167_run0 0 0 0 7 (102264373771161) false = box30328_14_gram167_left := by decide +kernel

private def box30328_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram167_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram167_right : Option (Grid 12) := box30328_14_gram167_rightRows.map Grid.ofRows
private theorem box30328_14_gram167_right_eq : splitChild? row30328Orientation.signs box30328_14_gram167_run0 0 0 0 7 (102264373771161) true = box30328_14_gram167_right := by decide +kernel

private def box30328_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram167_left.bind (run row30328Orientation.signs 32 0x765363825382856286526352653232a063b882b665838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07265a072a0b3705310321053b787b3a0726072b07171b072a0b3703170))).map Grid.toRows)
private def box30328_14_gram168_run0 : Option (Grid 12) := box30328_14_gram168_run0Rows.map Grid.ofRows
private theorem box30328_14_gram168_run0_eq : (box30328_14_gram167_left.bind (run row30328Orientation.signs 32 0x765363825382856286526352653232a063b882b665838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07265a072a0b3705310321053b787b3a0726072b07171b072a0b3703170)) = box30328_14_gram168_run0 := by decide +kernel

private def box30328_14_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram168_run0.bind (run row30328Orientation.signs 11 0x765363825382856286526352653232a063b882b66583))).map Grid.toRows)
private def box30328_14_gram168_run32 : Option (Grid 12) := box30328_14_gram168_run32Rows.map Grid.ofRows
private theorem box30328_14_gram168_run32_eq : (box30328_14_gram168_run0.bind (run row30328Orientation.signs 11 0x765363825382856286526352653232a063b882b66583)) = box30328_14_gram168_run32 := by decide +kernel

private theorem box30328_14_gram168_run : box30328_14_gram167_left.bind (run row30328Orientation.signs 43 0x765363825382856286526352653232a063b882b665838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07265a072a0b3705310321053b787b3a0726072b07171b072a0b3703170) = box30328_14_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x765363825382856286526352653232a063b882b665838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07265a072a0b3705310321053b787b3a0726072b07171b072a0b3703170 box30328_14_gram168_run0_eq (box30328_14_gram168_run32_eq)

def box30328_14_gram168 : Tree 12 := .close 43 0x765363825382856286526352653232a063b882b665838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07265a072a0b3705310321053b787b3a0726072b07171b072a0b3703170
private theorem box30328_14_gram168_checked : box30328_14_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram168_run (by decide +kernel)

private def box30328_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram167_right.bind (run row30328Orientation.signs 32 0x652060b865838073867263728762805272a063b882b665b086a08073a8538753a2538253a672a8b753b78753a372b370823053103210b0738073607231707230))).map Grid.toRows)
private def box30328_14_gram169_run0 : Option (Grid 12) := box30328_14_gram169_run0Rows.map Grid.ofRows
private theorem box30328_14_gram169_run0_eq : (box30328_14_gram167_right.bind (run row30328Orientation.signs 32 0x652060b865838073867263728762805272a063b882b665b086a08073a8538753a2538253a672a8b753b78753a372b370823053103210b0738073607231707230)) = box30328_14_gram169_run0 := by decide +kernel

private theorem box30328_14_gram169_run : box30328_14_gram167_right.bind (run row30328Orientation.signs 32 0x652060b865838073867263728762805272a063b882b665b086a08073a8538753a2538253a672a8b753b78753a372b370823053103210b0738073607231707230) = box30328_14_gram169_run0 :=
  box30328_14_gram169_run0_eq

def box30328_14_gram169 : Tree 12 := .close 32 0x652060b865838073867263728762805272a063b882b665b086a08073a8538753a2538253a672a8b753b78753a372b370823053103210b0738073607231707230
private theorem box30328_14_gram169_checked : box30328_14_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram169_run (by decide +kernel)

def box30328_14_gram167 : Tree 12 := .split 14 0x8753531053b73170b073317271b0b3a072a032a03120b052a0512150 0 7 (102264373771161) box30328_14_gram168 box30328_14_gram169
private theorem box30328_14_gram167_checked : box30328_14_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram167_run box30328_14_gram167_left_eq box30328_14_gram167_right_eq box30328_14_gram168_checked box30328_14_gram169_checked

private def box30328_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram166_right.bind (run row30328Orientation.signs 32 0xa8b780738753531053b7b3703170b0a53172b052a051a1b071b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b3a02150))).map Grid.toRows)
private def box30328_14_gram170_run0 : Option (Grid 12) := box30328_14_gram170_run0Rows.map Grid.ofRows
private theorem box30328_14_gram170_run0_eq : (box30328_14_gram166_right.bind (run row30328Orientation.signs 32 0xa8b780738753531053b7b3703170b0a53172b052a051a1b071b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b3a02150)) = box30328_14_gram170_run0 := by decide +kernel

private def box30328_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram170_run0.bind (run row30328Orientation.signs 6 0xa8b780738753531053b7b370))).map Grid.toRows)
private def box30328_14_gram170_run32 : Option (Grid 12) := box30328_14_gram170_run32Rows.map Grid.ofRows
private theorem box30328_14_gram170_run32_eq : (box30328_14_gram170_run0.bind (run row30328Orientation.signs 6 0xa8b780738753531053b7b370)) = box30328_14_gram170_run32 := by decide +kernel

private theorem box30328_14_gram170_run : box30328_14_gram166_right.bind (run row30328Orientation.signs 38 0xa8b780738753531053b7b3703170b0a53172b052a051a1b071b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b3a02150) = box30328_14_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa8b780738753531053b7b3703170b0a53172b052a051a1b071b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b3a02150 box30328_14_gram170_run0_eq (box30328_14_gram170_run32_eq)

private def box30328_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram170_run32 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram170_left : Option (Grid 12) := box30328_14_gram170_leftRows.map Grid.ofRows
private theorem box30328_14_gram170_left_eq : splitChild? row30328Orientation.signs box30328_14_gram170_run32 0 0 0 7 (102264373771161) false = box30328_14_gram170_left := by decide +kernel

private def box30328_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram170_run32 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram170_right : Option (Grid 12) := box30328_14_gram170_rightRows.map Grid.ofRows
private theorem box30328_14_gram170_right_eq : splitChild? row30328Orientation.signs box30328_14_gram170_run32 0 0 0 7 (102264373771161) true = box30328_14_gram170_right := by decide +kernel

private def box30328_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram170_left.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865387626532657165b072a0637063b882b6a253825386a082305310321053b731b7a853a672a3726172607271b072a0b3703170))).map Grid.toRows)
private def box30328_14_gram171_run0 : Option (Grid 12) := box30328_14_gram171_run0Rows.map Grid.ofRows
private theorem box30328_14_gram171_run0_eq : (box30328_14_gram170_left.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865387626532657165b072a0637063b882b6a253825386a082305310321053b731b7a853a672a3726172607271b072a0b3703170)) = box30328_14_gram171_run0 := by decide +kernel

private theorem box30328_14_gram171_run : box30328_14_gram170_left.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865387626532657165b072a0637063b882b6a253825386a082305310321053b731b7a853a672a3726172607271b072a0b3703170) = box30328_14_gram171_run0 :=
  box30328_14_gram171_run0_eq

def box30328_14_gram171 : Tree 12 := .close 31 0x60b880b6608565838073865387626532657165b072a0637063b882b6a253825386a082305310321053b731b7a853a672a3726172607271b072a0b3703170
private theorem box30328_14_gram171_checked : box30328_14_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram171_run (by decide +kernel)

private def box30328_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram170_right.bind (run row30328Orientation.signs 22 0x805282b686738073876263b882b6825386a0637082305310321053b78073a853a672a3726072b37031707230))).map Grid.toRows)
private def box30328_14_gram172_run0 : Option (Grid 12) := box30328_14_gram172_run0Rows.map Grid.ofRows
private theorem box30328_14_gram172_run0_eq : (box30328_14_gram170_right.bind (run row30328Orientation.signs 22 0x805282b686738073876263b882b6825386a0637082305310321053b78073a853a672a3726072b37031707230)) = box30328_14_gram172_run0 := by decide +kernel

private theorem box30328_14_gram172_run : box30328_14_gram170_right.bind (run row30328Orientation.signs 22 0x805282b686738073876263b882b6825386a0637082305310321053b78073a853a672a3726072b37031707230) = box30328_14_gram172_run0 :=
  box30328_14_gram172_run0_eq

def box30328_14_gram172 : Tree 12 := .close 22 0x805282b686738073876263b882b6825386a0637082305310321053b78073a853a672a3726072b37031707230
private theorem box30328_14_gram172_checked : box30328_14_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram172_run (by decide +kernel)

def box30328_14_gram170 : Tree 12 := .split 38 0xa8b780738753531053b7b3703170b0a53172b052a051a1b071b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b3a02150 0 7 (102264373771161) box30328_14_gram171 box30328_14_gram172
private theorem box30328_14_gram170_checked : box30328_14_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram170_run box30328_14_gram170_left_eq box30328_14_gram170_right_eq box30328_14_gram171_checked box30328_14_gram172_checked

def box30328_14_gram166 : Tree 12 := .split 39 0xa372a051a1b032a0a37272a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (148617386513093) box30328_14_gram167 box30328_14_gram170
private theorem box30328_14_gram166_checked : box30328_14_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram166_run box30328_14_gram166_left_eq box30328_14_gram166_right_eq box30328_14_gram167_checked box30328_14_gram170_checked

def box30328_14_gram158 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram159 box30328_14_gram166
private theorem box30328_14_gram158_checked : box30328_14_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram158_run box30328_14_gram158_left_eq box30328_14_gram158_right_eq box30328_14_gram159_checked box30328_14_gram166_checked

def box30328_14_gram150 : Tree 12 := .split 2 0xa0512150 0 7 (90676120585678) box30328_14_gram151 box30328_14_gram158
theorem box30328_14_gram150_checked : box30328_14_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram150_run box30328_14_gram150_left_eq box30328_14_gram150_right_eq box30328_14_gram151_checked box30328_14_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
