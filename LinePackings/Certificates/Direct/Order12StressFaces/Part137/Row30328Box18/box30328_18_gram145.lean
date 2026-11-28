module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram131_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_18_gram145_run0 : Option (Grid 12) := box30328_18_gram145_run0Rows.map Grid.ofRows
private theorem box30328_18_gram145_run0_eq : (box30328_18_gram131_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_18_gram145_run0 := by decide +kernel

private theorem box30328_18_gram145_run : box30328_18_gram131_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_18_gram145_run0 :=
  box30328_18_gram145_run0_eq

private def box30328_18_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram145_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram145_left : Option (Grid 12) := box30328_18_gram145_leftRows.map Grid.ofRows
private theorem box30328_18_gram145_left_eq : splitChild? row30328Orientation.signs box30328_18_gram145_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram145_left := by decide +kernel

private def box30328_18_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram145_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram145_right : Option (Grid 12) := box30328_18_gram145_rightRows.map Grid.ofRows
private theorem box30328_18_gram145_right_eq : splitChild? row30328Orientation.signs box30328_18_gram145_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram145_right := by decide +kernel

private def box30328_18_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram145_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram146_run0 : Option (Grid 12) := box30328_18_gram146_run0Rows.map Grid.ofRows
private theorem box30328_18_gram146_run0_eq : (box30328_18_gram145_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75)) = box30328_18_gram146_run0 := by decide +kernel

private theorem box30328_18_gram146_run : box30328_18_gram145_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75) = box30328_18_gram146_run0 :=
  box30328_18_gram146_run0_eq

private def box30328_18_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram146_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram146_left : Option (Grid 12) := box30328_18_gram146_leftRows.map Grid.ofRows
private theorem box30328_18_gram146_left_eq : splitChild? row30328Orientation.signs box30328_18_gram146_run0 0 0 0 7 (103808708221115) false = box30328_18_gram146_left := by decide +kernel

private def box30328_18_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram146_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram146_right : Option (Grid 12) := box30328_18_gram146_rightRows.map Grid.ofRows
private theorem box30328_18_gram146_right_eq : splitChild? row30328Orientation.signs box30328_18_gram146_run0 0 0 0 7 (103808708221115) true = box30328_18_gram146_right := by decide +kernel

private def box30328_18_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram146_left.bind (run row30328Orientation.signs 23 0x43b8b073b370b073a1b0b3a0a37071a5b073a072b052a051a1b0b3a0b2a072a0b073a072b3a072a0a370a07272a0))).map Grid.toRows)
private def box30328_18_gram147_run0 : Option (Grid 12) := box30328_18_gram147_run0Rows.map Grid.ofRows
private theorem box30328_18_gram147_run0_eq : (box30328_18_gram146_left.bind (run row30328Orientation.signs 23 0x43b8b073b370b073a1b0b3a0a37071a5b073a072b052a051a1b0b3a0b2a072a0b073a072b3a072a0a370a07272a0)) = box30328_18_gram147_run0 := by decide +kernel

private theorem box30328_18_gram147_run : box30328_18_gram146_left.bind (run row30328Orientation.signs 23 0x43b8b073b370b073a1b0b3a0a37071a5b073a072b052a051a1b0b3a0b2a072a0b073a072b3a072a0a370a07272a0) = box30328_18_gram147_run0 :=
  box30328_18_gram147_run0_eq

private def box30328_18_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram147_run0 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram147_left : Option (Grid 12) := box30328_18_gram147_leftRows.map Grid.ofRows
private theorem box30328_18_gram147_left_eq : splitChild? row30328Orientation.signs box30328_18_gram147_run0 0 0 0 5 (126806222895172) false = box30328_18_gram147_left := by decide +kernel

private def box30328_18_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram147_run0 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram147_right : Option (Grid 12) := box30328_18_gram147_rightRows.map Grid.ofRows
private theorem box30328_18_gram147_right_eq : splitChild? row30328Orientation.signs box30328_18_gram147_run0 0 0 0 5 (126806222895172) true = box30328_18_gram147_right := by decide +kernel

private def box30328_18_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram147_left.bind (run row30328Orientation.signs 8 0x607271b0b3703120b052a051b2502150))).map Grid.toRows)
private def box30328_18_gram148_run0 : Option (Grid 12) := box30328_18_gram148_run0Rows.map Grid.ofRows
private theorem box30328_18_gram148_run0_eq : (box30328_18_gram147_left.bind (run row30328Orientation.signs 8 0x607271b0b3703120b052a051b2502150)) = box30328_18_gram148_run0 := by decide +kernel

private theorem box30328_18_gram148_run : box30328_18_gram147_left.bind (run row30328Orientation.signs 8 0x607271b0b3703120b052a051b2502150) = box30328_18_gram148_run0 :=
  box30328_18_gram148_run0_eq

private def box30328_18_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram148_run0 0 0 5 7 (-196610487573508) false).map Grid.toRows)
private def box30328_18_gram148_left : Option (Grid 12) := box30328_18_gram148_leftRows.map Grid.ofRows
private theorem box30328_18_gram148_left_eq : splitChild? row30328Orientation.signs box30328_18_gram148_run0 0 0 5 7 (-196610487573508) false = box30328_18_gram148_left := by decide +kernel

private def box30328_18_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram148_run0 0 0 5 7 (-196610487573508) true).map Grid.toRows)
private def box30328_18_gram148_right : Option (Grid 12) := box30328_18_gram148_rightRows.map Grid.ofRows
private theorem box30328_18_gram148_right_eq : splitChild? row30328Orientation.signs box30328_18_gram148_run0 0 0 5 7 (-196610487573508) true = box30328_18_gram148_right := by decide +kernel

private def box30328_18_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram148_left.bind (run row30328Orientation.signs 32 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6865363b892a6a2538253a37263724231a6b065b082304210321086ba8073a853875365a2a672a37260724031a6b03170321053b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_18_gram149_run0 : Option (Grid 12) := box30328_18_gram149_run0Rows.map Grid.ofRows
private theorem box30328_18_gram149_run0_eq : (box30328_18_gram148_left.bind (run row30328Orientation.signs 32 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6865363b892a6a2538253a37263724231a6b065b082304210321086ba8073a853875365a2a672a37260724031a6b03170321053b731b7a8b572b5a0b571a5ba75)) = box30328_18_gram149_run0 := by decide +kernel

private def box30328_18_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram149_run0.bind (run row30328Orientation.signs 28 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6))).map Grid.toRows)
private def box30328_18_gram149_run32 : Option (Grid 12) := box30328_18_gram149_run32Rows.map Grid.ofRows
private theorem box30328_18_gram149_run32_eq : (box30328_18_gram149_run0.bind (run row30328Orientation.signs 28 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6)) = box30328_18_gram149_run32 := by decide +kernel

private theorem box30328_18_gram149_run : box30328_18_gram148_left.bind (run row30328Orientation.signs 60 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6865363b892a6a2538253a37263724231a6b065b082304210321086ba8073a853875365a2a672a37260724031a6b03170321053b731b7a8b572b5a0b571a5ba75) = box30328_18_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6865363b892a6a2538253a37263724231a6b065b082304210321086ba8073a853875365a2a672a37260724031a6b03170321053b731b7a8b572b5a0b571a5ba75 box30328_18_gram149_run0_eq (box30328_18_gram149_run32_eq)

def box30328_18_gram149 : Tree 12 := .close 60 0xa296928442a3a2538253538243829872a3728732a632a4324271748063b892a6827674838073726397a28672876280528732a63263b882b6865363b892a6a2538253a37263724231a6b065b082304210321086ba8073a853875365a2a672a37260724031a6b03170321053b731b7a8b572b5a0b571a5ba75
private theorem box30328_18_gram149_checked : box30328_18_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram149_run (by decide +kernel)

private def box30328_18_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram148_right.bind (run row30328Orientation.signs 32 0x70636382865263526052853263b882b665838653825363a26372a6b065b086a065a072a08230532032108073a8538753a253a372a0726072a6b031707210321053b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_18_gram150_run0 : Option (Grid 12) := box30328_18_gram150_run0Rows.map Grid.ofRows
private theorem box30328_18_gram150_run0_eq : (box30328_18_gram148_right.bind (run row30328Orientation.signs 32 0x70636382865263526052853263b882b665838653825363a26372a6b065b086a065a072a08230532032108073a8538753a253a372a0726072a6b031707210321053b731b7a8b572b5a0b571a5ba75)) = box30328_18_gram150_run0 := by decide +kernel

private def box30328_18_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram150_run0.bind (run row30328Orientation.signs 7 0x70636382865263526052853263b8))).map Grid.toRows)
private def box30328_18_gram150_run32 : Option (Grid 12) := box30328_18_gram150_run32Rows.map Grid.ofRows
private theorem box30328_18_gram150_run32_eq : (box30328_18_gram150_run0.bind (run row30328Orientation.signs 7 0x70636382865263526052853263b8)) = box30328_18_gram150_run32 := by decide +kernel

private theorem box30328_18_gram150_run : box30328_18_gram148_right.bind (run row30328Orientation.signs 39 0x70636382865263526052853263b882b665838653825363a26372a6b065b086a065a072a08230532032108073a8538753a253a372a0726072a6b031707210321053b731b7a8b572b5a0b571a5ba75) = box30328_18_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x70636382865263526052853263b882b665838653825363a26372a6b065b086a065a072a08230532032108073a8538753a253a372a0726072a6b031707210321053b731b7a8b572b5a0b571a5ba75 box30328_18_gram150_run0_eq (box30328_18_gram150_run32_eq)

def box30328_18_gram150 : Tree 12 := .close 39 0x70636382865263526052853263b882b665838653825363a26372a6b065b086a065a072a08230532032108073a8538753a253a372a0726072a6b031707210321053b731b7a8b572b5a0b571a5ba75
private theorem box30328_18_gram150_checked : box30328_18_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram150_run (by decide +kernel)

def box30328_18_gram148 : Tree 12 := .split 8 0x607271b0b3703120b052a051b2502150 5 7 (-196610487573508) box30328_18_gram149 box30328_18_gram150
private theorem box30328_18_gram148_checked : box30328_18_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram147_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram148_run box30328_18_gram148_left_eq box30328_18_gram148_right_eq box30328_18_gram149_checked box30328_18_gram150_checked

private def box30328_18_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram147_right.bind (run row30328Orientation.signs 9 0x6072a1b0b3703120a0b5b052a051b2502150))).map Grid.toRows)
private def box30328_18_gram151_run0 : Option (Grid 12) := box30328_18_gram151_run0Rows.map Grid.ofRows
private theorem box30328_18_gram151_run0_eq : (box30328_18_gram147_right.bind (run row30328Orientation.signs 9 0x6072a1b0b3703120a0b5b052a051b2502150)) = box30328_18_gram151_run0 := by decide +kernel

private theorem box30328_18_gram151_run : box30328_18_gram147_right.bind (run row30328Orientation.signs 9 0x6072a1b0b3703120a0b5b052a051b2502150) = box30328_18_gram151_run0 :=
  box30328_18_gram151_run0_eq

private def box30328_18_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram151_run0 0 0 5 7 (-196610487573508) false).map Grid.toRows)
private def box30328_18_gram151_left : Option (Grid 12) := box30328_18_gram151_leftRows.map Grid.ofRows
private theorem box30328_18_gram151_left_eq : splitChild? row30328Orientation.signs box30328_18_gram151_run0 0 0 5 7 (-196610487573508) false = box30328_18_gram151_left := by decide +kernel

private def box30328_18_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram151_run0 0 0 5 7 (-196610487573508) true).map Grid.toRows)
private def box30328_18_gram151_right : Option (Grid 12) := box30328_18_gram151_rightRows.map Grid.ofRows
private theorem box30328_18_gram151_right_eq : splitChild? row30328Orientation.signs box30328_18_gram151_run0 0 0 5 7 (-196610487573508) true = box30328_18_gram151_right := by decide +kernel

private def box30328_18_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram151_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram152_run0 : Option (Grid 12) := box30328_18_gram152_run0Rows.map Grid.ofRows
private theorem box30328_18_gram152_run0_eq : (box30328_18_gram151_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram152_run0 := by decide +kernel

private theorem box30328_18_gram152_run : box30328_18_gram151_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram152_run0 :=
  box30328_18_gram152_run0_eq

def box30328_18_gram152 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram152_checked : box30328_18_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram152_run (by decide +kernel)

private def box30328_18_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram151_right.bind (run row30328Orientation.signs 32 0x80b6807360738762605263b865838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram153_run0 : Option (Grid 12) := box30328_18_gram153_run0Rows.map Grid.ofRows
private theorem box30328_18_gram153_run0_eq : (box30328_18_gram151_right.bind (run row30328Orientation.signs 32 0x80b6807360738762605263b865838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_18_gram153_run0 := by decide +kernel

private def box30328_18_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram153_run0.bind (run row30328Orientation.signs 4 0x80b6807360738762))).map Grid.toRows)
private def box30328_18_gram153_run32 : Option (Grid 12) := box30328_18_gram153_run32Rows.map Grid.ofRows
private theorem box30328_18_gram153_run32_eq : (box30328_18_gram153_run0.bind (run row30328Orientation.signs 4 0x80b6807360738762)) = box30328_18_gram153_run32 := by decide +kernel

private theorem box30328_18_gram153_run : box30328_18_gram151_right.bind (run row30328Orientation.signs 36 0x80b6807360738762605263b865838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_18_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80b6807360738762605263b865838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_18_gram153_run0_eq (box30328_18_gram153_run32_eq)

def box30328_18_gram153 : Tree 12 := .close 36 0x80b6807360738762605263b865838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_18_gram153_checked : box30328_18_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram153_run (by decide +kernel)

def box30328_18_gram151 : Tree 12 := .split 9 0x6072a1b0b3703120a0b5b052a051b2502150 5 7 (-196610487573508) box30328_18_gram152 box30328_18_gram153
private theorem box30328_18_gram151_checked : box30328_18_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram147_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram151_run box30328_18_gram151_left_eq box30328_18_gram151_right_eq box30328_18_gram152_checked box30328_18_gram153_checked

def box30328_18_gram147 : Tree 12 := .split 23 0x43b8b073b370b073a1b0b3a0a37071a5b073a072b052a051a1b0b3a0b2a072a0b073a072b3a072a0a370a07272a0 0 5 (126806222895172) box30328_18_gram148 box30328_18_gram151
private theorem box30328_18_gram147_checked : box30328_18_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram147_run box30328_18_gram147_left_eq box30328_18_gram147_right_eq box30328_18_gram148_checked box30328_18_gram151_checked

private def box30328_18_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram146_right.bind (run row30328Orientation.signs 19 0xb0736072b37072b5b073b052a051a1b0b3a0b2a0b0738073b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_18_gram154_run0 : Option (Grid 12) := box30328_18_gram154_run0Rows.map Grid.ofRows
private theorem box30328_18_gram154_run0_eq : (box30328_18_gram146_right.bind (run row30328Orientation.signs 19 0xb0736072b37072b5b073b052a051a1b0b3a0b2a0b0738073b3a26572a372a072327072507230)) = box30328_18_gram154_run0 := by decide +kernel

private theorem box30328_18_gram154_run : box30328_18_gram146_right.bind (run row30328Orientation.signs 19 0xb0736072b37072b5b073b052a051a1b0b3a0b2a0b0738073b3a26572a372a072327072507230) = box30328_18_gram154_run0 :=
  box30328_18_gram154_run0_eq

private def box30328_18_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram154_run0 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram154_left : Option (Grid 12) := box30328_18_gram154_leftRows.map Grid.ofRows
private theorem box30328_18_gram154_left_eq : splitChild? row30328Orientation.signs box30328_18_gram154_run0 0 0 0 5 (126806222895172) false = box30328_18_gram154_left := by decide +kernel

private def box30328_18_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram154_run0 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram154_right : Option (Grid 12) := box30328_18_gram154_rightRows.map Grid.ofRows
private theorem box30328_18_gram154_right_eq : splitChild? row30328Orientation.signs box30328_18_gram154_run0 0 0 0 5 (126806222895172) true = box30328_18_gram154_right := by decide +kernel

private def box30328_18_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram154_left.bind (run row30328Orientation.signs 32 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a0873063b882b680b68653a37265b032a063b86370865053b76572a3726372a0726072605265b032a0b37072b565a2b052a051a6b0b250))).map Grid.toRows)
private def box30328_18_gram155_run0 : Option (Grid 12) := box30328_18_gram155_run0Rows.map Grid.ofRows
private theorem box30328_18_gram155_run0_eq : (box30328_18_gram154_left.bind (run row30328Orientation.signs 32 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a0873063b882b680b68653a37265b032a063b86370865053b76572a3726372a0726072605265b032a0b37072b565a2b052a051a6b0b250)) = box30328_18_gram155_run0 := by decide +kernel

private def box30328_18_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram155_run0.bind (run row30328Orientation.signs 27 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653))).map Grid.toRows)
private def box30328_18_gram155_run32 : Option (Grid 12) := box30328_18_gram155_run32Rows.map Grid.ofRows
private theorem box30328_18_gram155_run32_eq : (box30328_18_gram155_run0.bind (run row30328Orientation.signs 27 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653)) = box30328_18_gram155_run32 := by decide +kernel

private theorem box30328_18_gram155_run : box30328_18_gram154_left.bind (run row30328Orientation.signs 59 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a0873063b882b680b68653a37265b032a063b86370865053b76572a3726372a0726072605265b032a0b37072b565a2b052a051a6b0b250) = box30328_18_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a0873063b882b680b68653a37265b032a063b86370865053b76572a3726372a0726072605265b032a0b37072b565a2b052a051a6b0b250 box30328_18_gram155_run0_eq (box30328_18_gram155_run32_eq)

def box30328_18_gram155 : Tree 12 := .close 59 0x763232707260763072306320327672b576856385b2656583607386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a0873063b882b680b68653a37265b032a063b86370865053b76572a3726372a0726072605265b032a0b37072b565a2b052a051a6b0b250
private theorem box30328_18_gram155_checked : box30328_18_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram155_run (by decide +kernel)

private def box30328_18_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram154_right.bind (run row30328Orientation.signs 24 0x763063b860738653605263b86583865365b065706370865063b886738073875365726372b05260526570537032707250))).map Grid.toRows)
private def box30328_18_gram156_run0 : Option (Grid 12) := box30328_18_gram156_run0Rows.map Grid.ofRows
private theorem box30328_18_gram156_run0_eq : (box30328_18_gram154_right.bind (run row30328Orientation.signs 24 0x763063b860738653605263b86583865365b065706370865063b886738073875365726372b05260526570537032707250)) = box30328_18_gram156_run0 := by decide +kernel

private theorem box30328_18_gram156_run : box30328_18_gram154_right.bind (run row30328Orientation.signs 24 0x763063b860738653605263b86583865365b065706370865063b886738073875365726372b05260526570537032707250) = box30328_18_gram156_run0 :=
  box30328_18_gram156_run0_eq

def box30328_18_gram156 : Tree 12 := .close 24 0x763063b860738653605263b86583865365b065706370865063b886738073875365726372b05260526570537032707250
private theorem box30328_18_gram156_checked : box30328_18_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram156_run (by decide +kernel)

def box30328_18_gram154 : Tree 12 := .split 19 0xb0736072b37072b5b073b052a051a1b0b3a0b2a0b0738073b3a26572a372a072327072507230 0 5 (126806222895172) box30328_18_gram155 box30328_18_gram156
private theorem box30328_18_gram154_checked : box30328_18_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram154_run box30328_18_gram154_left_eq box30328_18_gram154_right_eq box30328_18_gram155_checked box30328_18_gram156_checked

def box30328_18_gram146 : Tree 12 := .split 6 0xb0a5b052a051a1b5b2a5ba75 0 7 (103808708221115) box30328_18_gram147 box30328_18_gram154
private theorem box30328_18_gram146_checked : box30328_18_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram145_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram146_run box30328_18_gram146_left_eq box30328_18_gram146_right_eq box30328_18_gram147_checked box30328_18_gram154_checked

private def box30328_18_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram145_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram157_run0 : Option (Grid 12) := box30328_18_gram157_run0Rows.map Grid.ofRows
private theorem box30328_18_gram157_run0_eq : (box30328_18_gram145_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75)) = box30328_18_gram157_run0 := by decide +kernel

private theorem box30328_18_gram157_run : box30328_18_gram145_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75) = box30328_18_gram157_run0 :=
  box30328_18_gram157_run0_eq

private def box30328_18_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram157_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram157_left : Option (Grid 12) := box30328_18_gram157_leftRows.map Grid.ofRows
private theorem box30328_18_gram157_left_eq : splitChild? row30328Orientation.signs box30328_18_gram157_run0 0 0 0 7 (103808708221115) false = box30328_18_gram157_left := by decide +kernel

private def box30328_18_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram157_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram157_right : Option (Grid 12) := box30328_18_gram157_rightRows.map Grid.ofRows
private theorem box30328_18_gram157_right_eq : splitChild? row30328Orientation.signs box30328_18_gram157_run0 0 0 0 7 (103808708221115) true = box30328_18_gram157_right := by decide +kernel

private def box30328_18_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram157_left.bind (run row30328Orientation.signs 32 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0327072b571a5a072b052b271a051a1b071b072a071a5b073b052b271a051b3a072a0a370a1203120b073a072b052b27172a0b3a2a372a07272a0327071207210))).map Grid.toRows)
private def box30328_18_gram158_run0 : Option (Grid 12) := box30328_18_gram158_run0Rows.map Grid.ofRows
private theorem box30328_18_gram158_run0_eq : (box30328_18_gram157_left.bind (run row30328Orientation.signs 32 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0327072b571a5a072b052b271a051a1b071b072a071a5b073b052b271a051b3a072a0a370a1203120b073a072b052b27172a0b3a2a372a07272a0327071207210)) = box30328_18_gram158_run0 := by decide +kernel

private def box30328_18_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram158_run0.bind (run row30328Orientation.signs 32 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0))).map Grid.toRows)
private def box30328_18_gram158_run32 : Option (Grid 12) := box30328_18_gram158_run32Rows.map Grid.ofRows
private theorem box30328_18_gram158_run32_eq : (box30328_18_gram158_run0.bind (run row30328Orientation.signs 32 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0)) = box30328_18_gram158_run32 := by decide +kernel

private def box30328_18_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram158_run32.bind (run row30328Orientation.signs 3 0xa8b787b38753))).map Grid.toRows)
private def box30328_18_gram158_run64 : Option (Grid 12) := box30328_18_gram158_run64Rows.map Grid.ofRows
private theorem box30328_18_gram158_run64_eq : (box30328_18_gram158_run32.bind (run row30328Orientation.signs 3 0xa8b787b38753)) = box30328_18_gram158_run64 := by decide +kernel

private theorem box30328_18_gram158_run : box30328_18_gram157_left.bind (run row30328Orientation.signs 67 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0327072b571a5a072b052b271a051a1b071b072a071a5b073b052b271a051b3a072a0a370a1203120b073a072b052b27172a0b3a2a372a07272a0327071207210) = box30328_18_gram158_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0327072b571a5a072b052b271a051a1b071b072a071a5b073b052b271a051b3a072a0a370a1203120b073a072b052b27172a0b3a2a372a07272a0327071207210 box30328_18_gram158_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0 box30328_18_gram158_run32_eq (box30328_18_gram158_run64_eq))

private def box30328_18_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram158_run64 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram158_left : Option (Grid 12) := box30328_18_gram158_leftRows.map Grid.ofRows
private theorem box30328_18_gram158_left_eq : splitChild? row30328Orientation.signs box30328_18_gram158_run64 0 0 0 5 (126806222895172) false = box30328_18_gram158_left := by decide +kernel

private def box30328_18_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram158_run64 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram158_right : Option (Grid 12) := box30328_18_gram158_rightRows.map Grid.ofRows
private theorem box30328_18_gram158_right_eq : splitChild? row30328Orientation.signs box30328_18_gram158_run64 0 0 0 5 (126806222895172) true = box30328_18_gram158_right := by decide +kernel

private def box30328_18_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram158_left.bind (run row30328Orientation.signs 17 0x6532321063b865838653637265b0532031207210321086baa8536072b05221505320))).map Grid.toRows)
private def box30328_18_gram159_run0 : Option (Grid 12) := box30328_18_gram159_run0Rows.map Grid.ofRows
private theorem box30328_18_gram159_run0_eq : (box30328_18_gram158_left.bind (run row30328Orientation.signs 17 0x6532321063b865838653637265b0532031207210321086baa8536072b05221505320)) = box30328_18_gram159_run0 := by decide +kernel

private theorem box30328_18_gram159_run : box30328_18_gram158_left.bind (run row30328Orientation.signs 17 0x6532321063b865838653637265b0532031207210321086baa8536072b05221505320) = box30328_18_gram159_run0 :=
  box30328_18_gram159_run0_eq

def box30328_18_gram159 : Tree 12 := .close 17 0x6532321063b865838653637265b0532031207210321086baa8536072b05221505320
private theorem box30328_18_gram159_checked : box30328_18_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram159_run (by decide +kernel)

private def box30328_18_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram158_right.bind (run row30328Orientation.signs 32 0x605260b880b6658380738653876265b086a063b882b680a38673a85387538253a672a3726372a0726072b07171b072a0823053103210a8b787b38073a253a372a07272a0b37053203120321065a2b052a0512150))).map Grid.toRows)
private def box30328_18_gram160_run0 : Option (Grid 12) := box30328_18_gram160_run0Rows.map Grid.ofRows
private theorem box30328_18_gram160_run0_eq : (box30328_18_gram158_right.bind (run row30328Orientation.signs 32 0x605260b880b6658380738653876265b086a063b882b680a38673a85387538253a672a3726372a0726072b07171b072a0823053103210a8b787b38073a253a372a07272a0b37053203120321065a2b052a0512150)) = box30328_18_gram160_run0 := by decide +kernel

private def box30328_18_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram160_run0.bind (run row30328Orientation.signs 10 0x605260b880b6658380738653876265b086a063b8))).map Grid.toRows)
private def box30328_18_gram160_run32 : Option (Grid 12) := box30328_18_gram160_run32Rows.map Grid.ofRows
private theorem box30328_18_gram160_run32_eq : (box30328_18_gram160_run0.bind (run row30328Orientation.signs 10 0x605260b880b6658380738653876265b086a063b8)) = box30328_18_gram160_run32 := by decide +kernel

private theorem box30328_18_gram160_run : box30328_18_gram158_right.bind (run row30328Orientation.signs 42 0x605260b880b6658380738653876265b086a063b882b680a38673a85387538253a672a3726372a0726072b07171b072a0823053103210a8b787b38073a253a372a07272a0b37053203120321065a2b052a0512150) = box30328_18_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x605260b880b6658380738653876265b086a063b882b680a38673a85387538253a672a3726372a0726072b07171b072a0823053103210a8b787b38073a253a372a07272a0b37053203120321065a2b052a0512150 box30328_18_gram160_run0_eq (box30328_18_gram160_run32_eq)

def box30328_18_gram160 : Tree 12 := .close 42 0x605260b880b6658380738653876265b086a063b882b680a38673a85387538253a672a3726372a0726072b07171b072a0823053103210a8b787b38073a253a372a07272a0b37053203120321065a2b052a0512150
private theorem box30328_18_gram160_checked : box30328_18_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram160_run (by decide +kernel)

def box30328_18_gram158 : Tree 12 := .split 67 0xa8b787b38753a253a372b07172a05320321053b7b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072b571a5a372a172a072b052b271b071a051a1b071b072a0327072b571a5a072b052b271a051a1b071b072a071a5b073b052b271a051b3a072a0a370a1203120b073a072b052b27172a0b3a2a372a07272a0327071207210 0 5 (126806222895172) box30328_18_gram159 box30328_18_gram160
private theorem box30328_18_gram158_checked : box30328_18_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram158_run box30328_18_gram158_left_eq box30328_18_gram158_right_eq box30328_18_gram159_checked box30328_18_gram160_checked

private def box30328_18_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram157_right.bind (run row30328Orientation.signs 32 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5b073a372b052a051a1b0b3a0b2a072a032a0b073a372b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0a120b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_18_gram161_run0 : Option (Grid 12) := box30328_18_gram161_run0Rows.map Grid.ofRows
private theorem box30328_18_gram161_run0_eq : (box30328_18_gram157_right.bind (run row30328Orientation.signs 32 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5b073a372b052a051a1b0b3a0b2a072a032a0b073a372b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0a120b073b3a2a372a07232707230)) = box30328_18_gram161_run0 := by decide +kernel

private def box30328_18_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram161_run0.bind (run row30328Orientation.signs 13 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5))).map Grid.toRows)
private def box30328_18_gram161_run32 : Option (Grid 12) := box30328_18_gram161_run32Rows.map Grid.ofRows
private theorem box30328_18_gram161_run32_eq : (box30328_18_gram161_run0.bind (run row30328Orientation.signs 13 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5)) = box30328_18_gram161_run32 := by decide +kernel

private theorem box30328_18_gram161_run : box30328_18_gram157_right.bind (run row30328Orientation.signs 45 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5b073a372b052a051a1b0b3a0b2a072a032a0b073a372b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0a120b073b3a2a372a07232707230) = box30328_18_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5b073a372b052a051a1b0b3a0b2a072a032a0b073a372b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0a120b073b3a2a372a07232707230 box30328_18_gram161_run0_eq (box30328_18_gram161_run32_eq)

private def box30328_18_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram161_run32 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram161_left : Option (Grid 12) := box30328_18_gram161_leftRows.map Grid.ofRows
private theorem box30328_18_gram161_left_eq : splitChild? row30328Orientation.signs box30328_18_gram161_run32 0 0 0 5 (126806222895172) false = box30328_18_gram161_left := by decide +kernel

private def box30328_18_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram161_run32 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram161_right : Option (Grid 12) := box30328_18_gram161_rightRows.map Grid.ofRows
private theorem box30328_18_gram161_right_eq : splitChild? row30328Orientation.signs box30328_18_gram161_run32 0 0 0 5 (126806222895172) true = box30328_18_gram161_right := by decide +kernel

private def box30328_18_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram161_left.bind (run row30328Orientation.signs 32 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a672a3726372823053203210a8b787b3a072607272a0b370317071203120b052a0512150))).map Grid.toRows)
private def box30328_18_gram162_run0 : Option (Grid 12) := box30328_18_gram162_run0Rows.map Grid.ofRows
private theorem box30328_18_gram162_run0_eq : (box30328_18_gram161_left.bind (run row30328Orientation.signs 32 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a672a3726372823053203210a8b787b3a072607272a0b370317071203120b052a0512150)) = box30328_18_gram162_run0 := by decide +kernel

private def box30328_18_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram162_run0.bind (run row30328Orientation.signs 3 0x605260b880b6))).map Grid.toRows)
private def box30328_18_gram162_run32 : Option (Grid 12) := box30328_18_gram162_run32Rows.map Grid.ofRows
private theorem box30328_18_gram162_run32_eq : (box30328_18_gram162_run0.bind (run row30328Orientation.signs 3 0x605260b880b6)) = box30328_18_gram162_run32 := by decide +kernel

private theorem box30328_18_gram162_run : box30328_18_gram161_left.bind (run row30328Orientation.signs 35 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a672a3726372823053203210a8b787b3a072607272a0b370317071203120b052a0512150) = box30328_18_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a672a3726372823053203210a8b787b3a072607272a0b370317071203120b052a0512150 box30328_18_gram162_run0_eq (box30328_18_gram162_run32_eq)

def box30328_18_gram162 : Tree 12 := .close 35 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a672a3726372823053203210a8b787b3a072607272a0b370317071203120b052a0512150
private theorem box30328_18_gram162_checked : box30328_18_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram162_run (by decide +kernel)

private def box30328_18_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram161_right.bind (run row30328Orientation.signs 22 0xa25363a2a372637272a0a253a372a07272a0a253a372a072823053103210317031203172b052a05132a02150))).map Grid.toRows)
private def box30328_18_gram163_run0 : Option (Grid 12) := box30328_18_gram163_run0Rows.map Grid.ofRows
private theorem box30328_18_gram163_run0_eq : (box30328_18_gram161_right.bind (run row30328Orientation.signs 22 0xa25363a2a372637272a0a253a372a07272a0a253a372a072823053103210317031203172b052a05132a02150)) = box30328_18_gram163_run0 := by decide +kernel

private theorem box30328_18_gram163_run : box30328_18_gram161_right.bind (run row30328Orientation.signs 22 0xa25363a2a372637272a0a253a372a07272a0a253a372a072823053103210317031203172b052a05132a02150) = box30328_18_gram163_run0 :=
  box30328_18_gram163_run0_eq

private def box30328_18_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram163_run0 0 0 5 7 (-175236414211775) false).map Grid.toRows)
private def box30328_18_gram163_left : Option (Grid 12) := box30328_18_gram163_leftRows.map Grid.ofRows
private theorem box30328_18_gram163_left_eq : splitChild? row30328Orientation.signs box30328_18_gram163_run0 0 0 5 7 (-175236414211775) false = box30328_18_gram163_left := by decide +kernel

private def box30328_18_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram163_run0 0 0 5 7 (-175236414211775) true).map Grid.toRows)
private def box30328_18_gram163_right : Option (Grid 12) := box30328_18_gram163_rightRows.map Grid.ofRows
private theorem box30328_18_gram163_right_eq : splitChild? row30328Orientation.signs box30328_18_gram163_run0 0 0 5 7 (-175236414211775) true = box30328_18_gram163_right := by decide +kernel

private def box30328_18_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram163_left.bind (run row30328Orientation.signs 32 0x60b880b660856583867380736372876260528732653272a05310321063b882b687a365838673a8538753a25382536572a372637272a0317063b8a8b753b7a0b571a5ba7586738753))).map Grid.toRows)
private def box30328_18_gram164_run0 : Option (Grid 12) := box30328_18_gram164_run0Rows.map Grid.ofRows
private theorem box30328_18_gram164_run0_eq : (box30328_18_gram163_left.bind (run row30328Orientation.signs 32 0x60b880b660856583867380736372876260528732653272a05310321063b882b687a365838673a8538753a25382536572a372637272a0317063b8a8b753b7a0b571a5ba7586738753)) = box30328_18_gram164_run0 := by decide +kernel

private def box30328_18_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram164_run0.bind (run row30328Orientation.signs 4 0x60b880b660856583))).map Grid.toRows)
private def box30328_18_gram164_run32 : Option (Grid 12) := box30328_18_gram164_run32Rows.map Grid.ofRows
private theorem box30328_18_gram164_run32_eq : (box30328_18_gram164_run0.bind (run row30328Orientation.signs 4 0x60b880b660856583)) = box30328_18_gram164_run32 := by decide +kernel

private theorem box30328_18_gram164_run : box30328_18_gram163_left.bind (run row30328Orientation.signs 36 0x60b880b660856583867380736372876260528732653272a05310321063b882b687a365838673a8538753a25382536572a372637272a0317063b8a8b753b7a0b571a5ba7586738753) = box30328_18_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x60b880b660856583867380736372876260528732653272a05310321063b882b687a365838673a8538753a25382536572a372637272a0317063b8a8b753b7a0b571a5ba7586738753 box30328_18_gram164_run0_eq (box30328_18_gram164_run32_eq)

def box30328_18_gram164 : Tree 12 := .close 36 0x60b880b660856583867380736372876260528732653272a05310321063b882b687a365838673a8538753a25382536572a372637272a0317063b8a8b753b7a0b571a5ba7586738753
private theorem box30328_18_gram164_checked : box30328_18_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram164_run (by decide +kernel)

private def box30328_18_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram163_right.bind (run row30328Orientation.signs 30 0x76b5768365838673637287628732653286a072a0321063b882b687a38673a8538753a253825365a2a672a3726372a07260723170a8b753b772b571a5))).map Grid.toRows)
private def box30328_18_gram165_run0 : Option (Grid 12) := box30328_18_gram165_run0Rows.map Grid.ofRows
private theorem box30328_18_gram165_run0_eq : (box30328_18_gram163_right.bind (run row30328Orientation.signs 30 0x76b5768365838673637287628732653286a072a0321063b882b687a38673a8538753a253825365a2a672a3726372a07260723170a8b753b772b571a5)) = box30328_18_gram165_run0 := by decide +kernel

private theorem box30328_18_gram165_run : box30328_18_gram163_right.bind (run row30328Orientation.signs 30 0x76b5768365838673637287628732653286a072a0321063b882b687a38673a8538753a253825365a2a672a3726372a07260723170a8b753b772b571a5) = box30328_18_gram165_run0 :=
  box30328_18_gram165_run0_eq

def box30328_18_gram165 : Tree 12 := .close 30 0x76b5768365838673637287628732653286a072a0321063b882b687a38673a8538753a253825365a2a672a3726372a07260723170a8b753b772b571a5
private theorem box30328_18_gram165_checked : box30328_18_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram165_run (by decide +kernel)

def box30328_18_gram163 : Tree 12 := .split 22 0xa25363a2a372637272a0a253a372a07272a0a253a372a072823053103210317031203172b052a05132a02150 5 7 (-175236414211775) box30328_18_gram164 box30328_18_gram165
private theorem box30328_18_gram163_checked : box30328_18_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram163_run box30328_18_gram163_left_eq box30328_18_gram163_right_eq box30328_18_gram164_checked box30328_18_gram165_checked

def box30328_18_gram161 : Tree 12 := .split 45 0x72a031b780738753a372a07271b053b7b07372a032a0b37071a5b073a372b052a051a1b0b3a0b2a072a032a0b073a372b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0a120b073b3a2a372a07232707230 0 5 (126806222895172) box30328_18_gram162 box30328_18_gram163
private theorem box30328_18_gram161_checked : box30328_18_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram161_run box30328_18_gram161_left_eq box30328_18_gram161_right_eq box30328_18_gram162_checked box30328_18_gram163_checked

def box30328_18_gram157 : Tree 12 := .split 8 0x72a0a0b571a5b052a051a1b5b2a5ba75 0 7 (103808708221115) box30328_18_gram158 box30328_18_gram161
private theorem box30328_18_gram157_checked : box30328_18_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram157_run box30328_18_gram157_left_eq box30328_18_gram157_right_eq box30328_18_gram158_checked box30328_18_gram161_checked

def box30328_18_gram145 : Tree 12 := .split 1 0x7230 5 7 (-185923450892641) box30328_18_gram146 box30328_18_gram157
theorem box30328_18_gram145_checked : box30328_18_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram145_run box30328_18_gram145_left_eq box30328_18_gram145_right_eq box30328_18_gram146_checked box30328_18_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
