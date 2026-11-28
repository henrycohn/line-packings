module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram205_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram206_run0 : Option (Grid 12) := box30328_27_gram206_run0Rows.map Grid.ofRows
private theorem box30328_27_gram206_run0_eq : (box30328_27_gram205_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150)) = box30328_27_gram206_run0 := by decide +kernel

private theorem box30328_27_gram206_run : box30328_27_gram205_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150) = box30328_27_gram206_run0 :=
  box30328_27_gram206_run0_eq

private def box30328_27_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram206_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
private def box30328_27_gram206_left : Option (Grid 12) := box30328_27_gram206_leftRows.map Grid.ofRows
private theorem box30328_27_gram206_left_eq : splitChild? row30328Orientation.signs box30328_27_gram206_run0 0 0 0 7 (50821322375375) false = box30328_27_gram206_left := by decide +kernel

private def box30328_27_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram206_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
private def box30328_27_gram206_right : Option (Grid 12) := box30328_27_gram206_rightRows.map Grid.ofRows
private theorem box30328_27_gram206_right_eq : splitChild? row30328Orientation.signs box30328_27_gram206_run0 0 0 0 7 (50821322375375) true = box30328_27_gram206_right := by decide +kernel

private def box30328_27_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram206_left.bind (run row30328Orientation.signs 22 0xa075a072705275a072a0a27050a772b570a5a072b271a051a120721072b5b2a571a5a172a072ba7071207210))).map Grid.toRows)
private def box30328_27_gram207_run0 : Option (Grid 12) := box30328_27_gram207_run0Rows.map Grid.ofRows
private theorem box30328_27_gram207_run0_eq : (box30328_27_gram206_left.bind (run row30328Orientation.signs 22 0xa075a072705275a072a0a27050a772b570a5a072b271a051a120721072b5b2a571a5a172a072ba7071207210)) = box30328_27_gram207_run0 := by decide +kernel

private theorem box30328_27_gram207_run : box30328_27_gram206_left.bind (run row30328Orientation.signs 22 0xa075a072705275a072a0a27050a772b570a5a072b271a051a120721072b5b2a571a5a172a072ba7071207210) = box30328_27_gram207_run0 :=
  box30328_27_gram207_run0_eq

def box30328_27_gram207 : Tree 12 := .close 22 0xa075a072705275a072a0a27050a772b570a5a072b271a051a120721072b5b2a571a5a172a072ba7071207210
private theorem box30328_27_gram207_checked : box30328_27_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram207_run (by decide +kernel)

private theorem box30328_27_gram208_run : box30328_27_gram206_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram206_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram206_right

private def box30328_27_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram206_right 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram208_left : Option (Grid 12) := box30328_27_gram208_leftRows.map Grid.ofRows
private theorem box30328_27_gram208_left_eq : splitChild? row30328Orientation.signs box30328_27_gram206_right 0 0 5 7 (-188716769876642) false = box30328_27_gram208_left := by decide +kernel

private def box30328_27_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram206_right 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram208_right : Option (Grid 12) := box30328_27_gram208_rightRows.map Grid.ofRows
private theorem box30328_27_gram208_right_eq : splitChild? row30328Orientation.signs box30328_27_gram206_right 0 0 5 7 (-188716769876642) true = box30328_27_gram208_right := by decide +kernel

private def box30328_27_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram208_left.bind (run row30328Orientation.signs 24 0x6072b07171b072a0a370a072b07172b571a5b052b271a05171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram209_run0 : Option (Grid 12) := box30328_27_gram209_run0Rows.map Grid.ofRows
private theorem box30328_27_gram209_run0_eq : (box30328_27_gram208_left.bind (run row30328Orientation.signs 24 0x6072b07171b072a0a370a072b07172b571a5b052b271a05171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_27_gram209_run0 := by decide +kernel

private theorem box30328_27_gram209_run : box30328_27_gram208_left.bind (run row30328Orientation.signs 24 0x6072b07171b072a0a370a072b07172b571a5b052b271a05171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_27_gram209_run0 :=
  box30328_27_gram209_run0_eq

private def box30328_27_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram209_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram209_left : Option (Grid 12) := box30328_27_gram209_leftRows.map Grid.ofRows
private theorem box30328_27_gram209_left_eq : splitChild? row30328Orientation.signs box30328_27_gram209_run0 0 0 0 5 (129890654105473) false = box30328_27_gram209_left := by decide +kernel

private def box30328_27_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram209_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram209_right : Option (Grid 12) := box30328_27_gram209_rightRows.map Grid.ofRows
private theorem box30328_27_gram209_right_eq : splitChild? row30328Orientation.signs box30328_27_gram209_run0 0 0 0 5 (129890654105473) true = box30328_27_gram209_right := by decide +kernel

private def box30328_27_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram209_left.bind (run row30328Orientation.signs 32 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210321063b853b731b792a68653a6726372a0726072b071a6b076b0b3a053a0ba706370a270b1707120721053b786b5a3726372b0526052a05165b0b3a032a02150))).map Grid.toRows)
private def box30328_27_gram210_run0 : Option (Grid 12) := box30328_27_gram210_run0Rows.map Grid.ofRows
private theorem box30328_27_gram210_run0_eq : (box30328_27_gram209_left.bind (run row30328Orientation.signs 32 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210321063b853b731b792a68653a6726372a0726072b071a6b076b0b3a053a0ba706370a270b1707120721053b786b5a3726372b0526052a05165b0b3a032a02150)) = box30328_27_gram210_run0 := by decide +kernel

private def box30328_27_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram210_run0.bind (run row30328Orientation.signs 32 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210))).map Grid.toRows)
private def box30328_27_gram210_run32 : Option (Grid 12) := box30328_27_gram210_run32Rows.map Grid.ofRows
private theorem box30328_27_gram210_run32_eq : (box30328_27_gram210_run0.bind (run row30328Orientation.signs 32 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210)) = box30328_27_gram210_run32 := by decide +kernel

private theorem box30328_27_gram210_run : box30328_27_gram209_left.bind (run row30328Orientation.signs 64 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210321063b853b731b792a68653a6726372a0726072b071a6b076b0b3a053a0ba706370a270b1707120721053b786b5a3726372b0526052a05165b0b3a032a02150) = box30328_27_gram210_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210321063b853b731b792a68653a6726372a0726072b071a6b076b0b3a053a0ba706370a270b1707120721053b786b5a3726372b0526052a05165b0b3a032a02150 box30328_27_gram210_run0_eq (box30328_27_gram210_run32_eq)

def box30328_27_gram210 : Tree 12 := .close 64 0x2185819498729172873297a092b682b690b6907687658653825390a26372b9a097a0321063b853b782b692a6865390a26372a6b076b065b0b3703170b310b210321063b853b731b792a68653a6726372a0726072b071a6b076b0b3a053a0ba706370a270b1707120721053b786b5a3726372b0526052a05165b0b3a032a02150
private theorem box30328_27_gram210_checked : box30328_27_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram210_run (by decide +kernel)

private def box30328_27_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram209_right.bind (run row30328Orientation.signs 32 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7a3726372a0726072605286b1b07176b065b071b0b3a072a032a0ba50b410a3726172a0726072605272a032a0ba70a270b170a372b0524251a05165b032a02150))).map Grid.toRows)
private def box30328_27_gram211_run0 : Option (Grid 12) := box30328_27_gram211_run0Rows.map Grid.ofRows
private theorem box30328_27_gram211_run0_eq : (box30328_27_gram209_right.bind (run row30328Orientation.signs 32 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7a3726372a0726072605286b1b07176b065b071b0b3a072a032a0ba50b410a3726172a0726072605272a032a0ba70a270b170a372b0524251a05165b032a02150)) = box30328_27_gram211_run0 := by decide +kernel

private def box30328_27_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram211_run0.bind (run row30328Orientation.signs 24 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7))).map Grid.toRows)
private def box30328_27_gram211_run32 : Option (Grid 12) := box30328_27_gram211_run32Rows.map Grid.ofRows
private theorem box30328_27_gram211_run32_eq : (box30328_27_gram211_run0.bind (run row30328Orientation.signs 24 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7)) = box30328_27_gram211_run32 := by decide +kernel

private theorem box30328_27_gram211_run : box30328_27_gram209_right.bind (run row30328Orientation.signs 56 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7a3726372a0726072605286b1b07176b065b071b0b3a072a032a0ba50b410a3726172a0726072605272a032a0ba70a270b170a372b0524251a05165b032a02150) = box30328_27_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7a3726372a0726072605286b1b07176b065b071b0b3a072a032a0ba50b410a3726172a0726072605272a032a0ba70a270b170a372b0524251a05165b032a02150 box30328_27_gram211_run0_eq (box30328_27_gram211_run32_eq)

private def box30328_27_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram211_run32 0 0 0 7 (62116941193960) false).map Grid.toRows)
private def box30328_27_gram211_left : Option (Grid 12) := box30328_27_gram211_leftRows.map Grid.ofRows
private theorem box30328_27_gram211_left_eq : splitChild? row30328Orientation.signs box30328_27_gram211_run32 0 0 0 7 (62116941193960) false = box30328_27_gram211_left := by decide +kernel

private def box30328_27_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram211_run32 0 0 0 7 (62116941193960) true).map Grid.toRows)
private def box30328_27_gram211_right : Option (Grid 12) := box30328_27_gram211_rightRows.map Grid.ofRows
private theorem box30328_27_gram211_right_eq : splitChild? row30328Orientation.signs box30328_27_gram211_run32 0 0 0 7 (62116941193960) true = box30328_27_gram211_right := by decide +kernel

private def box30328_27_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram211_left.bind (run row30328Orientation.signs 32 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a072a0317081305310321043b880b690a64296927691769076865397a295a290a260a291726172a0726072b071a6b076b071b072a0ba70b3706370a270b1703170))).map Grid.toRows)
private def box30328_27_gram212_run0 : Option (Grid 12) := box30328_27_gram212_run0Rows.map Grid.ofRows
private theorem box30328_27_gram212_run0_eq : (box30328_27_gram211_left.bind (run row30328Orientation.signs 32 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a072a0317081305310321043b880b690a64296927691769076865397a295a290a260a291726172a0726072b071a6b076b071b072a0ba70b3706370a270b1703170)) = box30328_27_gram212_run0 := by decide +kernel

private def box30328_27_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram212_run0.bind (run row30328Orientation.signs 18 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a0))).map Grid.toRows)
private def box30328_27_gram212_run32 : Option (Grid 12) := box30328_27_gram212_run32Rows.map Grid.ofRows
private theorem box30328_27_gram212_run32_eq : (box30328_27_gram212_run0.bind (run row30328Orientation.signs 18 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a0)) = box30328_27_gram212_run32 := by decide +kernel

private theorem box30328_27_gram212_run : box30328_27_gram211_left.bind (run row30328Orientation.signs 50 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a072a0317081305310321043b880b690a64296927691769076865397a295a290a260a291726172a0726072b071a6b076b071b072a0ba70b3706370a270b1703170) = box30328_27_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a072a0317081305310321043b880b690a64296927691769076865397a295a290a260a291726172a0726072b071a6b076b071b072a0ba70b3706370a270b1703170 box30328_27_gram212_run0_eq (box30328_27_gram212_run32_eq)

def box30328_27_gram212 : Tree 12 := .close 50 0x90848093908340839853804393a24392a37293729071984193414231403197a095a093a072a0317081305310321043b880b690a64296927691769076865397a295a290a260a291726172a0726072b071a6b076b071b072a0ba70b3706370a270b1703170
private theorem box30328_27_gram212_checked : box30328_27_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram211_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram212_run (by decide +kernel)

private def box30328_27_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram211_right.bind (run row30328Orientation.signs 32 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a29872867291726172607280528732813287b0a6b076b082b692a6807386538253637260728052605287b0a6b076b065b081305310321063b853b782b680b68653607276b0b37063703170))).map Grid.toRows)
private def box30328_27_gram213_run0 : Option (Grid 12) := box30328_27_gram213_run0Rows.map Grid.ofRows
private theorem box30328_27_gram213_run0_eq : (box30328_27_gram211_right.bind (run row30328Orientation.signs 32 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a29872867291726172607280528732813287b0a6b076b082b692a6807386538253637260728052605287b0a6b076b065b081305310321063b853b782b680b68653607276b0b37063703170)) = box30328_27_gram213_run0 := by decide +kernel

private def box30328_27_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram213_run0.bind (run row30328Orientation.signs 32 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a298728672917261726072))).map Grid.toRows)
private def box30328_27_gram213_run32 : Option (Grid 12) := box30328_27_gram213_run32Rows.map Grid.ofRows
private theorem box30328_27_gram213_run32_eq : (box30328_27_gram213_run0.bind (run row30328Orientation.signs 32 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a298728672917261726072)) = box30328_27_gram213_run32 := by decide +kernel

private def box30328_27_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram213_run32.bind (run row30328Orientation.signs 6 0x9184987291727162873276b1))).map Grid.toRows)
private def box30328_27_gram213_run64 : Option (Grid 12) := box30328_27_gram213_run64Rows.map Grid.ofRows
private theorem box30328_27_gram213_run64_eq : (box30328_27_gram213_run32.bind (run row30328Orientation.signs 6 0x9184987291727162873276b1)) = box30328_27_gram213_run64 := by decide +kernel

private theorem box30328_27_gram213_run : box30328_27_gram211_right.bind (run row30328Orientation.signs 70 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a29872867291726172607280528732813287b0a6b076b082b692a6807386538253637260728052605287b0a6b076b065b081305310321063b853b782b680b68653607276b0b37063703170) = box30328_27_gram213_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a29872867291726172607280528732813287b0a6b076b082b692a6807386538253637260728052605287b0a6b076b065b081305310321063b853b782b680b68653607276b0b37063703170 box30328_27_gram213_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a298728672917261726072 box30328_27_gram213_run32_eq (box30328_27_gram213_run64_eq))

def box30328_27_gram213 : Tree 12 := .close 70 0x9184987291727162873276b192719761726187b097a0813061a982b691848073987286729172907280528732976187b0a6b097a0813061a982b692a68194918490a29872867291726172607280528732813287b0a6b076b082b692a6807386538253637260728052605287b0a6b076b065b081305310321063b853b782b680b68653607276b0b37063703170
private theorem box30328_27_gram213_checked : box30328_27_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram211_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram213_run (by decide +kernel)

def box30328_27_gram211 : Tree 12 := .split 56 0x97a063b8865390a263b853b792a68653a67263726052b071a6b076b065b0a1b071b0b3a0b2a072a032a0637053b731b7a3726372a0726072605286b1b07176b065b071b0b3a072a032a0ba50b410a3726172a0726072605272a032a0ba70a270b170a372b0524251a05165b032a02150 0 7 (62116941193960) box30328_27_gram212 box30328_27_gram213
private theorem box30328_27_gram211_checked : box30328_27_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram209_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram211_run box30328_27_gram211_left_eq box30328_27_gram211_right_eq box30328_27_gram212_checked box30328_27_gram213_checked

def box30328_27_gram209 : Tree 12 := .split 24 0x6072b07171b072a0a370a072b07172b571a5b052b271a05171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (129890654105473) box30328_27_gram210 box30328_27_gram211
private theorem box30328_27_gram209_checked : box30328_27_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram209_run box30328_27_gram209_left_eq box30328_27_gram209_right_eq box30328_27_gram210_checked box30328_27_gram211_checked

private def box30328_27_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram208_right.bind (run row30328Orientation.signs 13 0xb170b0a771a5b075a172b052b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram214_run0 : Option (Grid 12) := box30328_27_gram214_run0Rows.map Grid.ofRows
private theorem box30328_27_gram214_run0_eq : (box30328_27_gram208_right.bind (run row30328Orientation.signs 13 0xb170b0a771a5b075a172b052b2717120721072b5b2a571a5ba75)) = box30328_27_gram214_run0 := by decide +kernel

private theorem box30328_27_gram214_run : box30328_27_gram208_right.bind (run row30328Orientation.signs 13 0xb170b0a771a5b075a172b052b2717120721072b5b2a571a5ba75) = box30328_27_gram214_run0 :=
  box30328_27_gram214_run0_eq

def box30328_27_gram214 : Tree 12 := .close 13 0xb170b0a771a5b075a172b052b2717120721072b5b2a571a5ba75
private theorem box30328_27_gram214_checked : box30328_27_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram214_run (by decide +kernel)

def box30328_27_gram208 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram209 box30328_27_gram214
private theorem box30328_27_gram208_checked : box30328_27_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram208_run box30328_27_gram208_left_eq box30328_27_gram208_right_eq box30328_27_gram209_checked box30328_27_gram214_checked

def box30328_27_gram206 : Tree 12 := .split 5 0xa0b5b0a5b052a0512150 0 7 (50821322375375) box30328_27_gram207 box30328_27_gram208
theorem box30328_27_gram206_checked : box30328_27_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram206_run box30328_27_gram206_left_eq box30328_27_gram206_right_eq box30328_27_gram207_checked box30328_27_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
