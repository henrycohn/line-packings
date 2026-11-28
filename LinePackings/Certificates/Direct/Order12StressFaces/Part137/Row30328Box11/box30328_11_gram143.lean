module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram107_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram143_run0 : Option (Grid 12) := box30328_11_gram143_run0Rows.map Grid.ofRows
private theorem box30328_11_gram143_run0_eq : (box30328_11_gram107_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_11_gram143_run0 := by decide +kernel

private theorem box30328_11_gram143_run : box30328_11_gram107_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_11_gram143_run0 :=
  box30328_11_gram143_run0_eq

private def box30328_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram143_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram143_left : Option (Grid 12) := box30328_11_gram143_leftRows.map Grid.ofRows
private theorem box30328_11_gram143_left_eq : splitChild? row30328Orientation.signs box30328_11_gram143_run0 0 0 0 7 (89453929917238) false = box30328_11_gram143_left := by decide +kernel

private def box30328_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram143_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram143_right : Option (Grid 12) := box30328_11_gram143_rightRows.map Grid.ofRows
private theorem box30328_11_gram143_right_eq : splitChild? row30328Orientation.signs box30328_11_gram143_run0 0 0 0 7 (89453929917238) true = box30328_11_gram143_right := by decide +kernel

private theorem box30328_11_gram144_run : box30328_11_gram143_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram143_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram143_left

private def box30328_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram143_left 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram144_left : Option (Grid 12) := box30328_11_gram144_leftRows.map Grid.ofRows
private theorem box30328_11_gram144_left_eq : splitChild? row30328Orientation.signs box30328_11_gram143_left 0 0 0 5 (136074157382387) false = box30328_11_gram144_left := by decide +kernel

private def box30328_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram143_left 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram144_right : Option (Grid 12) := box30328_11_gram144_rightRows.map Grid.ofRows
private theorem box30328_11_gram144_right_eq : splitChild? row30328Orientation.signs box30328_11_gram143_left 0 0 0 5 (136074157382387) true = box30328_11_gram144_right := by decide +kernel

private def box30328_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram144_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_11_gram145_run0 : Option (Grid 12) := box30328_11_gram145_run0Rows.map Grid.ofRows
private theorem box30328_11_gram145_run0_eq : (box30328_11_gram144_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_11_gram145_run0 := by decide +kernel

private theorem box30328_11_gram145_run : box30328_11_gram144_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_11_gram145_run0 :=
  box30328_11_gram145_run0_eq

private def box30328_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram145_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram145_left : Option (Grid 12) := box30328_11_gram145_leftRows.map Grid.ofRows
private theorem box30328_11_gram145_left_eq : splitChild? row30328Orientation.signs box30328_11_gram145_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram145_left := by decide +kernel

private def box30328_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram145_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram145_right : Option (Grid 12) := box30328_11_gram145_rightRows.map Grid.ofRows
private theorem box30328_11_gram145_right_eq : splitChild? row30328Orientation.signs box30328_11_gram145_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram145_right := by decide +kernel

private def box30328_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram145_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram146_run0 : Option (Grid 12) := box30328_11_gram146_run0Rows.map Grid.ofRows
private theorem box30328_11_gram146_run0_eq : (box30328_11_gram145_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_11_gram146_run0 := by decide +kernel

private theorem box30328_11_gram146_run : box30328_11_gram145_left.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_11_gram146_run0 :=
  box30328_11_gram146_run0_eq

def box30328_11_gram146 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_11_gram146_checked : box30328_11_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram146_run (by decide +kernel)

private def box30328_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram145_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram147_run0 : Option (Grid 12) := box30328_11_gram147_run0Rows.map Grid.ofRows
private theorem box30328_11_gram147_run0_eq : (box30328_11_gram145_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_11_gram147_run0 := by decide +kernel

private theorem box30328_11_gram147_run : box30328_11_gram145_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_11_gram147_run0 :=
  box30328_11_gram147_run0_eq

def box30328_11_gram147 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_11_gram147_checked : box30328_11_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram147_run (by decide +kernel)

def box30328_11_gram145 : Tree 12 := .split 3 0xb052a0512150 5 7 (-139553239845029) box30328_11_gram146 box30328_11_gram147
private theorem box30328_11_gram145_checked : box30328_11_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram145_run box30328_11_gram145_left_eq box30328_11_gram145_right_eq box30328_11_gram146_checked box30328_11_gram147_checked

private def box30328_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram144_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram148_run0 : Option (Grid 12) := box30328_11_gram148_run0Rows.map Grid.ofRows
private theorem box30328_11_gram148_run0_eq : (box30328_11_gram144_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram148_run0 := by decide +kernel

private theorem box30328_11_gram148_run : box30328_11_gram144_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram148_run0 :=
  box30328_11_gram148_run0_eq

private def box30328_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram148_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram148_left : Option (Grid 12) := box30328_11_gram148_leftRows.map Grid.ofRows
private theorem box30328_11_gram148_left_eq : splitChild? row30328Orientation.signs box30328_11_gram148_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram148_left := by decide +kernel

private def box30328_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram148_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram148_right : Option (Grid 12) := box30328_11_gram148_rightRows.map Grid.ofRows
private theorem box30328_11_gram148_right_eq : splitChild? row30328Orientation.signs box30328_11_gram148_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram148_right := by decide +kernel

private def box30328_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram148_left.bind (run row30328Orientation.signs 29 0xa075a0725071705171b072a0a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram149_run0 : Option (Grid 12) := box30328_11_gram149_run0Rows.map Grid.ofRows
private theorem box30328_11_gram149_run0_eq : (box30328_11_gram148_left.bind (run row30328Orientation.signs 29 0xa075a0725071705171b072a0a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_11_gram149_run0 := by decide +kernel

private theorem box30328_11_gram149_run : box30328_11_gram148_left.bind (run row30328Orientation.signs 29 0xa075a0725071705171b072a0a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_11_gram149_run0 :=
  box30328_11_gram149_run0_eq

def box30328_11_gram149 : Tree 12 := .close 29 0xa075a0725071705171b072a0a270b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_11_gram149_checked : box30328_11_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram149_run (by decide +kernel)

private def box30328_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram148_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram150_run0 : Option (Grid 12) := box30328_11_gram150_run0Rows.map Grid.ofRows
private theorem box30328_11_gram150_run0_eq : (box30328_11_gram148_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_11_gram150_run0 := by decide +kernel

private theorem box30328_11_gram150_run : box30328_11_gram148_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_11_gram150_run0 :=
  box30328_11_gram150_run0_eq

def box30328_11_gram150 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_11_gram150_checked : box30328_11_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram150_run (by decide +kernel)

def box30328_11_gram148 : Tree 12 := .split 1 0x2150 5 7 (-139553239845029) box30328_11_gram149 box30328_11_gram150
private theorem box30328_11_gram148_checked : box30328_11_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram148_run box30328_11_gram148_left_eq box30328_11_gram148_right_eq box30328_11_gram149_checked box30328_11_gram150_checked

def box30328_11_gram144 : Tree 12 := .split 0 0x0 0 5 (136074157382387) box30328_11_gram145 box30328_11_gram148
private theorem box30328_11_gram144_checked : box30328_11_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram144_run box30328_11_gram144_left_eq box30328_11_gram144_right_eq box30328_11_gram145_checked box30328_11_gram148_checked

private def box30328_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram143_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_11_gram151_run0 : Option (Grid 12) := box30328_11_gram151_run0Rows.map Grid.ofRows
private theorem box30328_11_gram151_run0_eq : (box30328_11_gram143_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_11_gram151_run0 := by decide +kernel

private theorem box30328_11_gram151_run : box30328_11_gram143_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_11_gram151_run0 :=
  box30328_11_gram151_run0_eq

private def box30328_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram151_run0 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram151_left : Option (Grid 12) := box30328_11_gram151_leftRows.map Grid.ofRows
private theorem box30328_11_gram151_left_eq : splitChild? row30328Orientation.signs box30328_11_gram151_run0 0 0 0 5 (136074157382387) false = box30328_11_gram151_left := by decide +kernel

private def box30328_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram151_run0 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram151_right : Option (Grid 12) := box30328_11_gram151_rightRows.map Grid.ofRows
private theorem box30328_11_gram151_right_eq : splitChild? row30328Orientation.signs box30328_11_gram151_run0 0 0 0 5 (136074157382387) true = box30328_11_gram151_right := by decide +kernel

private def box30328_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram151_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_11_gram152_run0 : Option (Grid 12) := box30328_11_gram152_run0Rows.map Grid.ofRows
private theorem box30328_11_gram152_run0_eq : (box30328_11_gram151_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_11_gram152_run0 := by decide +kernel

private theorem box30328_11_gram152_run : box30328_11_gram151_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_11_gram152_run0 :=
  box30328_11_gram152_run0_eq

private def box30328_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram152_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram152_left : Option (Grid 12) := box30328_11_gram152_leftRows.map Grid.ofRows
private theorem box30328_11_gram152_left_eq : splitChild? row30328Orientation.signs box30328_11_gram152_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram152_left := by decide +kernel

private def box30328_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram152_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram152_right : Option (Grid 12) := box30328_11_gram152_rightRows.map Grid.ofRows
private theorem box30328_11_gram152_right_eq : splitChild? row30328Orientation.signs box30328_11_gram152_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram152_right := by decide +kernel

private def box30328_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram152_left.bind (run row30328Orientation.signs 32 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372a072b052a051a1b071b0b3a0b2a072a032a0a370a0b7b0a772b5b052a051a1b0b2a07120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram153_run0 : Option (Grid 12) := box30328_11_gram153_run0Rows.map Grid.ofRows
private theorem box30328_11_gram153_run0_eq : (box30328_11_gram152_left.bind (run row30328Orientation.signs 32 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372a072b052a051a1b071b0b3a0b2a072a032a0a370a0b7b0a772b5b052a051a1b0b2a07120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_11_gram153_run0 := by decide +kernel

private def box30328_11_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram153_run0.bind (run row30328Orientation.signs 32 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372))).map Grid.toRows)
private def box30328_11_gram153_run32 : Option (Grid 12) := box30328_11_gram153_run32Rows.map Grid.ofRows
private theorem box30328_11_gram153_run32_eq : (box30328_11_gram153_run0.bind (run row30328Orientation.signs 32 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372)) = box30328_11_gram153_run32 := by decide +kernel

private def box30328_11_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram153_run32.bind (run row30328Orientation.signs 10 0x8265658382536572637286b086a072a032a0a850))).map Grid.toRows)
private def box30328_11_gram153_run64 : Option (Grid 12) := box30328_11_gram153_run64Rows.map Grid.ofRows
private theorem box30328_11_gram153_run64_eq : (box30328_11_gram153_run32.bind (run row30328Orientation.signs 10 0x8265658382536572637286b086a072a032a0a850)) = box30328_11_gram153_run64 := by decide +kernel

private theorem box30328_11_gram153_run : box30328_11_gram152_left.bind (run row30328Orientation.signs 74 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372a072b052a051a1b071b0b3a0b2a072a032a0a370a0b7b0a772b5b052a051a1b0b2a07120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_11_gram153_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372a072b052a051a1b071b0b3a0b2a072a032a0a370a0b7b0a772b5b052a051a1b0b2a07120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_11_gram153_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372 box30328_11_gram153_run32_eq (box30328_11_gram153_run64_eq))

def box30328_11_gram153 : Tree 12 := .close 74 0x8265658382536572637286b086a072a032a0a8505320321063b8a8b782b680a3a873867382738073a8538753a25365b2a672a3726372a072607272a032a0ba7031705320321053b731b7a2b572b571a5b275a372a072b052a051a1b071b0b3a0b2a072a032a0a370a0b7b0a772b5b052a051a1b0b2a07120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_11_gram153_checked : box30328_11_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram153_run (by decide +kernel)

private def box30328_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram152_right.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b052b210b0a7ba75))).map Grid.toRows)
private def box30328_11_gram154_run0 : Option (Grid 12) := box30328_11_gram154_run0Rows.map Grid.ofRows
private theorem box30328_11_gram154_run0_eq : (box30328_11_gram152_right.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b052b210b0a7ba75)) = box30328_11_gram154_run0 := by decide +kernel

private theorem box30328_11_gram154_run : box30328_11_gram152_right.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b052b210b0a7ba75) = box30328_11_gram154_run0 :=
  box30328_11_gram154_run0_eq

def box30328_11_gram154 : Tree 12 := .close 8 0xa075a051a120a0b7b052b210b0a7ba75
private theorem box30328_11_gram154_checked : box30328_11_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram154_run (by decide +kernel)

def box30328_11_gram152 : Tree 12 := .split 2 0xb0522150 5 7 (-139553239845029) box30328_11_gram153 box30328_11_gram154
private theorem box30328_11_gram152_checked : box30328_11_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram152_run box30328_11_gram152_left_eq box30328_11_gram152_right_eq box30328_11_gram153_checked box30328_11_gram154_checked

private def box30328_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram151_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram155_run0 : Option (Grid 12) := box30328_11_gram155_run0Rows.map Grid.ofRows
private theorem box30328_11_gram155_run0_eq : (box30328_11_gram151_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram155_run0 := by decide +kernel

private theorem box30328_11_gram155_run : box30328_11_gram151_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram155_run0 :=
  box30328_11_gram155_run0_eq

private def box30328_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram155_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram155_left : Option (Grid 12) := box30328_11_gram155_leftRows.map Grid.ofRows
private theorem box30328_11_gram155_left_eq : splitChild? row30328Orientation.signs box30328_11_gram155_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram155_left := by decide +kernel

private def box30328_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram155_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram155_right : Option (Grid 12) := box30328_11_gram155_rightRows.map Grid.ofRows
private theorem box30328_11_gram155_right_eq : splitChild? row30328Orientation.signs box30328_11_gram155_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram155_right := by decide +kernel

private def box30328_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram155_left.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b052a051a8b772b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram156_run0 : Option (Grid 12) := box30328_11_gram156_run0Rows.map Grid.ofRows
private theorem box30328_11_gram156_run0_eq : (box30328_11_gram155_left.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b052a051a8b772b5a1b5b2a5ba75)) = box30328_11_gram156_run0 := by decide +kernel

private theorem box30328_11_gram156_run : box30328_11_gram155_left.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b052a051a8b772b5a1b5b2a5ba75) = box30328_11_gram156_run0 :=
  box30328_11_gram156_run0_eq

private def box30328_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram156_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram156_left : Option (Grid 12) := box30328_11_gram156_leftRows.map Grid.ofRows
private theorem box30328_11_gram156_left_eq : splitChild? row30328Orientation.signs box30328_11_gram156_run0 0 0 0 7 (101108986783525) false = box30328_11_gram156_left := by decide +kernel

private def box30328_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram156_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram156_right : Option (Grid 12) := box30328_11_gram156_rightRows.map Grid.ofRows
private theorem box30328_11_gram156_right_eq : splitChild? row30328Orientation.signs box30328_11_gram156_run0 0 0 0 7 (101108986783525) true = box30328_11_gram156_right := by decide +kernel

private def box30328_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram156_left.bind (run row30328Orientation.signs 32 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052b271a051a1b072a07120b0a772b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_11_gram157_run0 : Option (Grid 12) := box30328_11_gram157_run0Rows.map Grid.ofRows
private theorem box30328_11_gram157_run0_eq : (box30328_11_gram156_left.bind (run row30328Orientation.signs 32 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052b271a051a1b072a07120b0a772b571a5a172a072b052b27172a07120)) = box30328_11_gram157_run0 := by decide +kernel

private def box30328_11_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram157_run0.bind (run row30328Orientation.signs 32 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0))).map Grid.toRows)
private def box30328_11_gram157_run32 : Option (Grid 12) := box30328_11_gram157_run32Rows.map Grid.ofRows
private theorem box30328_11_gram157_run32_eq : (box30328_11_gram157_run0.bind (run row30328Orientation.signs 32 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0)) = box30328_11_gram157_run32 := by decide +kernel

private def box30328_11_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram157_run32.bind (run row30328Orientation.signs 14 0x763276808670873063b860b880b68675876587b380a38073a8536572))).map Grid.toRows)
private def box30328_11_gram157_run64 : Option (Grid 12) := box30328_11_gram157_run64Rows.map Grid.ofRows
private theorem box30328_11_gram157_run64_eq : (box30328_11_gram157_run32.bind (run row30328Orientation.signs 14 0x763276808670873063b860b880b68675876587b380a38073a8536572)) = box30328_11_gram157_run64 := by decide +kernel

private theorem box30328_11_gram157_run : box30328_11_gram156_left.bind (run row30328Orientation.signs 78 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052b271a051a1b072a07120b0a772b571a5a172a072b052b27172a07120) = box30328_11_gram157_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052b271a051a1b072a07120b0a772b571a5a172a072b052b27172a07120 box30328_11_gram157_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0 box30328_11_gram157_run32_eq (box30328_11_gram157_run64_eq))

def box30328_11_gram157 : Tree 12 := .close 78 0x763276808670873063b860b880b68675876587b380a38073a8536572a37253726072b052b071a051a1b071b053a0b2a072a032a0ba70b370b310531031b7a2b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370b170a0b7b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052b271a051a1b072a07120b0a772b571a5a172a072b052b27172a07120
private theorem box30328_11_gram157_checked : box30328_11_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram157_run (by decide +kernel)

private def box30328_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram156_right.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5b073b052a051a1b0b3a0b2a0b0a5a372a072b052a051a1b0b2a072a03270b0a5b052a051a1b0b2a0a072b052b2a072a0a072b052b2a072a0b0a5a073a0727230))).map Grid.toRows)
private def box30328_11_gram158_run0 : Option (Grid 12) := box30328_11_gram158_run0Rows.map Grid.ofRows
private theorem box30328_11_gram158_run0_eq : (box30328_11_gram156_right.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5b073b052a051a1b0b3a0b2a0b0a5a372a072b052a051a1b0b2a072a03270b0a5b052a051a1b0b2a0a072b052b2a072a0a072b052b2a072a0b0a5a073a0727230)) = box30328_11_gram158_run0 := by decide +kernel

private def box30328_11_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram158_run0.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5))).map Grid.toRows)
private def box30328_11_gram158_run32 : Option (Grid 12) := box30328_11_gram158_run32Rows.map Grid.ofRows
private theorem box30328_11_gram158_run32_eq : (box30328_11_gram158_run0.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5)) = box30328_11_gram158_run32 := by decide +kernel

private def box30328_11_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram158_run32.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071))).map Grid.toRows)
private def box30328_11_gram158_run64 : Option (Grid 12) := box30328_11_gram158_run64Rows.map Grid.ofRows
private theorem box30328_11_gram158_run64_eq : (box30328_11_gram158_run32.bind (run row30328Orientation.signs 32 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071)) = box30328_11_gram158_run64 := by decide +kernel

private def box30328_11_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram158_run64.bind (run row30328Orientation.signs 8 0x63b882b6a2b5b1a5b275a8538253a672))).map Grid.toRows)
private def box30328_11_gram158_run96 : Option (Grid 12) := box30328_11_gram158_run96Rows.map Grid.ofRows
private theorem box30328_11_gram158_run96_eq : (box30328_11_gram158_run64.bind (run row30328Orientation.signs 8 0x63b882b6a2b5b1a5b275a8538253a672)) = box30328_11_gram158_run96 := by decide +kernel

private theorem box30328_11_gram158_run : box30328_11_gram156_right.bind (run row30328Orientation.signs 104 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5b073b052a051a1b0b3a0b2a0b0a5a372a072b052a051a1b0b2a072a03270b0a5b052a051a1b0b2a0a072b052b2a072a0a072b052b2a072a0b0a5a073a0727230) = box30328_11_gram158_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5b073b052a051a1b0b3a0b2a0b0a5a372a072b052a051a1b0b2a072a03270b0a5b052a051a1b0b2a0a072b052b2a072a0a072b052b2a072a0b0a5a073a0727230 box30328_11_gram158_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5 box30328_11_gram158_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071 box30328_11_gram158_run64_eq (box30328_11_gram158_run96_eq)))

private def box30328_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram158_run96 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram158_left : Option (Grid 12) := box30328_11_gram158_leftRows.map Grid.ofRows
private theorem box30328_11_gram158_left_eq : splitChild? row30328Orientation.signs box30328_11_gram158_run96 0 0 0 5 (147729214248674) false = box30328_11_gram158_left := by decide +kernel

private def box30328_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram158_run96 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram158_right : Option (Grid 12) := box30328_11_gram158_rightRows.map Grid.ofRows
private theorem box30328_11_gram158_right_eq : splitChild? row30328Orientation.signs box30328_11_gram158_run96 0 0 0 5 (147729214248674) true = box30328_11_gram158_right := by decide +kernel

private def box30328_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram158_left.bind (run row30328Orientation.signs 10 0x80b686738073637260728762b052b07186a072a0))).map Grid.toRows)
private def box30328_11_gram159_run0 : Option (Grid 12) := box30328_11_gram159_run0Rows.map Grid.ofRows
private theorem box30328_11_gram159_run0_eq : (box30328_11_gram158_left.bind (run row30328Orientation.signs 10 0x80b686738073637260728762b052b07186a072a0)) = box30328_11_gram159_run0 := by decide +kernel

private theorem box30328_11_gram159_run : box30328_11_gram158_left.bind (run row30328Orientation.signs 10 0x80b686738073637260728762b052b07186a072a0) = box30328_11_gram159_run0 :=
  box30328_11_gram159_run0_eq

def box30328_11_gram159 : Tree 12 := .close 10 0x80b686738073637260728762b052b07186a072a0
private theorem box30328_11_gram159_checked : box30328_11_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram159_run (by decide +kernel)

private def box30328_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram158_right.bind (run row30328Orientation.signs 14 0x80b66085658380736572637260728762b07186a072a032a065205310))).map Grid.toRows)
private def box30328_11_gram160_run0 : Option (Grid 12) := box30328_11_gram160_run0Rows.map Grid.ofRows
private theorem box30328_11_gram160_run0_eq : (box30328_11_gram158_right.bind (run row30328Orientation.signs 14 0x80b66085658380736572637260728762b07186a072a032a065205310)) = box30328_11_gram160_run0 := by decide +kernel

private theorem box30328_11_gram160_run : box30328_11_gram158_right.bind (run row30328Orientation.signs 14 0x80b66085658380736572637260728762b07186a072a032a065205310) = box30328_11_gram160_run0 :=
  box30328_11_gram160_run0_eq

def box30328_11_gram160 : Tree 12 := .close 14 0x80b66085658380736572637260728762b07186a072a032a065205310
private theorem box30328_11_gram160_checked : box30328_11_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram160_run (by decide +kernel)

def box30328_11_gram158 : Tree 12 := .split 104 0x63b882b6a2b5b1a5b275a8538253a672a0726072a05172a032a08670a8b7a17582a382738073a8538753a253a372a0726072a051a1b071b072a053103210317072b571a5a1723172a072b052b271b071a051a1b071b072a032a0713072b571a5b073a3723172a072b052a051a1b0b3a0b2a072a0327072b571a5b073a372a072b052a051a1b0b3a0b2a072a0712072b5b073b052a051a1b0b3a0b2a0b0a5a372a072b052a051a1b0b2a072a03270b0a5b052a051a1b0b2a0a072b052b2a072a0a072b052b2a072a0b0a5a073a0727230 0 5 (147729214248674) box30328_11_gram159 box30328_11_gram160
private theorem box30328_11_gram158_checked : box30328_11_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram158_run box30328_11_gram158_left_eq box30328_11_gram158_right_eq box30328_11_gram159_checked box30328_11_gram160_checked

def box30328_11_gram156 : Tree 12 := .split 10 0x72a0a0b571a5b052a051a8b772b5a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram157 box30328_11_gram158
private theorem box30328_11_gram156_checked : box30328_11_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram156_run box30328_11_gram156_left_eq box30328_11_gram156_right_eq box30328_11_gram157_checked box30328_11_gram158_checked

private def box30328_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram155_right.bind (run row30328Orientation.signs 4 0xb052b3a7b2a5ba75))).map Grid.toRows)
private def box30328_11_gram161_run0 : Option (Grid 12) := box30328_11_gram161_run0Rows.map Grid.ofRows
private theorem box30328_11_gram161_run0_eq : (box30328_11_gram155_right.bind (run row30328Orientation.signs 4 0xb052b3a7b2a5ba75)) = box30328_11_gram161_run0 := by decide +kernel

private theorem box30328_11_gram161_run : box30328_11_gram155_right.bind (run row30328Orientation.signs 4 0xb052b3a7b2a5ba75) = box30328_11_gram161_run0 :=
  box30328_11_gram161_run0_eq

private def box30328_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram161_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram161_left : Option (Grid 12) := box30328_11_gram161_leftRows.map Grid.ofRows
private theorem box30328_11_gram161_left_eq : splitChild? row30328Orientation.signs box30328_11_gram161_run0 0 0 0 7 (101108986783525) false = box30328_11_gram161_left := by decide +kernel

private def box30328_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram161_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram161_right : Option (Grid 12) := box30328_11_gram161_rightRows.map Grid.ofRows
private theorem box30328_11_gram161_right_eq : splitChild? row30328Orientation.signs box30328_11_gram161_run0 0 0 0 7 (101108986783525) true = box30328_11_gram161_right := by decide +kernel

private def box30328_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram161_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b052b210b0a7))).map Grid.toRows)
private def box30328_11_gram162_run0 : Option (Grid 12) := box30328_11_gram162_run0Rows.map Grid.ofRows
private theorem box30328_11_gram162_run0_eq : (box30328_11_gram161_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b052b210b0a7)) = box30328_11_gram162_run0 := by decide +kernel

private theorem box30328_11_gram162_run : box30328_11_gram161_left.bind (run row30328Orientation.signs 8 0x70a5a075a051a120a0b7b052b210b0a7) = box30328_11_gram162_run0 :=
  box30328_11_gram162_run0_eq

def box30328_11_gram162 : Tree 12 := .close 8 0x70a5a075a051a120a0b7b052b210b0a7
private theorem box30328_11_gram162_checked : box30328_11_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram162_run (by decide +kernel)

private def box30328_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram161_right.bind (run row30328Orientation.signs 22 0x763063b886756572607272a0b370a0b7b0a7a2b572b5b052a051a1b0b3a0b2a0a370a0b7b052b210b0a7a073))).map Grid.toRows)
private def box30328_11_gram163_run0 : Option (Grid 12) := box30328_11_gram163_run0Rows.map Grid.ofRows
private theorem box30328_11_gram163_run0_eq : (box30328_11_gram161_right.bind (run row30328Orientation.signs 22 0x763063b886756572607272a0b370a0b7b0a7a2b572b5b052a051a1b0b3a0b2a0a370a0b7b052b210b0a7a073)) = box30328_11_gram163_run0 := by decide +kernel

private theorem box30328_11_gram163_run : box30328_11_gram161_right.bind (run row30328Orientation.signs 22 0x763063b886756572607272a0b370a0b7b0a7a2b572b5b052a051a1b0b3a0b2a0a370a0b7b052b210b0a7a073) = box30328_11_gram163_run0 :=
  box30328_11_gram163_run0_eq

def box30328_11_gram163 : Tree 12 := .close 22 0x763063b886756572607272a0b370a0b7b0a7a2b572b5b052a051a1b0b3a0b2a0a370a0b7b052b210b0a7a073
private theorem box30328_11_gram163_checked : box30328_11_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram163_run (by decide +kernel)

def box30328_11_gram161 : Tree 12 := .split 4 0xb052b3a7b2a5ba75 0 7 (101108986783525) box30328_11_gram162 box30328_11_gram163
private theorem box30328_11_gram161_checked : box30328_11_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram161_run box30328_11_gram161_left_eq box30328_11_gram161_right_eq box30328_11_gram162_checked box30328_11_gram163_checked

def box30328_11_gram155 : Tree 12 := .split 1 0x2150 5 7 (-139553239845029) box30328_11_gram156 box30328_11_gram161
private theorem box30328_11_gram155_checked : box30328_11_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram155_run box30328_11_gram155_left_eq box30328_11_gram155_right_eq box30328_11_gram156_checked box30328_11_gram161_checked

def box30328_11_gram151 : Tree 12 := .split 1 0xa073 0 5 (136074157382387) box30328_11_gram152 box30328_11_gram155
private theorem box30328_11_gram151_checked : box30328_11_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram151_run box30328_11_gram151_left_eq box30328_11_gram151_right_eq box30328_11_gram152_checked box30328_11_gram155_checked

def box30328_11_gram143 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 7 (89453929917238) box30328_11_gram144 box30328_11_gram151
theorem box30328_11_gram143_checked : box30328_11_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram143_run box30328_11_gram143_left_eq box30328_11_gram143_right_eq box30328_11_gram144_checked box30328_11_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
