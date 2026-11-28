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
private theorem box30328_29_gram390_run : box30328_29_gram389_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram389_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram389_left

private def box30328_29_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram389_left 0 0 0 5 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram390_left : Option (Grid 12) := box30328_29_gram390_leftRows.map Grid.ofRows
private theorem box30328_29_gram390_left_eq : splitChild? row30328Orientation.signs box30328_29_gram389_left 0 0 0 5 (141828560338006) false = box30328_29_gram390_left := by decide +kernel

private def box30328_29_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram389_left 0 0 0 5 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram390_right : Option (Grid 12) := box30328_29_gram390_rightRows.map Grid.ofRows
private theorem box30328_29_gram390_right_eq : splitChild? row30328Orientation.signs box30328_29_gram389_left 0 0 0 5 (141828560338006) true = box30328_29_gram390_right := by decide +kernel

private def box30328_29_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram390_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram391_run0 : Option (Grid 12) := box30328_29_gram391_run0Rows.map Grid.ofRows
private theorem box30328_29_gram391_run0_eq : (box30328_29_gram390_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram391_run0 := by decide +kernel

private theorem box30328_29_gram391_run : box30328_29_gram390_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram391_run0 :=
  box30328_29_gram391_run0_eq

private def box30328_29_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram391_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram391_left : Option (Grid 12) := box30328_29_gram391_leftRows.map Grid.ofRows
private theorem box30328_29_gram391_left_eq : splitChild? row30328Orientation.signs box30328_29_gram391_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram391_left := by decide +kernel

private def box30328_29_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram391_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram391_right : Option (Grid 12) := box30328_29_gram391_rightRows.map Grid.ofRows
private theorem box30328_29_gram391_right_eq : splitChild? row30328Orientation.signs box30328_29_gram391_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram391_right := by decide +kernel

private def box30328_29_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram391_left.bind (run row30328Orientation.signs 32 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a17587656572a372a072b052b071a051b2a03270a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram392_run0 : Option (Grid 12) := box30328_29_gram392_run0Rows.map Grid.ofRows
private theorem box30328_29_gram392_run0_eq : (box30328_29_gram391_left.bind (run row30328Orientation.signs 32 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a17587656572a372a072b052b071a051b2a03270a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_29_gram392_run0 := by decide +kernel

private def box30328_29_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram392_run0.bind (run row30328Orientation.signs 32 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a175))).map Grid.toRows)
private def box30328_29_gram392_run32 : Option (Grid 12) := box30328_29_gram392_run32Rows.map Grid.ofRows
private theorem box30328_29_gram392_run32_eq : (box30328_29_gram392_run0.bind (run row30328Orientation.signs 32 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a175)) = box30328_29_gram392_run32 := by decide +kernel

private def box30328_29_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram392_run32.bind (run row30328Orientation.signs 24 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b7))).map Grid.toRows)
private def box30328_29_gram392_run64 : Option (Grid 12) := box30328_29_gram392_run64Rows.map Grid.ofRows
private theorem box30328_29_gram392_run64_eq : (box30328_29_gram392_run32.bind (run row30328Orientation.signs 24 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b7)) = box30328_29_gram392_run64 := by decide +kernel

private theorem box30328_29_gram392_run : box30328_29_gram391_left.bind (run row30328Orientation.signs 88 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a17587656572a372a072b052b071a051b2a03270a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_29_gram392_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a17587656572a372a072b052b071a051b2a03270a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_29_gram392_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a175 box30328_29_gram392_run32_eq (box30328_29_gram392_run64_eq))

def box30328_29_gram392 : Tree 12 := .close 88 0x658385735382857287526352873285326532657063b86587827686538253637260528732653272a05320321063b853b782b6a2b5b2758653637265b053a072a032a0b370317063b853b731b7867363a2a3726372a0726072b07171b0b3a072a032a0ba70a2b572b5b1a571a5b275a17587656572a372a072b052b071a051b2a03270a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_29_gram392_checked : box30328_29_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram391_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram392_run (by decide +kernel)

private def box30328_29_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram391_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75))).map Grid.toRows)
private def box30328_29_gram393_run0 : Option (Grid 12) := box30328_29_gram393_run0Rows.map Grid.ofRows
private theorem box30328_29_gram393_run0_eq : (box30328_29_gram391_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75)) = box30328_29_gram393_run0 := by decide +kernel

private theorem box30328_29_gram393_run : box30328_29_gram391_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75) = box30328_29_gram393_run0 :=
  box30328_29_gram393_run0_eq

def box30328_29_gram393 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75
private theorem box30328_29_gram393_checked : box30328_29_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram393_run (by decide +kernel)

def box30328_29_gram391 : Tree 12 := .split 1 0x2150 5 7 (-149416916714766) box30328_29_gram392 box30328_29_gram393
private theorem box30328_29_gram391_checked : box30328_29_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram391_run box30328_29_gram391_left_eq box30328_29_gram391_right_eq box30328_29_gram392_checked box30328_29_gram393_checked

private def box30328_29_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram390_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram394_run0 : Option (Grid 12) := box30328_29_gram394_run0Rows.map Grid.ofRows
private theorem box30328_29_gram394_run0_eq : (box30328_29_gram390_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram394_run0 := by decide +kernel

private theorem box30328_29_gram394_run : box30328_29_gram390_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram394_run0 :=
  box30328_29_gram394_run0_eq

private def box30328_29_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram394_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram394_left : Option (Grid 12) := box30328_29_gram394_leftRows.map Grid.ofRows
private theorem box30328_29_gram394_left_eq : splitChild? row30328Orientation.signs box30328_29_gram394_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram394_left := by decide +kernel

private def box30328_29_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram394_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram394_right : Option (Grid 12) := box30328_29_gram394_rightRows.map Grid.ofRows
private theorem box30328_29_gram394_right_eq : splitChild? row30328Orientation.signs box30328_29_gram394_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram394_right := by decide +kernel

private def box30328_29_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram394_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram395_run0 : Option (Grid 12) := box30328_29_gram395_run0Rows.map Grid.ofRows
private theorem box30328_29_gram395_run0_eq : (box30328_29_gram394_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram395_run0 := by decide +kernel

private theorem box30328_29_gram395_run : box30328_29_gram394_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram395_run0 :=
  box30328_29_gram395_run0_eq

private def box30328_29_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram395_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram395_left : Option (Grid 12) := box30328_29_gram395_leftRows.map Grid.ofRows
private theorem box30328_29_gram395_left_eq : splitChild? row30328Orientation.signs box30328_29_gram395_run0 0 0 0 5 (153078703905422) false = box30328_29_gram395_left := by decide +kernel

private def box30328_29_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram395_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram395_right : Option (Grid 12) := box30328_29_gram395_rightRows.map Grid.ofRows
private theorem box30328_29_gram395_right_eq : splitChild? row30328Orientation.signs box30328_29_gram395_run0 0 0 0 5 (153078703905422) true = box30328_29_gram395_right := by decide +kernel

private def box30328_29_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram395_left.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5a172b052b271a051a1b072a07120a0b7b0a772b571a5b052b271a051a1b072a07120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram396_run0 : Option (Grid 12) := box30328_29_gram396_run0Rows.map Grid.ofRows
private theorem box30328_29_gram396_run0_eq : (box30328_29_gram395_left.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5a172b052b271a051a1b072a07120a0b7b0a772b571a5b052b271a051a1b072a07120a0b5b0a5b052a0512150)) = box30328_29_gram396_run0 := by decide +kernel

private def box30328_29_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram396_run0.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172))).map Grid.toRows)
private def box30328_29_gram396_run32 : Option (Grid 12) := box30328_29_gram396_run32Rows.map Grid.ofRows
private theorem box30328_29_gram396_run32_eq : (box30328_29_gram396_run0.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172)) = box30328_29_gram396_run32 := by decide +kernel

private def box30328_29_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram396_run32.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5))).map Grid.toRows)
private def box30328_29_gram396_run64 : Option (Grid 12) := box30328_29_gram396_run64Rows.map Grid.ofRows
private theorem box30328_29_gram396_run64_eq : (box30328_29_gram396_run32.bind (run row30328Orientation.signs 32 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5)) = box30328_29_gram396_run64 := by decide +kernel

private def box30328_29_gram396_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram396_run64.bind (run row30328Orientation.signs 19 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b7))).map Grid.toRows)
private def box30328_29_gram396_run96 : Option (Grid 12) := box30328_29_gram396_run96Rows.map Grid.ofRows
private theorem box30328_29_gram396_run96_eq : (box30328_29_gram396_run64.bind (run row30328Orientation.signs 19 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b7)) = box30328_29_gram396_run96 := by decide +kernel

private theorem box30328_29_gram396_run : box30328_29_gram395_left.bind (run row30328Orientation.signs 115 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5a172b052b271a051a1b072a07120a0b7b0a772b571a5b052b271a051a1b072a07120a0b5b0a5b052a0512150) = box30328_29_gram396_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5a172b052b271a051a1b072a07120a0b7b0a772b571a5b052b271a051a1b072a07120a0b5b0a5b052a0512150 box30328_29_gram396_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172 box30328_29_gram396_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5 box30328_29_gram396_run64_eq (box30328_29_gram396_run96_eq)))

def box30328_29_gram396 : Tree 12 := .close 115 0x807387528052853272a08276a2b57285b275865382535382a0728732653272a0321063b831b782b6a2b5b1a5b275a175865382536572637271b072a0b3705310321063b831b7a2b5b1a5b275a1758673827363a26372a072b07171b072a032a0b3703170a2b5b1a5b275a17587656572a3723172a072b07165b071b0b3a072a032a0a2b5b1a5b275a175a372a0726072b071a05171b072a032a0a370a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5a172b052b271a051a1b072a07120a0b7b0a772b571a5b052b271a051a1b072a07120a0b5b0a5b052a0512150
private theorem box30328_29_gram396_checked : box30328_29_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram395_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram396_run (by decide +kernel)

private def box30328_29_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram395_right.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052b271b071a051a1b071b072a03270712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram397_run0 : Option (Grid 12) := box30328_29_gram397_run0Rows.map Grid.ofRows
private theorem box30328_29_gram397_run0_eq : (box30328_29_gram395_right.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052b271b071a051a1b071b072a03270712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_29_gram397_run0 := by decide +kernel

private def box30328_29_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram397_run0.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052))).map Grid.toRows)
private def box30328_29_gram397_run32 : Option (Grid 12) := box30328_29_gram397_run32Rows.map Grid.ofRows
private theorem box30328_29_gram397_run32_eq : (box30328_29_gram397_run0.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052)) = box30328_29_gram397_run32 := by decide +kernel

private def box30328_29_gram397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram397_run32.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0))).map Grid.toRows)
private def box30328_29_gram397_run64 : Option (Grid 12) := box30328_29_gram397_run64Rows.map Grid.ofRows
private theorem box30328_29_gram397_run64_eq : (box30328_29_gram397_run32.bind (run row30328Orientation.signs 32 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0)) = box30328_29_gram397_run64 := by decide +kernel

private def box30328_29_gram397_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram397_run64.bind (run row30328Orientation.signs 2 0x82738753))).map Grid.toRows)
private def box30328_29_gram397_run96 : Option (Grid 12) := box30328_29_gram397_run96Rows.map Grid.ofRows
private theorem box30328_29_gram397_run96_eq : (box30328_29_gram397_run64.bind (run row30328Orientation.signs 2 0x82738753)) = box30328_29_gram397_run96 := by decide +kernel

private theorem box30328_29_gram397_run : box30328_29_gram395_right.bind (run row30328Orientation.signs 98 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052b271b071a051a1b071b072a03270712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_29_gram397_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052b271b071a051a1b071b072a03270712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_29_gram397_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052 box30328_29_gram397_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0 box30328_29_gram397_run64_eq (box30328_29_gram397_run96_eq)))

private def box30328_29_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram397_run96 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram397_left : Option (Grid 12) := box30328_29_gram397_leftRows.map Grid.ofRows
private theorem box30328_29_gram397_left_eq : splitChild? row30328Orientation.signs box30328_29_gram397_run96 0 0 0 7 (85577842500922) false = box30328_29_gram397_left := by decide +kernel

private def box30328_29_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram397_run96 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram397_right : Option (Grid 12) := box30328_29_gram397_rightRows.map Grid.ofRows
private theorem box30328_29_gram397_right_eq : splitChild? row30328Orientation.signs box30328_29_gram397_run96 0 0 0 7 (85577842500922) true = box30328_29_gram397_right := by decide +kernel

private def box30328_29_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram397_left.bind (run row30328Orientation.signs 32 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572a072a051a1b071b072a0ba70b3706370b3105310321063b8a2b5b1a5b275a17582a38673a853a372a0726072b052b271b07171b0b3a072a0ba70637031707120))).map Grid.toRows)
private def box30328_29_gram398_run0 : Option (Grid 12) := box30328_29_gram398_run0Rows.map Grid.ofRows
private theorem box30328_29_gram398_run0_eq : (box30328_29_gram397_left.bind (run row30328Orientation.signs 32 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572a072a051a1b071b072a0ba70b3706370b3105310321063b8a2b5b1a5b275a17582a38673a853a372a0726072b052b271b07171b0b3a072a0ba70637031707120)) = box30328_29_gram398_run0 := by decide +kernel

private def box30328_29_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram398_run0.bind (run row30328Orientation.signs 18 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572))).map Grid.toRows)
private def box30328_29_gram398_run32 : Option (Grid 12) := box30328_29_gram398_run32Rows.map Grid.ofRows
private theorem box30328_29_gram398_run32_eq : (box30328_29_gram398_run0.bind (run row30328Orientation.signs 18 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572)) = box30328_29_gram398_run32 := by decide +kernel

private theorem box30328_29_gram398_run : box30328_29_gram397_left.bind (run row30328Orientation.signs 50 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572a072a051a1b071b072a0ba70b3706370b3105310321063b8a2b5b1a5b275a17582a38673a853a372a0726072b052b271b07171b0b3a072a0ba70637031707120) = box30328_29_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572a072a051a1b071b072a0ba70b3706370b3105310321063b8a2b5b1a5b275a17582a38673a853a372a0726072b052b271b07171b0b3a072a0ba70637031707120 box30328_29_gram398_run0_eq (box30328_29_gram398_run32_eq)

def box30328_29_gram398 : Tree 12 := .close 50 0x85635382637276328532653272a0321063b831b782b6a2b5b1a5b275a175865382536572a072a051a1b071b072a0ba70b3706370b3105310321063b8a2b5b1a5b275a17582a38673a853a372a0726072b052b271b07171b0b3a072a0ba70637031707120
private theorem box30328_29_gram398_checked : box30328_29_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram398_run (by decide +kernel)

private def box30328_29_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram397_right.bind (run row30328Orientation.signs 32 0x875287307286827672858073825353828672876280528732853282b686728732873082b680b686738753825382a05310321063b886738073a85363a2b37063703170))).map Grid.toRows)
private def box30328_29_gram399_run0 : Option (Grid 12) := box30328_29_gram399_run0Rows.map Grid.ofRows
private theorem box30328_29_gram399_run0_eq : (box30328_29_gram397_right.bind (run row30328Orientation.signs 32 0x875287307286827672858073825353828672876280528732853282b686728732873082b680b686738753825382a05310321063b886738073a85363a2b37063703170)) = box30328_29_gram399_run0 := by decide +kernel

private def box30328_29_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram399_run0.bind (run row30328Orientation.signs 1 0x8752))).map Grid.toRows)
private def box30328_29_gram399_run32 : Option (Grid 12) := box30328_29_gram399_run32Rows.map Grid.ofRows
private theorem box30328_29_gram399_run32_eq : (box30328_29_gram399_run0.bind (run row30328Orientation.signs 1 0x8752)) = box30328_29_gram399_run32 := by decide +kernel

private theorem box30328_29_gram399_run : box30328_29_gram397_right.bind (run row30328Orientation.signs 33 0x875287307286827672858073825353828672876280528732853282b686728732873082b680b686738753825382a05310321063b886738073a85363a2b37063703170) = box30328_29_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x875287307286827672858073825353828672876280528732853282b686728732873082b680b686738753825382a05310321063b886738073a85363a2b37063703170 box30328_29_gram399_run0_eq (box30328_29_gram399_run32_eq)

def box30328_29_gram399 : Tree 12 := .close 33 0x875287307286827672858073825353828672876280528732853282b686728732873082b680b686738753825382a05310321063b886738073a85363a2b37063703170
private theorem box30328_29_gram399_checked : box30328_29_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram399_run (by decide +kernel)

def box30328_29_gram397 : Tree 12 := .split 98 0x82738753b3a053103210a8b73170a3723172a072a05171b072a032a0a2b5b1a5b275a175a37272a032a0a2b5b275a372a0726072b052b271b071a05187b071b072a032a0a2b5b1a5b275a175a372a072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a0327072b571a56372a172a072b052b271b071a051a1b071b072a03270712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (85577842500922) box30328_29_gram398 box30328_29_gram399
private theorem box30328_29_gram397_checked : box30328_29_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram397_run box30328_29_gram397_left_eq box30328_29_gram397_right_eq box30328_29_gram398_checked box30328_29_gram399_checked

def box30328_29_gram395 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (153078703905422) box30328_29_gram396 box30328_29_gram397
private theorem box30328_29_gram395_checked : box30328_29_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram395_run box30328_29_gram395_left_eq box30328_29_gram395_right_eq box30328_29_gram396_checked box30328_29_gram397_checked

private def box30328_29_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram394_right.bind (run row30328Orientation.signs 32 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572b052a051a1b071b0b2a072a0b052a051a1b0b2a0a0b7b0a7b052a051a1207120a0b7b2a672b5a672b0527210b2a672a672b571a5a051a6b7b3a7b2a6a1b5ba75))).map Grid.toRows)
private def box30328_29_gram400_run0 : Option (Grid 12) := box30328_29_gram400_run0Rows.map Grid.ofRows
private theorem box30328_29_gram400_run0_eq : (box30328_29_gram394_right.bind (run row30328Orientation.signs 32 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572b052a051a1b071b0b2a072a0b052a051a1b0b2a0a0b7b0a7b052a051a1207120a0b7b2a672b5a672b0527210b2a672a672b571a5a051a6b7b3a7b2a6a1b5ba75)) = box30328_29_gram400_run0 := by decide +kernel

private def box30328_29_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram400_run0.bind (run row30328Orientation.signs 32 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572))).map Grid.toRows)
private def box30328_29_gram400_run32 : Option (Grid 12) := box30328_29_gram400_run32Rows.map Grid.ofRows
private theorem box30328_29_gram400_run32_eq : (box30328_29_gram400_run0.bind (run row30328Orientation.signs 32 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572)) = box30328_29_gram400_run32 := by decide +kernel

private def box30328_29_gram400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram400_run32.bind (run row30328Orientation.signs 25 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b3105310))).map Grid.toRows)
private def box30328_29_gram400_run64 : Option (Grid 12) := box30328_29_gram400_run64Rows.map Grid.ofRows
private theorem box30328_29_gram400_run64_eq : (box30328_29_gram400_run32.bind (run row30328Orientation.signs 25 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b3105310)) = box30328_29_gram400_run64 := by decide +kernel

private theorem box30328_29_gram400_run : box30328_29_gram394_right.bind (run row30328Orientation.signs 89 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572b052a051a1b071b0b2a072a0b052a051a1b0b2a0a0b7b0a7b052a051a1207120a0b7b2a672b5a672b0527210b2a672a672b571a5a051a6b7b3a7b2a6a1b5ba75) = box30328_29_gram400_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572b052a051a1b071b0b2a072a0b052a051a1b0b2a0a0b7b0a7b052a051a1207120a0b7b2a672b5a672b0527210b2a672a672b571a5a051a6b7b3a7b2a6a1b5ba75 box30328_29_gram400_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572 box30328_29_gram400_run32_eq (box30328_29_gram400_run64_eq))

def box30328_29_gram400 : Tree 12 := .close 89 0x765353825372653282a072a032a063b8a8b7a3b7a0b782b6876586738073657263725372b05272a032a0b3708730b310531063b8a0b7b0a780b6a2b58675b275876580736572a37231726072b052b071a05171b0b3a072a032a0ba70a370a0b7a2b572b5b1a571a58675b275a17587656572b052a051a1b071b0b2a072a0b052a051a1b0b2a0a0b7b0a7b052a051a1207120a0b7b2a672b5a672b0527210b2a672a672b571a5a051a6b7b3a7b2a6a1b5ba75
private theorem box30328_29_gram400_checked : box30328_29_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram394_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram400_run (by decide +kernel)

def box30328_29_gram394 : Tree 12 := .split 1 0x2150 5 7 (-149416916714766) box30328_29_gram395 box30328_29_gram400
private theorem box30328_29_gram394_checked : box30328_29_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram394_run box30328_29_gram394_left_eq box30328_29_gram394_right_eq box30328_29_gram395_checked box30328_29_gram400_checked

def box30328_29_gram390 : Tree 12 := .split 0 0x0 0 5 (141828560338006) box30328_29_gram391 box30328_29_gram394
theorem box30328_29_gram390_checked : box30328_29_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram390_run box30328_29_gram390_left_eq box30328_29_gram390_right_eq box30328_29_gram391_checked box30328_29_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
