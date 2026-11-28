module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram394_run : box30328_23_gram393_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram393_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram393_left

private def box30328_23_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram393_left 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram394_left : Option (Grid 12) := box30328_23_gram394_leftRows.map Grid.ofRows
private theorem box30328_23_gram394_left_eq : splitChild? row30328Orientation.signs box30328_23_gram393_left 0 0 5 7 (-145926923221783) false = box30328_23_gram394_left := by decide +kernel

private def box30328_23_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram393_left 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram394_right : Option (Grid 12) := box30328_23_gram394_rightRows.map Grid.ofRows
private theorem box30328_23_gram394_right_eq : splitChild? row30328Orientation.signs box30328_23_gram393_left 0 0 5 7 (-145926923221783) true = box30328_23_gram394_right := by decide +kernel

private def box30328_23_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram394_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_23_gram395_run0 : Option (Grid 12) := box30328_23_gram395_run0Rows.map Grid.ofRows
private theorem box30328_23_gram395_run0_eq : (box30328_23_gram394_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_23_gram395_run0 := by decide +kernel

private theorem box30328_23_gram395_run : box30328_23_gram394_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_23_gram395_run0 :=
  box30328_23_gram395_run0_eq

private def box30328_23_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram395_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram395_left : Option (Grid 12) := box30328_23_gram395_leftRows.map Grid.ofRows
private theorem box30328_23_gram395_left_eq : splitChild? row30328Orientation.signs box30328_23_gram395_run0 0 0 0 5 (174062497049348) false = box30328_23_gram395_left := by decide +kernel

private def box30328_23_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram395_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram395_right : Option (Grid 12) := box30328_23_gram395_rightRows.map Grid.ofRows
private theorem box30328_23_gram395_right_eq : splitChild? row30328Orientation.signs box30328_23_gram395_run0 0 0 0 5 (174062497049348) true = box30328_23_gram395_right := by decide +kernel

private def box30328_23_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram395_left.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5b0a56372a172b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_23_gram396_run0 : Option (Grid 12) := box30328_23_gram396_run0Rows.map Grid.ofRows
private theorem box30328_23_gram396_run0_eq : (box30328_23_gram395_left.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5b0a56372a172b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150)) = box30328_23_gram396_run0 := by decide +kernel

private def box30328_23_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_run0.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5))).map Grid.toRows)
private def box30328_23_gram396_run32 : Option (Grid 12) := box30328_23_gram396_run32Rows.map Grid.ofRows
private theorem box30328_23_gram396_run32_eq : (box30328_23_gram396_run0.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5)) = box30328_23_gram396_run32 := by decide +kernel

private def box30328_23_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_run32.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5))).map Grid.toRows)
private def box30328_23_gram396_run64 : Option (Grid 12) := box30328_23_gram396_run64Rows.map Grid.ofRows
private theorem box30328_23_gram396_run64_eq : (box30328_23_gram396_run32.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5)) = box30328_23_gram396_run64 := by decide +kernel

private def box30328_23_gram396_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_run64.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a0))).map Grid.toRows)
private def box30328_23_gram396_run96 : Option (Grid 12) := box30328_23_gram396_run96Rows.map Grid.ofRows
private theorem box30328_23_gram396_run96_eq : (box30328_23_gram396_run64.bind (run row30328Orientation.signs 32 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a0)) = box30328_23_gram396_run96 := by decide +kernel

private def box30328_23_gram396_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_run96.bind (run row30328Orientation.signs 20 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a5))).map Grid.toRows)
private def box30328_23_gram396_run128 : Option (Grid 12) := box30328_23_gram396_run128Rows.map Grid.ofRows
private theorem box30328_23_gram396_run128_eq : (box30328_23_gram396_run96.bind (run row30328Orientation.signs 20 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a5)) = box30328_23_gram396_run128 := by decide +kernel

private theorem box30328_23_gram396_run : box30328_23_gram395_left.bind (run row30328Orientation.signs 148 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5b0a56372a172b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150) = box30328_23_gram396_run128 :=
  run_from_eq row30328Orientation.signs 32 116 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5b0a56372a172b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 box30328_23_gram396_run0_eq (run_from_eq row30328Orientation.signs 32 84 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5 box30328_23_gram396_run32_eq (run_from_eq row30328Orientation.signs 32 52 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5 box30328_23_gram396_run64_eq (run_from_eq row30328Orientation.signs 32 20 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a0 box30328_23_gram396_run96_eq (box30328_23_gram396_run128_eq))))

private def box30328_23_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram396_run128 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram396_left : Option (Grid 12) := box30328_23_gram396_leftRows.map Grid.ofRows
private theorem box30328_23_gram396_left_eq : splitChild? row30328Orientation.signs box30328_23_gram396_run128 0 0 0 7 (82972851789725) false = box30328_23_gram396_left := by decide +kernel

private def box30328_23_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram396_run128 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram396_right : Option (Grid 12) := box30328_23_gram396_rightRows.map Grid.ofRows
private theorem box30328_23_gram396_right_eq : splitChild? row30328Orientation.signs box30328_23_gram396_run128 0 0 0 7 (82972851789725) true = box30328_23_gram396_right := by decide +kernel

private def box30328_23_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_left.bind (run row30328Orientation.signs 25 0x8563538285326532637076305310321063b831b782b6b1a5a1758253867260728752873271b072a032a0ba70b3703170b310))).map Grid.toRows)
private def box30328_23_gram397_run0 : Option (Grid 12) := box30328_23_gram397_run0Rows.map Grid.ofRows
private theorem box30328_23_gram397_run0_eq : (box30328_23_gram396_left.bind (run row30328Orientation.signs 25 0x8563538285326532637076305310321063b831b782b6b1a5a1758253867260728752873271b072a032a0ba70b3703170b310)) = box30328_23_gram397_run0 := by decide +kernel

private theorem box30328_23_gram397_run : box30328_23_gram396_left.bind (run row30328Orientation.signs 25 0x8563538285326532637076305310321063b831b782b6b1a5a1758253867260728752873271b072a032a0ba70b3703170b310) = box30328_23_gram397_run0 :=
  box30328_23_gram397_run0_eq

def box30328_23_gram397 : Tree 12 := .close 25 0x8563538285326532637076305310321063b831b782b6b1a5a1758253867260728752873271b072a032a0ba70b3703170b310
private theorem box30328_23_gram397_checked : box30328_23_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram396_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram397_run (by decide +kernel)

private def box30328_23_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram396_right.bind (run row30328Orientation.signs 14 0x658385635382853265325310321063b882b686728732b37063703170))).map Grid.toRows)
private def box30328_23_gram398_run0 : Option (Grid 12) := box30328_23_gram398_run0Rows.map Grid.ofRows
private theorem box30328_23_gram398_run0_eq : (box30328_23_gram396_right.bind (run row30328Orientation.signs 14 0x658385635382853265325310321063b882b686728732b37063703170)) = box30328_23_gram398_run0 := by decide +kernel

private theorem box30328_23_gram398_run : box30328_23_gram396_right.bind (run row30328Orientation.signs 14 0x658385635382853265325310321063b882b686728732b37063703170) = box30328_23_gram398_run0 :=
  box30328_23_gram398_run0_eq

def box30328_23_gram398 : Tree 12 := .close 14 0x658385635382853265325310321063b882b686728732b37063703170
private theorem box30328_23_gram398_checked : box30328_23_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram396_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram398_run (by decide +kernel)

def box30328_23_gram396 : Tree 12 := .split 148 0x82b6a2b5b1a5865382536572a372a172a072b052b271b071a05171b072a032a0637063b8a2b5b1a58673a372a172a0726072b052b271b071a05171b082a072a06370b31063b882b6a2b5b1a586738073a853875363a2a172a0726072b052b271b071a05171b072a06370b31053103210a8b7a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a03170a2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05172a03270a2b5a1b071b0b2a072a0652072b5b1a571a5a172a0726072b052b271b071a051a1b071b072a072b5a0b571a5b0a56372a172b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 0 7 (82972851789725) box30328_23_gram397 box30328_23_gram398
private theorem box30328_23_gram396_checked : box30328_23_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram396_run box30328_23_gram396_left_eq box30328_23_gram396_right_eq box30328_23_gram397_checked box30328_23_gram398_checked

private def box30328_23_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram395_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a12150))).map Grid.toRows)
private def box30328_23_gram399_run0 : Option (Grid 12) := box30328_23_gram399_run0Rows.map Grid.ofRows
private theorem box30328_23_gram399_run0_eq : (box30328_23_gram395_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a12150)) = box30328_23_gram399_run0 := by decide +kernel

private def box30328_23_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram399_run0.bind (run row30328Orientation.signs 10 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052))).map Grid.toRows)
private def box30328_23_gram399_run32 : Option (Grid 12) := box30328_23_gram399_run32Rows.map Grid.ofRows
private theorem box30328_23_gram399_run32_eq : (box30328_23_gram399_run0.bind (run row30328Orientation.signs 10 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052)) = box30328_23_gram399_run32 := by decide +kernel

private theorem box30328_23_gram399_run : box30328_23_gram395_right.bind (run row30328Orientation.signs 42 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a12150) = box30328_23_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a12150 box30328_23_gram399_run0_eq (box30328_23_gram399_run32_eq)

private def box30328_23_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram399_run32 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram399_left : Option (Grid 12) := box30328_23_gram399_leftRows.map Grid.ofRows
private theorem box30328_23_gram399_left_eq : splitChild? row30328Orientation.signs box30328_23_gram399_run32 0 0 0 7 (82972851789725) false = box30328_23_gram399_left := by decide +kernel

private def box30328_23_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram399_run32 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram399_right : Option (Grid 12) := box30328_23_gram399_rightRows.map Grid.ofRows
private theorem box30328_23_gram399_right_eq : splitChild? row30328Orientation.signs box30328_23_gram399_run32 0 0 0 7 (82972851789725) true = box30328_23_gram399_right := by decide +kernel

private def box30328_23_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram399_left.bind (run row30328Orientation.signs 32 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b3105310321063b8a2b58673a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_23_gram400_run0 : Option (Grid 12) := box30328_23_gram400_run0Rows.map Grid.ofRows
private theorem box30328_23_gram400_run0_eq : (box30328_23_gram399_left.bind (run row30328Orientation.signs 32 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b3105310321063b8a2b58673a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210)) = box30328_23_gram400_run0 := by decide +kernel

private def box30328_23_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram400_run0.bind (run row30328Orientation.signs 30 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b31053103210))).map Grid.toRows)
private def box30328_23_gram400_run32 : Option (Grid 12) := box30328_23_gram400_run32Rows.map Grid.ofRows
private theorem box30328_23_gram400_run32_eq : (box30328_23_gram400_run0.bind (run row30328Orientation.signs 30 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b31053103210)) = box30328_23_gram400_run32 := by decide +kernel

private theorem box30328_23_gram400_run : box30328_23_gram399_left.bind (run row30328Orientation.signs 62 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b3105310321063b8a2b58673a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210) = box30328_23_gram400_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b3105310321063b8a2b58673a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210 box30328_23_gram400_run0_eq (box30328_23_gram400_run32_eq)

def box30328_23_gram400 : Tree 12 := .close 62 0x53b7b3875386857676858675876587638653657287326532637087307630321063b882b680b6867382738753607272a0b37063703170b3105310321063b8a2b58673a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210
private theorem box30328_23_gram400_checked : box30328_23_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram399_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram400_run (by decide +kernel)

private def box30328_23_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram399_right.bind (run row30328Orientation.signs 8 0x317263703270a8b7607287b071b072a0))).map Grid.toRows)
private def box30328_23_gram401_run0 : Option (Grid 12) := box30328_23_gram401_run0Rows.map Grid.ofRows
private theorem box30328_23_gram401_run0_eq : (box30328_23_gram399_right.bind (run row30328Orientation.signs 8 0x317263703270a8b7607287b071b072a0)) = box30328_23_gram401_run0 := by decide +kernel

private theorem box30328_23_gram401_run : box30328_23_gram399_right.bind (run row30328Orientation.signs 8 0x317263703270a8b7607287b071b072a0) = box30328_23_gram401_run0 :=
  box30328_23_gram401_run0_eq

private def box30328_23_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram401_run0 0 0 5 7 (-156309288355104) false).map Grid.toRows)
private def box30328_23_gram401_left : Option (Grid 12) := box30328_23_gram401_leftRows.map Grid.ofRows
private theorem box30328_23_gram401_left_eq : splitChild? row30328Orientation.signs box30328_23_gram401_run0 0 0 5 7 (-156309288355104) false = box30328_23_gram401_left := by decide +kernel

private def box30328_23_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram401_run0 0 0 5 7 (-156309288355104) true).map Grid.toRows)
private def box30328_23_gram401_right : Option (Grid 12) := box30328_23_gram401_rightRows.map Grid.ofRows
private theorem box30328_23_gram401_right_eq : splitChild? row30328Orientation.signs box30328_23_gram401_run0 0 0 5 7 (-156309288355104) true = box30328_23_gram401_right := by decide +kernel

private def box30328_23_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram401_left.bind (run row30328Orientation.signs 32 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a586738073a8538753b3a26572a3726072b052b2a0637031705310321063b8b3a7a2b572b5a0b5b3a571a5b0a5ba7586738753a3726072b27153703270317072507150))).map Grid.toRows)
private def box30328_23_gram402_run0 : Option (Grid 12) := box30328_23_gram402_run0Rows.map Grid.ofRows
private theorem box30328_23_gram402_run0_eq : (box30328_23_gram401_left.bind (run row30328Orientation.signs 32 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a586738073a8538753b3a26572a3726072b052b2a0637031705310321063b8b3a7a2b572b5a0b5b3a571a5b0a5ba7586738753a3726072b27153703270317072507150)) = box30328_23_gram402_run0 := by decide +kernel

private def box30328_23_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram402_run0.bind (run row30328Orientation.signs 16 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a58673))).map Grid.toRows)
private def box30328_23_gram402_run32 : Option (Grid 12) := box30328_23_gram402_run32Rows.map Grid.ofRows
private theorem box30328_23_gram402_run32_eq : (box30328_23_gram402_run0.bind (run row30328Orientation.signs 16 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a58673)) = box30328_23_gram402_run32 := by decide +kernel

private theorem box30328_23_gram402_run : box30328_23_gram401_left.bind (run row30328Orientation.signs 48 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a586738073a8538753b3a26572a3726072b052b2a0637031705310321063b8b3a7a2b572b5a0b5b3a571a5b0a5ba7586738753a3726072b27153703270317072507150) = box30328_23_gram402_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a586738073a8538753b3a26572a3726072b052b2a0637031705310321063b8b3a7a2b572b5a0b5b3a571a5b0a5ba7586738753a3726072b27153703270317072507150 box30328_23_gram402_run0_eq (box30328_23_gram402_run32_eq)

def box30328_23_gram402 : Tree 12 := .close 48 0x8563865353828532653282a0637076305310321063b860b882b680b6b3a586738073a8538753b3a26572a3726072b052b2a0637031705310321063b8b3a7a2b572b5a0b5b3a571a5b0a5ba7586738753a3726072b27153703270317072507150
private theorem box30328_23_gram402_checked : box30328_23_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram401_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram402_run (by decide +kernel)

private def box30328_23_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram401_right.bind (run row30328Orientation.signs 32 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a072a063703170b310531063b882b6a2b5b1a58673b3a2a3723172a0726072b052b071a05187b0a1b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram403_run0 : Option (Grid 12) := box30328_23_gram403_run0Rows.map Grid.ofRows
private theorem box30328_23_gram403_run0_eq : (box30328_23_gram401_right.bind (run row30328Orientation.signs 32 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a072a063703170b310531063b882b6a2b5b1a58673b3a2a3723172a0726072b052b071a05187b0a1b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_23_gram403_run0 := by decide +kernel

private def box30328_23_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram403_run0.bind (run row30328Orientation.signs 28 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a0))).map Grid.toRows)
private def box30328_23_gram403_run32 : Option (Grid 12) := box30328_23_gram403_run32Rows.map Grid.ofRows
private theorem box30328_23_gram403_run32_eq : (box30328_23_gram403_run0.bind (run row30328Orientation.signs 28 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a0)) = box30328_23_gram403_run32 := by decide +kernel

private theorem box30328_23_gram403_run : box30328_23_gram401_right.bind (run row30328Orientation.signs 60 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a072a063703170b310531063b882b6a2b5b1a58673b3a2a3723172a0726072b052b071a05187b0a1b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_23_gram403_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a072a063703170b310531063b882b6a2b5b1a58673b3a2a3723172a0726072b052b071a05187b0a1b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_23_gram403_run0_eq (box30328_23_gram403_run32_eq)

def box30328_23_gram403 : Tree 12 := .close 60 0x865353826572853265326370763063b882b6b3a586738753825382a0b3706370b3105310321063b886738073a85387536072b052b071b2a072a063703170b310531063b882b6a2b5b1a58673b3a2a3723172a0726072b052b071a05187b0a1b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_23_gram403_checked : box30328_23_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram401_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram403_run (by decide +kernel)

def box30328_23_gram401 : Tree 12 := .split 8 0x317263703270a8b7607287b071b072a0 5 7 (-156309288355104) box30328_23_gram402 box30328_23_gram403
private theorem box30328_23_gram401_checked : box30328_23_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram399_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram401_run box30328_23_gram401_left_eq box30328_23_gram401_right_eq box30328_23_gram402_checked box30328_23_gram403_checked

def box30328_23_gram399 : Tree 12 := .split 42 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a12150 0 7 (82972851789725) box30328_23_gram400 box30328_23_gram401
private theorem box30328_23_gram399_checked : box30328_23_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram399_run box30328_23_gram399_left_eq box30328_23_gram399_right_eq box30328_23_gram400_checked box30328_23_gram401_checked

def box30328_23_gram395 : Tree 12 := .split 2 0xa1b5ba75 0 5 (174062497049348) box30328_23_gram396 box30328_23_gram399
private theorem box30328_23_gram395_checked : box30328_23_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram395_run box30328_23_gram395_left_eq box30328_23_gram395_right_eq box30328_23_gram396_checked box30328_23_gram399_checked

private def box30328_23_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram394_right.bind (run row30328Orientation.signs 6 0x72b572a0b2a6a0b5a6b7ba75))).map Grid.toRows)
private def box30328_23_gram404_run0 : Option (Grid 12) := box30328_23_gram404_run0Rows.map Grid.ofRows
private theorem box30328_23_gram404_run0_eq : (box30328_23_gram394_right.bind (run row30328Orientation.signs 6 0x72b572a0b2a6a0b5a6b7ba75)) = box30328_23_gram404_run0 := by decide +kernel

private theorem box30328_23_gram404_run : box30328_23_gram394_right.bind (run row30328Orientation.signs 6 0x72b572a0b2a6a0b5a6b7ba75) = box30328_23_gram404_run0 :=
  box30328_23_gram404_run0_eq

private def box30328_23_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram404_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram404_left : Option (Grid 12) := box30328_23_gram404_leftRows.map Grid.ofRows
private theorem box30328_23_gram404_left_eq : splitChild? row30328Orientation.signs box30328_23_gram404_run0 0 0 0 5 (174062497049348) false = box30328_23_gram404_left := by decide +kernel

private def box30328_23_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram404_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram404_right : Option (Grid 12) := box30328_23_gram404_rightRows.map Grid.ofRows
private theorem box30328_23_gram404_right_eq : splitChild? row30328Orientation.signs box30328_23_gram404_run0 0 0 0 5 (174062497049348) true = box30328_23_gram404_right := by decide +kernel

private def box30328_23_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram404_left.bind (run row30328Orientation.signs 32 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071a051327071207210a2b572b5b1a571a5a1756372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150))).map Grid.toRows)
private def box30328_23_gram405_run0 : Option (Grid 12) := box30328_23_gram405_run0Rows.map Grid.ofRows
private theorem box30328_23_gram405_run0_eq : (box30328_23_gram404_left.bind (run row30328Orientation.signs 32 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071a051327071207210a2b572b5b1a571a5a1756372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150)) = box30328_23_gram405_run0 := by decide +kernel

private def box30328_23_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram405_run0.bind (run row30328Orientation.signs 32 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071))).map Grid.toRows)
private def box30328_23_gram405_run32 : Option (Grid 12) := box30328_23_gram405_run32Rows.map Grid.ofRows
private theorem box30328_23_gram405_run32_eq : (box30328_23_gram405_run0.bind (run row30328Orientation.signs 32 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071)) = box30328_23_gram405_run32 := by decide +kernel

private def box30328_23_gram405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram405_run32.bind (run row30328Orientation.signs 17 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6))).map Grid.toRows)
private def box30328_23_gram405_run64 : Option (Grid 12) := box30328_23_gram405_run64Rows.map Grid.ofRows
private theorem box30328_23_gram405_run64_eq : (box30328_23_gram405_run32.bind (run row30328Orientation.signs 17 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6)) = box30328_23_gram405_run64 := by decide +kernel

private theorem box30328_23_gram405_run : box30328_23_gram404_left.bind (run row30328Orientation.signs 81 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071a051327071207210a2b572b5b1a571a5a1756372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150) = box30328_23_gram405_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071a051327071207210a2b572b5b1a571a5a1756372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150 box30328_23_gram405_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071 box30328_23_gram405_run32_eq (box30328_23_gram405_run64_eq))

def box30328_23_gram405 : Tree 12 := .close 81 0x85738563538285726372875287327632653282a072a032a0531063b8a8b7a3b782b6a2b5b27587658073865365725372a072a05172a032a0b37063703170b310531063b8b3a7a2b572b58675b275a17587656572a3723172a0726072b052b271b071a051327071207210a2b572b5b1a571a5a1756372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150
private theorem box30328_23_gram405_checked : box30328_23_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram404_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram405_run (by decide +kernel)

private def box30328_23_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram404_right.bind (run row30328Orientation.signs 5 0x72b571a5a152b2512150))).map Grid.toRows)
private def box30328_23_gram406_run0 : Option (Grid 12) := box30328_23_gram406_run0Rows.map Grid.ofRows
private theorem box30328_23_gram406_run0_eq : (box30328_23_gram404_right.bind (run row30328Orientation.signs 5 0x72b571a5a152b2512150)) = box30328_23_gram406_run0 := by decide +kernel

private theorem box30328_23_gram406_run : box30328_23_gram404_right.bind (run row30328Orientation.signs 5 0x72b571a5a152b2512150) = box30328_23_gram406_run0 :=
  box30328_23_gram406_run0_eq

private def box30328_23_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram406_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram406_left : Option (Grid 12) := box30328_23_gram406_leftRows.map Grid.ofRows
private theorem box30328_23_gram406_left_eq : splitChild? row30328Orientation.signs box30328_23_gram406_run0 0 0 0 7 (82972851789725) false = box30328_23_gram406_left := by decide +kernel

private def box30328_23_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram406_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram406_right : Option (Grid 12) := box30328_23_gram406_rightRows.map Grid.ofRows
private theorem box30328_23_gram406_right_eq : splitChild? row30328Orientation.signs box30328_23_gram406_run0 0 0 0 7 (82972851789725) true = box30328_23_gram406_right := by decide +kernel

private def box30328_23_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram406_left.bind (run row30328Orientation.signs 32 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b370637031707120b310721063b8b3a7a2b572b5b1a571a58675a17587656572a37231726072b052b271b07132707120721072b571a56372a172b052b271327071207210))).map Grid.toRows)
private def box30328_23_gram407_run0 : Option (Grid 12) := box30328_23_gram407_run0Rows.map Grid.ofRows
private theorem box30328_23_gram407_run0_eq : (box30328_23_gram406_left.bind (run row30328Orientation.signs 32 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b370637031707120b310721063b8b3a7a2b572b5b1a571a58675a17587656572a37231726072b052b271b07132707120721072b571a56372a172b052b271327071207210)) = box30328_23_gram407_run0 := by decide +kernel

private def box30328_23_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram407_run0.bind (run row30328Orientation.signs 26 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b3706370))).map Grid.toRows)
private def box30328_23_gram407_run32 : Option (Grid 12) := box30328_23_gram407_run32Rows.map Grid.ofRows
private theorem box30328_23_gram407_run32_eq : (box30328_23_gram407_run0.bind (run row30328Orientation.signs 26 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b3706370)) = box30328_23_gram407_run32 := by decide +kernel

private theorem box30328_23_gram407_run : box30328_23_gram406_left.bind (run row30328Orientation.signs 58 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b370637031707120b310721063b8b3a7a2b572b5b1a571a58675a17587656572a37231726072b052b271b07132707120721072b571a56372a172b052b271327071207210) = box30328_23_gram407_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b370637031707120b310721063b8b3a7a2b572b5b1a571a58675a17587656572a37231726072b052b271b07132707120721072b571a56372a172b052b271327071207210 box30328_23_gram407_run0_eq (box30328_23_gram407_run32_eq)

def box30328_23_gram407 : Tree 12 := .close 58 0x658386735382857287528732653282a072a032a0531063b8a8b7a3b782b680b6a2b5b2758765867380736572a072a051b370637031707120b310721063b8b3a7a2b572b5b1a571a58675a17587656572a37231726072b052b271b07132707120721072b571a56372a172b052b271327071207210
private theorem box30328_23_gram407_checked : box30328_23_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram406_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram407_run (by decide +kernel)

private def box30328_23_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram406_right.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b0a5a172b052b2a0712072b5a0b571a5a172b052b2a072a0712072b5a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a56372b052b2a03270a0b5b0a5b05272a0a0b5a073))).map Grid.toRows)
private def box30328_23_gram408_run0 : Option (Grid 12) := box30328_23_gram408_run0Rows.map Grid.ofRows
private theorem box30328_23_gram408_run0_eq : (box30328_23_gram406_right.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b0a5a172b052b2a0712072b5a0b571a5a172b052b2a072a0712072b5a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a56372b052b2a03270a0b5b0a5b05272a0a0b5a073)) = box30328_23_gram408_run0 := by decide +kernel

private def box30328_23_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram408_run0.bind (run row30328Orientation.signs 7 0x72b5a0b571a5b0a5a172b052b2a0))).map Grid.toRows)
private def box30328_23_gram408_run32 : Option (Grid 12) := box30328_23_gram408_run32Rows.map Grid.ofRows
private theorem box30328_23_gram408_run32_eq : (box30328_23_gram408_run0.bind (run row30328Orientation.signs 7 0x72b5a0b571a5b0a5a172b052b2a0)) = box30328_23_gram408_run32 := by decide +kernel

private theorem box30328_23_gram408_run : box30328_23_gram406_right.bind (run row30328Orientation.signs 39 0x72b5a0b571a5b0a5a172b052b2a0712072b5a0b571a5a172b052b2a072a0712072b5a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a56372b052b2a03270a0b5b0a5b05272a0a0b5a073) = box30328_23_gram408_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x72b5a0b571a5b0a5a172b052b2a0712072b5a0b571a5a172b052b2a072a0712072b5a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a56372b052b2a03270a0b5b0a5b05272a0a0b5a073 box30328_23_gram408_run0_eq (box30328_23_gram408_run32_eq)

private def box30328_23_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram408_run32 0 0 5 7 (-135544558088462) false).map Grid.toRows)
private def box30328_23_gram408_left : Option (Grid 12) := box30328_23_gram408_leftRows.map Grid.ofRows
private theorem box30328_23_gram408_left_eq : splitChild? row30328Orientation.signs box30328_23_gram408_run32 0 0 5 7 (-135544558088462) false = box30328_23_gram408_left := by decide +kernel

private def box30328_23_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram408_run32 0 0 5 7 (-135544558088462) true).map Grid.toRows)
private def box30328_23_gram408_right : Option (Grid 12) := box30328_23_gram408_rightRows.map Grid.ofRows
private theorem box30328_23_gram408_right_eq : splitChild? row30328Orientation.signs box30328_23_gram408_run32 0 0 5 7 (-135544558088462) true = box30328_23_gram408_right := by decide +kernel

private def box30328_23_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram408_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a17587658073a8536572a0726072b071a05187b03170b31053107210a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a1b0b2a0b3a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram409_run0 : Option (Grid 12) := box30328_23_gram409_run0Rows.map Grid.ofRows
private theorem box30328_23_gram409_run0_eq : (box30328_23_gram408_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a17587658073a8536572a0726072b071a05187b03170b31053107210a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a1b0b2a0b3a7a0b5b0a5ba75)) = box30328_23_gram409_run0 := by decide +kernel

private def box30328_23_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram409_run0.bind (run row30328Orientation.signs 23 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a1758765))).map Grid.toRows)
private def box30328_23_gram409_run32 : Option (Grid 12) := box30328_23_gram409_run32Rows.map Grid.ofRows
private theorem box30328_23_gram409_run32_eq : (box30328_23_gram409_run0.bind (run row30328Orientation.signs 23 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a1758765)) = box30328_23_gram409_run32 := by decide +kernel

private theorem box30328_23_gram409_run : box30328_23_gram408_left.bind (run row30328Orientation.signs 55 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a17587658073a8536572a0726072b071a05187b03170b31053107210a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a1b0b2a0b3a7a0b5b0a5ba75) = box30328_23_gram409_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a17587658073a8536572a0726072b071a05187b03170b31053107210a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a1b0b2a0b3a7a0b5b0a5ba75 box30328_23_gram409_run0_eq (box30328_23_gram409_run32_eq)

def box30328_23_gram409 : Tree 12 := .close 55 0x76535382653263b882b6b3a58653825382a0b3706370b3105310321063b8a8b782b6a2b5b1a58675b275a17587658073a8536572a0726072b071a05187b03170b31053107210a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a1b0b2a0b3a7a0b5b0a5ba75
private theorem box30328_23_gram409_checked : box30328_23_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram408_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram409_run (by decide +kernel)

private def box30328_23_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram408_right.bind (run row30328Orientation.signs 32 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b672b586758765b3a26572a3726072b052b271b07132707210a2b572b5b1a571a5a1758073a172b2717120721065b7b3a787b572b571a5ba75a172b2a072a07120))).map Grid.toRows)
private def box30328_23_gram410_run0 : Option (Grid 12) := box30328_23_gram410_run0Rows.map Grid.ofRows
private theorem box30328_23_gram410_run0_eq : (box30328_23_gram408_right.bind (run row30328Orientation.signs 32 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b672b586758765b3a26572a3726072b052b271b07132707210a2b572b5b1a571a5a1758073a172b2717120721065b7b3a787b572b571a5ba75a172b2a072a07120)) = box30328_23_gram410_run0 := by decide +kernel

private def box30328_23_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram410_run0.bind (run row30328Orientation.signs 17 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b6))).map Grid.toRows)
private def box30328_23_gram410_run32 : Option (Grid 12) := box30328_23_gram410_run32Rows.map Grid.ofRows
private theorem box30328_23_gram410_run32_eq : (box30328_23_gram410_run0.bind (run row30328Orientation.signs 17 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b6)) = box30328_23_gram410_run32 := by decide +kernel

private theorem box30328_23_gram410_run : box30328_23_gram408_right.bind (run row30328Orientation.signs 49 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b672b586758765b3a26572a3726072b052b271b07132707210a2b572b5b1a571a5a1758073a172b2717120721065b7b3a787b572b571a5ba75a172b2a072a07120) = box30328_23_gram410_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b672b586758765b3a26572a3726072b052b271b07132707210a2b572b5b1a571a5a1758073a172b2717120721065b7b3a787b572b571a5ba75a172b2a072a07120 box30328_23_gram410_run0_eq (box30328_23_gram410_run32_eq)

def box30328_23_gram410 : Tree 12 := .close 49 0x8076768586758765768380738763873282a063703270873063b8a8b7a0b782b680b672b586758765b3a26572a3726072b052b271b07132707210a2b572b5b1a571a5a1758073a172b2717120721065b7b3a787b572b571a5ba75a172b2a072a07120
private theorem box30328_23_gram410_checked : box30328_23_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram408_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram410_run (by decide +kernel)

def box30328_23_gram408 : Tree 12 := .split 39 0x72b5a0b571a5b0a5a172b052b2a0712072b5a0b571a5a172b052b2a072a0712072b5a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a56372b052b2a03270a0b5b0a5b05272a0a0b5a073 5 7 (-135544558088462) box30328_23_gram409 box30328_23_gram410
private theorem box30328_23_gram408_checked : box30328_23_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram406_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram408_run box30328_23_gram408_left_eq box30328_23_gram408_right_eq box30328_23_gram409_checked box30328_23_gram410_checked

def box30328_23_gram406 : Tree 12 := .split 5 0x72b571a5a152b2512150 0 7 (82972851789725) box30328_23_gram407 box30328_23_gram408
private theorem box30328_23_gram406_checked : box30328_23_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram406_run box30328_23_gram406_left_eq box30328_23_gram406_right_eq box30328_23_gram407_checked box30328_23_gram408_checked

def box30328_23_gram404 : Tree 12 := .split 6 0x72b572a0b2a6a0b5a6b7ba75 0 5 (174062497049348) box30328_23_gram405 box30328_23_gram406
private theorem box30328_23_gram404_checked : box30328_23_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram394_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram404_run box30328_23_gram404_left_eq box30328_23_gram404_right_eq box30328_23_gram405_checked box30328_23_gram406_checked

def box30328_23_gram394 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram395 box30328_23_gram404
theorem box30328_23_gram394_checked : box30328_23_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram393_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram394_run box30328_23_gram394_left_eq box30328_23_gram394_right_eq box30328_23_gram395_checked box30328_23_gram404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
