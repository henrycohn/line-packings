module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram406_run : box30328_24_gram405_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram405_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram405_left

private def box30328_24_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram405_left 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram406_left : Option (Grid 12) := box30328_24_gram406_leftRows.map Grid.ofRows
private theorem box30328_24_gram406_left_eq : splitChild? row30328Orientation.signs box30328_24_gram405_left 0 0 5 7 (-146494155052863) false = box30328_24_gram406_left := by decide +kernel

private def box30328_24_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram405_left 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram406_right : Option (Grid 12) := box30328_24_gram406_rightRows.map Grid.ofRows
private theorem box30328_24_gram406_right_eq : splitChild? row30328Orientation.signs box30328_24_gram405_left 0 0 5 7 (-146494155052863) true = box30328_24_gram406_right := by decide +kernel

private def box30328_24_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram406_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_24_gram407_run0 : Option (Grid 12) := box30328_24_gram407_run0Rows.map Grid.ofRows
private theorem box30328_24_gram407_run0_eq : (box30328_24_gram406_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_24_gram407_run0 := by decide +kernel

private theorem box30328_24_gram407_run : box30328_24_gram406_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_24_gram407_run0 :=
  box30328_24_gram407_run0_eq

private def box30328_24_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram407_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram407_left : Option (Grid 12) := box30328_24_gram407_leftRows.map Grid.ofRows
private theorem box30328_24_gram407_left_eq : splitChild? row30328Orientation.signs box30328_24_gram407_run0 0 0 0 5 (174315018758163) false = box30328_24_gram407_left := by decide +kernel

private def box30328_24_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram407_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram407_right : Option (Grid 12) := box30328_24_gram407_rightRows.map Grid.ofRows
private theorem box30328_24_gram407_right_eq : splitChild? row30328Orientation.signs box30328_24_gram407_run0 0 0 0 5 (174315018758163) true = box30328_24_gram407_right := by decide +kernel

private def box30328_24_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram407_left.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_24_gram408_run0 : Option (Grid 12) := box30328_24_gram408_run0Rows.map Grid.ofRows
private theorem box30328_24_gram408_run0_eq : (box30328_24_gram407_left.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150)) = box30328_24_gram408_run0 := by decide +kernel

private def box30328_24_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram408_run0.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271))).map Grid.toRows)
private def box30328_24_gram408_run32 : Option (Grid 12) := box30328_24_gram408_run32Rows.map Grid.ofRows
private theorem box30328_24_gram408_run32_eq : (box30328_24_gram408_run0.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271)) = box30328_24_gram408_run32 := by decide +kernel

private def box30328_24_gram408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram408_run32.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0))).map Grid.toRows)
private def box30328_24_gram408_run64 : Option (Grid 12) := box30328_24_gram408_run64Rows.map Grid.ofRows
private theorem box30328_24_gram408_run64_eq : (box30328_24_gram408_run32.bind (run row30328Orientation.signs 32 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0)) = box30328_24_gram408_run64 := by decide +kernel

private def box30328_24_gram408_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram408_run64.bind (run row30328Orientation.signs 13 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b7))).map Grid.toRows)
private def box30328_24_gram408_run96 : Option (Grid 12) := box30328_24_gram408_run96Rows.map Grid.ofRows
private theorem box30328_24_gram408_run96_eq : (box30328_24_gram408_run64.bind (run row30328Orientation.signs 13 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b7)) = box30328_24_gram408_run96 := by decide +kernel

private theorem box30328_24_gram408_run : box30328_24_gram407_left.bind (run row30328Orientation.signs 109 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150) = box30328_24_gram408_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150 box30328_24_gram408_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271 box30328_24_gram408_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0 box30328_24_gram408_run64_eq (box30328_24_gram408_run96_eq)))

private def box30328_24_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram408_run96 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram408_left : Option (Grid 12) := box30328_24_gram408_leftRows.map Grid.ofRows
private theorem box30328_24_gram408_left_eq : splitChild? row30328Orientation.signs box30328_24_gram408_run96 0 0 0 7 (83406183512805) false = box30328_24_gram408_left := by decide +kernel

private def box30328_24_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram408_run96 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram408_right : Option (Grid 12) := box30328_24_gram408_rightRows.map Grid.ofRows
private theorem box30328_24_gram408_right_eq : splitChild? row30328Orientation.signs box30328_24_gram408_run96 0 0 0 7 (83406183512805) true = box30328_24_gram408_right := by decide +kernel

private def box30328_24_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram408_left.bind (run row30328Orientation.signs 30 0x765353826532321063b831b782b68653825371b0b3706370b3105310321063b8b1a586736572a1726072b052b271b07171b082a072a0637031707120))).map Grid.toRows)
private def box30328_24_gram409_run0 : Option (Grid 12) := box30328_24_gram409_run0Rows.map Grid.ofRows
private theorem box30328_24_gram409_run0_eq : (box30328_24_gram408_left.bind (run row30328Orientation.signs 30 0x765353826532321063b831b782b68653825371b0b3706370b3105310321063b8b1a586736572a1726072b052b271b07171b082a072a0637031707120)) = box30328_24_gram409_run0 := by decide +kernel

private theorem box30328_24_gram409_run : box30328_24_gram408_left.bind (run row30328Orientation.signs 30 0x765353826532321063b831b782b68653825371b0b3706370b3105310321063b8b1a586736572a1726072b052b271b07171b082a072a0637031707120) = box30328_24_gram409_run0 :=
  box30328_24_gram409_run0_eq

def box30328_24_gram409 : Tree 12 := .close 30 0x765353826532321063b831b782b68653825371b0b3706370b3105310321063b8b1a586736572a1726072b052b271b07171b082a072a0637031707120
private theorem box30328_24_gram409_checked : box30328_24_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram408_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram409_run (by decide +kernel)

private def box30328_24_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram408_right.bind (run row30328Orientation.signs 23 0x206565836073865353828532653263b882b6865382536532b3105310321063b853b7867382a0b37063703170b310))).map Grid.toRows)
private def box30328_24_gram410_run0 : Option (Grid 12) := box30328_24_gram410_run0Rows.map Grid.ofRows
private theorem box30328_24_gram410_run0_eq : (box30328_24_gram408_right.bind (run row30328Orientation.signs 23 0x206565836073865353828532653263b882b6865382536532b3105310321063b853b7867382a0b37063703170b310)) = box30328_24_gram410_run0 := by decide +kernel

private theorem box30328_24_gram410_run : box30328_24_gram408_right.bind (run row30328Orientation.signs 23 0x206565836073865353828532653263b882b6865382536532b3105310321063b853b7867382a0b37063703170b310) = box30328_24_gram410_run0 :=
  box30328_24_gram410_run0_eq

def box30328_24_gram410 : Tree 12 := .close 23 0x206565836073865353828532653263b882b6865382536532b3105310321063b853b7867382a0b37063703170b310
private theorem box30328_24_gram410_checked : box30328_24_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram408_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram410_run (by decide +kernel)

def box30328_24_gram408 : Tree 12 := .split 109 0x63b8b1a5867382738073a853875363a2a1726370b3105310a8b731703172b07171b072a032a0a2b5b1a5a372a172a0726072b052b271b071a05187b071b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a051a1b071b072a032706520a2b5b1a5a172a0726072b052b271b071a051a1b071b072a072b571a56372a072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150 0 7 (83406183512805) box30328_24_gram409 box30328_24_gram410
private theorem box30328_24_gram408_checked : box30328_24_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram407_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram408_run box30328_24_gram408_left_eq box30328_24_gram408_right_eq box30328_24_gram409_checked box30328_24_gram410_checked

private def box30328_24_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram407_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_24_gram411_run0 : Option (Grid 12) := box30328_24_gram411_run0Rows.map Grid.ofRows
private theorem box30328_24_gram411_run0_eq : (box30328_24_gram407_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2512150)) = box30328_24_gram411_run0 := by decide +kernel

private def box30328_24_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram411_run0.bind (run row30328Orientation.signs 7 0xb052a051a1b0b2a072b5a0b571a5))).map Grid.toRows)
private def box30328_24_gram411_run32 : Option (Grid 12) := box30328_24_gram411_run32Rows.map Grid.ofRows
private theorem box30328_24_gram411_run32_eq : (box30328_24_gram411_run0.bind (run row30328Orientation.signs 7 0xb052a051a1b0b2a072b5a0b571a5)) = box30328_24_gram411_run32 := by decide +kernel

private theorem box30328_24_gram411_run : box30328_24_gram407_right.bind (run row30328Orientation.signs 39 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2512150) = box30328_24_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2512150 box30328_24_gram411_run0_eq (box30328_24_gram411_run32_eq)

private def box30328_24_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram411_run32 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram411_left : Option (Grid 12) := box30328_24_gram411_leftRows.map Grid.ofRows
private theorem box30328_24_gram411_left_eq : splitChild? row30328Orientation.signs box30328_24_gram411_run32 0 0 0 7 (83406183512805) false = box30328_24_gram411_left := by decide +kernel

private def box30328_24_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram411_run32 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram411_right : Option (Grid 12) := box30328_24_gram411_rightRows.map Grid.ofRows
private theorem box30328_24_gram411_right_eq : splitChild? row30328Orientation.signs box30328_24_gram411_run32 0 0 0 7 (83406183512805) true = box30328_24_gram411_right := by decide +kernel

private def box30328_24_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram411_left.bind (run row30328Orientation.signs 32 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a031706520b3105310321063b8a2b5b1a58673b052b271b071a05187b0a1b071b072a0b37063703170b3103172a0726072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_24_gram412_run0 : Option (Grid 12) := box30328_24_gram412_run0Rows.map Grid.ofRows
private theorem box30328_24_gram412_run0_eq : (box30328_24_gram411_left.bind (run row30328Orientation.signs 32 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a031706520b3105310321063b8a2b5b1a58673b052b271b071a05187b0a1b071b072a0b37063703170b3103172a0726072b052b271b071a051a1b071b072a032707210)) = box30328_24_gram412_run0 := by decide +kernel

private def box30328_24_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram412_run0.bind (run row30328Orientation.signs 30 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a03170))).map Grid.toRows)
private def box30328_24_gram412_run32 : Option (Grid 12) := box30328_24_gram412_run32Rows.map Grid.ofRows
private theorem box30328_24_gram412_run32_eq : (box30328_24_gram412_run0.bind (run row30328Orientation.signs 30 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a03170)) = box30328_24_gram412_run32 := by decide +kernel

private theorem box30328_24_gram412_run : box30328_24_gram411_left.bind (run row30328Orientation.signs 62 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a031706520b3105310321063b8a2b5b1a58673b052b271b071a05187b0a1b071b072a0b37063703170b3103172a0726072b052b271b071a051a1b071b072a032707210) = box30328_24_gram412_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a031706520b3105310321063b8a2b5b1a58673b052b271b071a05187b0a1b071b072a0b37063703170b3103172a0726072b052b271b071a051a1b071b072a032707210 box30328_24_gram412_run0_eq (box30328_24_gram412_run32_eq)

def box30328_24_gram412 : Tree 12 := .close 62 0x85638653538285326532321063b853b782b68653825365726532b37063703170b3105310321063b88673827387536072b052b271b07171b072a031706520b3105310321063b8a2b5b1a58673b052b271b071a05187b0a1b071b072a0b37063703170b3103172a0726072b052b271b071a051a1b071b072a032707210
private theorem box30328_24_gram412_checked : box30328_24_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram411_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram412_run (by decide +kernel)

private def box30328_24_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram411_right.bind (run row30328Orientation.signs 8 0x3172327072a063706072a051a1b071b0))).map Grid.toRows)
private def box30328_24_gram413_run0 : Option (Grid 12) := box30328_24_gram413_run0Rows.map Grid.ofRows
private theorem box30328_24_gram413_run0_eq : (box30328_24_gram411_right.bind (run row30328Orientation.signs 8 0x3172327072a063706072a051a1b071b0)) = box30328_24_gram413_run0 := by decide +kernel

private theorem box30328_24_gram413_run : box30328_24_gram411_right.bind (run row30328Orientation.signs 8 0x3172327072a063706072a051a1b071b0) = box30328_24_gram413_run0 :=
  box30328_24_gram413_run0_eq

private def box30328_24_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram413_run0 0 0 5 7 (-156812767873248) false).map Grid.toRows)
private def box30328_24_gram413_left : Option (Grid 12) := box30328_24_gram413_leftRows.map Grid.ofRows
private theorem box30328_24_gram413_left_eq : splitChild? row30328Orientation.signs box30328_24_gram413_run0 0 0 5 7 (-156812767873248) false = box30328_24_gram413_left := by decide +kernel

private def box30328_24_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram413_run0 0 0 5 7 (-156812767873248) true).map Grid.toRows)
private def box30328_24_gram413_right : Option (Grid 12) := box30328_24_gram413_rightRows.map Grid.ofRows
private theorem box30328_24_gram413_right_eq : splitChild? row30328Orientation.signs box30328_24_gram413_run0 0 0 5 7 (-156812767873248) true = box30328_24_gram413_right := by decide +kernel

private def box30328_24_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram413_left.bind (run row30328Orientation.signs 32 0x8563865353828532653282a0637076305310321063b860b8a8b782b680b6b3a586738073a8538753657260723170b310531063b872b5b3a5b1a571a5b0a5ba75a17586738753b352b052b27153703270317072507150))).map Grid.toRows)
private def box30328_24_gram414_run0 : Option (Grid 12) := box30328_24_gram414_run0Rows.map Grid.ofRows
private theorem box30328_24_gram414_run0_eq : (box30328_24_gram413_left.bind (run row30328Orientation.signs 32 0x8563865353828532653282a0637076305310321063b860b8a8b782b680b6b3a586738073a8538753657260723170b310531063b872b5b3a5b1a571a5b0a5ba75a17586738753b352b052b27153703270317072507150)) = box30328_24_gram414_run0 := by decide +kernel

private def box30328_24_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram414_run0.bind (run row30328Orientation.signs 11 0x8563865353828532653282a0637076305310321063b8))).map Grid.toRows)
private def box30328_24_gram414_run32 : Option (Grid 12) := box30328_24_gram414_run32Rows.map Grid.ofRows
private theorem box30328_24_gram414_run32_eq : (box30328_24_gram414_run0.bind (run row30328Orientation.signs 11 0x8563865353828532653282a0637076305310321063b8)) = box30328_24_gram414_run32 := by decide +kernel

private theorem box30328_24_gram414_run : box30328_24_gram413_left.bind (run row30328Orientation.signs 43 0x8563865353828532653282a0637076305310321063b860b8a8b782b680b6b3a586738073a8538753657260723170b310531063b872b5b3a5b1a571a5b0a5ba75a17586738753b352b052b27153703270317072507150) = box30328_24_gram414_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8563865353828532653282a0637076305310321063b860b8a8b782b680b6b3a586738073a8538753657260723170b310531063b872b5b3a5b1a571a5b0a5ba75a17586738753b352b052b27153703270317072507150 box30328_24_gram414_run0_eq (box30328_24_gram414_run32_eq)

def box30328_24_gram414 : Tree 12 := .close 43 0x8563865353828532653282a0637076305310321063b860b8a8b782b680b6b3a586738073a8538753657260723170b310531063b872b5b3a5b1a571a5b0a5ba75a17586738753b352b052b27153703270317072507150
private theorem box30328_24_gram414_checked : box30328_24_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram413_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram414_run (by decide +kernel)

private def box30328_24_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram413_right.bind (run row30328Orientation.signs 32 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071a051a1b071b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b0b2a0b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_24_gram415_run0 : Option (Grid 12) := box30328_24_gram415_run0Rows.map Grid.ofRows
private theorem box30328_24_gram415_run0_eq : (box30328_24_gram413_right.bind (run row30328Orientation.signs 32 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071a051a1b071b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b0b2a0b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370)) = box30328_24_gram415_run0 := by decide +kernel

private def box30328_24_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram415_run0.bind (run row30328Orientation.signs 29 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071))).map Grid.toRows)
private def box30328_24_gram415_run32 : Option (Grid 12) := box30328_24_gram415_run32Rows.map Grid.ofRows
private theorem box30328_24_gram415_run32_eq : (box30328_24_gram415_run0.bind (run row30328Orientation.signs 29 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071)) = box30328_24_gram415_run32 := by decide +kernel

private theorem box30328_24_gram415_run : box30328_24_gram413_right.bind (run row30328Orientation.signs 61 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071a051a1b071b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b0b2a0b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370) = box30328_24_gram415_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071a051a1b071b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b0b2a0b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370 box30328_24_gram415_run0_eq (box30328_24_gram415_run32_eq)

def box30328_24_gram415 : Tree 12 := .close 61 0x8765768387638563657265328670637087608730763063b880b6b3a5867380738753607272a06370b3105310321063b8b1a586736072b052b071a051a1b071b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b0b2a0b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370
private theorem box30328_24_gram415_checked : box30328_24_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram413_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram415_run (by decide +kernel)

def box30328_24_gram413 : Tree 12 := .split 8 0x3172327072a063706072a051a1b071b0 5 7 (-156812767873248) box30328_24_gram414 box30328_24_gram415
private theorem box30328_24_gram413_checked : box30328_24_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram411_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram413_run box30328_24_gram413_left_eq box30328_24_gram413_right_eq box30328_24_gram414_checked box30328_24_gram415_checked

def box30328_24_gram411 : Tree 12 := .split 39 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2512150 0 7 (83406183512805) box30328_24_gram412 box30328_24_gram413
private theorem box30328_24_gram411_checked : box30328_24_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram407_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram411_run box30328_24_gram411_left_eq box30328_24_gram411_right_eq box30328_24_gram412_checked box30328_24_gram413_checked

def box30328_24_gram407 : Tree 12 := .split 2 0xb2a5ba75 0 5 (174315018758163) box30328_24_gram408 box30328_24_gram411
private theorem box30328_24_gram407_checked : box30328_24_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram406_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram407_run box30328_24_gram407_left_eq box30328_24_gram407_right_eq box30328_24_gram408_checked box30328_24_gram411_checked

private def box30328_24_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram406_right.bind (run row30328Orientation.signs 5 0x712072b5b2a6a6b7ba75))).map Grid.toRows)
private def box30328_24_gram416_run0 : Option (Grid 12) := box30328_24_gram416_run0Rows.map Grid.ofRows
private theorem box30328_24_gram416_run0_eq : (box30328_24_gram406_right.bind (run row30328Orientation.signs 5 0x712072b5b2a6a6b7ba75)) = box30328_24_gram416_run0 := by decide +kernel

private theorem box30328_24_gram416_run : box30328_24_gram406_right.bind (run row30328Orientation.signs 5 0x712072b5b2a6a6b7ba75) = box30328_24_gram416_run0 :=
  box30328_24_gram416_run0_eq

private def box30328_24_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram416_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram416_left : Option (Grid 12) := box30328_24_gram416_leftRows.map Grid.ofRows
private theorem box30328_24_gram416_left_eq : splitChild? row30328Orientation.signs box30328_24_gram416_run0 0 0 0 5 (174315018758163) false = box30328_24_gram416_left := by decide +kernel

private def box30328_24_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram416_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram416_right : Option (Grid 12) := box30328_24_gram416_rightRows.map Grid.ofRows
private theorem box30328_24_gram416_right_eq : splitChild? row30328Orientation.signs box30328_24_gram416_run0 0 0 0 5 (174315018758163) true = box30328_24_gram416_right := by decide +kernel

private def box30328_24_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram416_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172b052b271b07171207210b3a772b5b1a571a56372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150))).map Grid.toRows)
private def box30328_24_gram417_run0 : Option (Grid 12) := box30328_24_gram417_run0Rows.map Grid.ofRows
private theorem box30328_24_gram417_run0_eq : (box30328_24_gram416_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172b052b271b07171207210b3a772b5b1a571a56372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150)) = box30328_24_gram417_run0 := by decide +kernel

private def box30328_24_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram417_run0.bind (run row30328Orientation.signs 32 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172))).map Grid.toRows)
private def box30328_24_gram417_run32 : Option (Grid 12) := box30328_24_gram417_run32Rows.map Grid.ofRows
private theorem box30328_24_gram417_run32_eq : (box30328_24_gram417_run0.bind (run row30328Orientation.signs 32 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172)) = box30328_24_gram417_run32 := by decide +kernel

private def box30328_24_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram417_run32.bind (run row30328Orientation.signs 16 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0))).map Grid.toRows)
private def box30328_24_gram417_run64 : Option (Grid 12) := box30328_24_gram417_run64Rows.map Grid.ofRows
private theorem box30328_24_gram417_run64_eq : (box30328_24_gram417_run32.bind (run row30328Orientation.signs 16 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0)) = box30328_24_gram417_run64 := by decide +kernel

private theorem box30328_24_gram417_run : box30328_24_gram416_left.bind (run row30328Orientation.signs 80 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172b052b271b07171207210b3a772b5b1a571a56372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150) = box30328_24_gram417_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172b052b271b07171207210b3a772b5b1a571a56372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150 box30328_24_gram417_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172 box30328_24_gram417_run32_eq (box30328_24_gram417_run64_eq))

def box30328_24_gram417 : Tree 12 := .close 80 0x7653538285728732653282a032a0531063b8a8b7a3b782b68673a072a05172a0b370637031708730b31063b880b6a2b58675b275a1758765807365723172a0726072b052b071a05171b03270b310721072b5b1a571a5b275a175876565723172b052b271b07171207210b3a772b5b1a571a56372a172b052b27132707120721072b571a5a172b2717120721072b571a5a1b7b2a6a6727120721071a5a1522150
private theorem box30328_24_gram417_checked : box30328_24_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram417_run (by decide +kernel)

private def box30328_24_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram416_right.bind (run row30328Orientation.signs 4 0x71a5a152b0522150))).map Grid.toRows)
private def box30328_24_gram418_run0 : Option (Grid 12) := box30328_24_gram418_run0Rows.map Grid.ofRows
private theorem box30328_24_gram418_run0_eq : (box30328_24_gram416_right.bind (run row30328Orientation.signs 4 0x71a5a152b0522150)) = box30328_24_gram418_run0 := by decide +kernel

private theorem box30328_24_gram418_run : box30328_24_gram416_right.bind (run row30328Orientation.signs 4 0x71a5a152b0522150) = box30328_24_gram418_run0 :=
  box30328_24_gram418_run0_eq

private def box30328_24_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram418_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram418_left : Option (Grid 12) := box30328_24_gram418_leftRows.map Grid.ofRows
private theorem box30328_24_gram418_left_eq : splitChild? row30328Orientation.signs box30328_24_gram418_run0 0 0 0 7 (83406183512805) false = box30328_24_gram418_left := by decide +kernel

private def box30328_24_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram418_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram418_right : Option (Grid 12) := box30328_24_gram418_rightRows.map Grid.ofRows
private theorem box30328_24_gram418_right_eq : splitChild? row30328Orientation.signs box30328_24_gram418_run0 0 0 0 7 (83406183512805) true = box30328_24_gram418_right := by decide +kernel

private def box30328_24_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram418_left.bind (run row30328Orientation.signs 32 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a0516370327031707120b3107210b3a7a2b572b5b1a571a5b275a17587656572a17231726072b052b271b071327065207120721072b571a56372a1726072b052b271327071207210))).map Grid.toRows)
private def box30328_24_gram419_run0 : Option (Grid 12) := box30328_24_gram419_run0Rows.map Grid.ofRows
private theorem box30328_24_gram419_run0_eq : (box30328_24_gram418_left.bind (run row30328Orientation.signs 32 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a0516370327031707120b3107210b3a7a2b572b5b1a571a5b275a17587656572a17231726072b052b271b071327065207120721072b571a56372a1726072b052b271327071207210)) = box30328_24_gram419_run0 := by decide +kernel

private def box30328_24_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram419_run0.bind (run row30328Orientation.signs 32 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a051637032703170))).map Grid.toRows)
private def box30328_24_gram419_run32 : Option (Grid 12) := box30328_24_gram419_run32Rows.map Grid.ofRows
private theorem box30328_24_gram419_run32_eq : (box30328_24_gram419_run0.bind (run row30328Orientation.signs 32 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a051637032703170)) = box30328_24_gram419_run32 := by decide +kernel

private def box30328_24_gram419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram419_run32.bind (run row30328Orientation.signs 7 0x765353828532653282a032a05310))).map Grid.toRows)
private def box30328_24_gram419_run64 : Option (Grid 12) := box30328_24_gram419_run64Rows.map Grid.ofRows
private theorem box30328_24_gram419_run64_eq : (box30328_24_gram419_run32.bind (run row30328Orientation.signs 7 0x765353828532653282a032a05310)) = box30328_24_gram419_run64 := by decide +kernel

private theorem box30328_24_gram419_run : box30328_24_gram418_left.bind (run row30328Orientation.signs 71 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a0516370327031707120b3107210b3a7a2b572b5b1a571a5b275a17587656572a17231726072b052b271b071327065207120721072b571a56372a1726072b052b271327071207210) = box30328_24_gram419_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a0516370327031707120b3107210b3a7a2b572b5b1a571a5b275a17587656572a17231726072b052b271b071327065207120721072b571a56372a1726072b052b271327071207210 box30328_24_gram419_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a051637032703170 box30328_24_gram419_run32_eq (box30328_24_gram419_run64_eq))

def box30328_24_gram419 : Tree 12 := .close 71 0x765353828532653282a032a0531063b8a8b7a3b782b680b6a2b5b275807386536572a05172a0b37063703170b310531063b8876586736572a1723172a0726072b052b271b071a0516370327031707120b3107210b3a7a2b572b5b1a571a5b275a17587656572a17231726072b052b271b071327065207120721072b571a56372a1726072b052b271327071207210
private theorem box30328_24_gram419_checked : box30328_24_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram418_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram419_run (by decide +kernel)

private def box30328_24_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram418_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a5b052b2a072a0a0b5b0a5a073))).map Grid.toRows)
private def box30328_24_gram420_run0 : Option (Grid 12) := box30328_24_gram420_run0Rows.map Grid.ofRows
private theorem box30328_24_gram420_run0_eq : (box30328_24_gram418_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a5b052b2a072a0a0b5b0a5a073)) = box30328_24_gram420_run0 := by decide +kernel

private def box30328_24_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram420_run0.bind (run row30328Orientation.signs 6 0xa0b5b0a5b052b2a0a0b5b0a5))).map Grid.toRows)
private def box30328_24_gram420_run32 : Option (Grid 12) := box30328_24_gram420_run32Rows.map Grid.ofRows
private theorem box30328_24_gram420_run32_eq : (box30328_24_gram420_run0.bind (run row30328Orientation.signs 6 0xa0b5b0a5b052b2a0a0b5b0a5)) = box30328_24_gram420_run32 := by decide +kernel

private theorem box30328_24_gram420_run : box30328_24_gram418_right.bind (run row30328Orientation.signs 38 0xa0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a5b052b2a072a0a0b5b0a5a073) = box30328_24_gram420_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a5b052b2a072a0a0b5b0a5a073 box30328_24_gram420_run0_eq (box30328_24_gram420_run32_eq)

private def box30328_24_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram420_run32 0 0 5 7 (-136175542232478) false).map Grid.toRows)
private def box30328_24_gram420_left : Option (Grid 12) := box30328_24_gram420_leftRows.map Grid.ofRows
private theorem box30328_24_gram420_left_eq : splitChild? row30328Orientation.signs box30328_24_gram420_run32 0 0 5 7 (-136175542232478) false = box30328_24_gram420_left := by decide +kernel

private def box30328_24_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram420_run32 0 0 5 7 (-136175542232478) true).map Grid.toRows)
private def box30328_24_gram420_right : Option (Grid 12) := box30328_24_gram420_rightRows.map Grid.ofRows
private theorem box30328_24_gram420_right_eq : splitChild? row30328Orientation.signs box30328_24_gram420_run32 0 0 5 7 (-136175542232478) true = box30328_24_gram420_right := by decide +kernel

private def box30328_24_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram420_left.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071a05187b0317065207120b31053107210a2b572b5b1a571a5a17531726072b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75b052b2a0))).map Grid.toRows)
private def box30328_24_gram421_run0 : Option (Grid 12) := box30328_24_gram421_run0Rows.map Grid.ofRows
private theorem box30328_24_gram421_run0_eq : (box30328_24_gram420_left.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071a05187b0317065207120b31053107210a2b572b5b1a571a5a17531726072b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75b052b2a0)) = box30328_24_gram421_run0 := by decide +kernel

private def box30328_24_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram421_run0.bind (run row30328Orientation.signs 30 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071))).map Grid.toRows)
private def box30328_24_gram421_run32 : Option (Grid 12) := box30328_24_gram421_run32Rows.map Grid.ofRows
private theorem box30328_24_gram421_run32_eq : (box30328_24_gram421_run0.bind (run row30328Orientation.signs 30 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071)) = box30328_24_gram421_run32 := by decide +kernel

private theorem box30328_24_gram421_run : box30328_24_gram420_left.bind (run row30328Orientation.signs 62 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071a05187b0317065207120b31053107210a2b572b5b1a571a5a17531726072b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75b052b2a0) = box30328_24_gram421_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071a05187b0317065207120b31053107210a2b572b5b1a571a5a17531726072b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75b052b2a0 box30328_24_gram421_run0_eq (box30328_24_gram421_run32_eq)

def box30328_24_gram421 : Tree 12 := .close 62 0x765353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b8a8b782b6a2b5867587658073a8536572a0726072b052b271b071a05187b0317065207120b31053107210a2b572b5b1a571a5a17531726072b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75b052b2a0
private theorem box30328_24_gram421_checked : box30328_24_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram420_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram421_run (by decide +kernel)

private def box30328_24_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram420_right.bind (run row30328Orientation.signs 32 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310721063b8a2b572b5b1a571a58675b275a1758765b3a26572a37231726072b052b271b07132707210a2b572b571a5a1727120721065b7b3a7b2a672b571a5ba75))).map Grid.toRows)
private def box30328_24_gram422_run0 : Option (Grid 12) := box30328_24_gram422_run0Rows.map Grid.ofRows
private theorem box30328_24_gram422_run0_eq : (box30328_24_gram420_right.bind (run row30328Orientation.signs 32 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310721063b8a2b572b5b1a571a58675b275a1758765b3a26572a37231726072b052b271b07132707210a2b572b571a5a1727120721065b7b3a7b2a672b571a5ba75)) = box30328_24_gram422_run0 := by decide +kernel

private def box30328_24_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram422_run0.bind (run row30328Orientation.signs 22 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310))).map Grid.toRows)
private def box30328_24_gram422_run32 : Option (Grid 12) := box30328_24_gram422_run32Rows.map Grid.ofRows
private theorem box30328_24_gram422_run32_eq : (box30328_24_gram422_run0.bind (run row30328Orientation.signs 22 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310)) = box30328_24_gram422_run32 := by decide +kernel

private theorem box30328_24_gram422_run : box30328_24_gram420_right.bind (run row30328Orientation.signs 54 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310721063b8a2b572b5b1a571a58675b275a1758765b3a26572a37231726072b052b271b07132707210a2b572b571a5a1727120721065b7b3a7b2a672b571a5ba75) = box30328_24_gram422_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310721063b8a2b572b5b1a571a58675b275a1758765b3a26572a37231726072b052b271b07132707210a2b572b571a5a1727120721065b7b3a7b2a672b571a5ba75 box30328_24_gram422_run0_eq (box30328_24_gram422_run32_eq)

def box30328_24_gram422 : Tree 12 := .close 54 0x765353828532653282a05310321063b8a8b782b680b6a2b5b2758765867380736572a072a05163703170b310721063b8a2b572b5b1a571a58675b275a1758765b3a26572a37231726072b052b271b07132707210a2b572b571a5a1727120721065b7b3a7b2a672b571a5ba75
private theorem box30328_24_gram422_checked : box30328_24_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram420_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram422_run (by decide +kernel)

def box30328_24_gram420 : Tree 12 := .split 38 0xa0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a5b052b2a072a0a0b5b0a5a073 5 7 (-136175542232478) box30328_24_gram421 box30328_24_gram422
private theorem box30328_24_gram420_checked : box30328_24_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram418_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram420_run box30328_24_gram420_left_eq box30328_24_gram420_right_eq box30328_24_gram421_checked box30328_24_gram422_checked

def box30328_24_gram418 : Tree 12 := .split 4 0x71a5a152b0522150 0 7 (83406183512805) box30328_24_gram419 box30328_24_gram420
private theorem box30328_24_gram418_checked : box30328_24_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram416_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram418_run box30328_24_gram418_left_eq box30328_24_gram418_right_eq box30328_24_gram419_checked box30328_24_gram420_checked

def box30328_24_gram416 : Tree 12 := .split 5 0x712072b5b2a6a6b7ba75 0 5 (174315018758163) box30328_24_gram417 box30328_24_gram418
private theorem box30328_24_gram416_checked : box30328_24_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram406_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram416_run box30328_24_gram416_left_eq box30328_24_gram416_right_eq box30328_24_gram417_checked box30328_24_gram418_checked

def box30328_24_gram406 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram407 box30328_24_gram416
theorem box30328_24_gram406_checked : box30328_24_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram405_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram406_run box30328_24_gram406_left_eq box30328_24_gram406_right_eq box30328_24_gram407_checked box30328_24_gram416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
