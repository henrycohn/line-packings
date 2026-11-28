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
private theorem box30328_14_gram277_run : box30328_14_gram276_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram276_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram276_left

private def box30328_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram276_left 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram277_left : Option (Grid 12) := box30328_14_gram277_leftRows.map Grid.ofRows
private theorem box30328_14_gram277_left_eq : splitChild? row30328Orientation.signs box30328_14_gram276_left 0 0 5 7 (-141073294250229) false = box30328_14_gram277_left := by decide +kernel

private def box30328_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram276_left 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram277_right : Option (Grid 12) := box30328_14_gram277_rightRows.map Grid.ofRows
private theorem box30328_14_gram277_right_eq : splitChild? row30328Orientation.signs box30328_14_gram276_left 0 0 5 7 (-141073294250229) true = box30328_14_gram277_right := by decide +kernel

private def box30328_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram277_left.bind (run row30328Orientation.signs 11 0x72b5b2a0b052b2a0a0b571a5b0a7a1b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram278_run0 : Option (Grid 12) := box30328_14_gram278_run0Rows.map Grid.ofRows
private theorem box30328_14_gram278_run0_eq : (box30328_14_gram277_left.bind (run row30328Orientation.signs 11 0x72b5b2a0b052b2a0a0b571a5b0a7a1b5a0b5b0a5ba75)) = box30328_14_gram278_run0 := by decide +kernel

private theorem box30328_14_gram278_run : box30328_14_gram277_left.bind (run row30328Orientation.signs 11 0x72b5b2a0b052b2a0a0b571a5b0a7a1b5a0b5b0a5ba75) = box30328_14_gram278_run0 :=
  box30328_14_gram278_run0_eq

private def box30328_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram278_run0 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram278_left : Option (Grid 12) := box30328_14_gram278_leftRows.map Grid.ofRows
private theorem box30328_14_gram278_left_eq : splitChild? row30328Orientation.signs box30328_14_gram278_run0 0 0 0 5 (194970399255025) false = box30328_14_gram278_left := by decide +kernel

private def box30328_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram278_run0 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram278_right : Option (Grid 12) := box30328_14_gram278_rightRows.map Grid.ofRows
private theorem box30328_14_gram278_right_eq : splitChild? row30328Orientation.signs box30328_14_gram278_run0 0 0 0 5 (194970399255025) true = box30328_14_gram278_right := by decide +kernel

private def box30328_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram278_left.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a0327071207210a0b571a5b0a5b052a051a1b0b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_14_gram279_run0 : Option (Grid 12) := box30328_14_gram279_run0Rows.map Grid.ofRows
private theorem box30328_14_gram279_run0_eq : (box30328_14_gram278_left.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a0327071207210a0b571a5b0a5b052a051a1b0b2a0a0b5b0522150)) = box30328_14_gram279_run0 := by decide +kernel

private def box30328_14_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram279_run0.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_14_gram279_run32 : Option (Grid 12) := box30328_14_gram279_run32Rows.map Grid.ofRows
private theorem box30328_14_gram279_run32_eq : (box30328_14_gram279_run0.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5)) = box30328_14_gram279_run32 := by decide +kernel

private def box30328_14_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram279_run32.bind (run row30328Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box30328_14_gram279_run64 : Option (Grid 12) := box30328_14_gram279_run64Rows.map Grid.ofRows
private theorem box30328_14_gram279_run64_eq : (box30328_14_gram279_run32.bind (run row30328Orientation.signs 1 0xa2b5)) = box30328_14_gram279_run64 := by decide +kernel

private theorem box30328_14_gram279_run : box30328_14_gram278_left.bind (run row30328Orientation.signs 65 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a0327071207210a0b571a5b0a5b052a051a1b0b2a0a0b5b0522150) = box30328_14_gram279_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a0327071207210a0b571a5b0a5b052a051a1b0b2a0a0b5b0522150 box30328_14_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 1 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5 box30328_14_gram279_run32_eq (box30328_14_gram279_run64_eq))

private def box30328_14_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram279_run64 0 0 0 7 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram279_left : Option (Grid 12) := box30328_14_gram279_leftRows.map Grid.ofRows
private theorem box30328_14_gram279_left_eq : splitChild? row30328Orientation.signs box30328_14_gram279_run64 0 0 0 7 (79087867400195) false = box30328_14_gram279_left := by decide +kernel

private def box30328_14_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram279_run64 0 0 0 7 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram279_right : Option (Grid 12) := box30328_14_gram279_rightRows.map Grid.ofRows
private theorem box30328_14_gram279_right_eq : splitChild? row30328Orientation.signs box30328_14_gram279_run64 0 0 0 7 (79087867400195) true = box30328_14_gram279_right := by decide +kernel

private def box30328_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram279_left.bind (run row30328Orientation.signs 21 0x7063607272a06370763063b8b3a586738753b3706370b3105310a0726072b052b271b07172a031707120))).map Grid.toRows)
private def box30328_14_gram280_run0 : Option (Grid 12) := box30328_14_gram280_run0Rows.map Grid.ofRows
private theorem box30328_14_gram280_run0_eq : (box30328_14_gram279_left.bind (run row30328Orientation.signs 21 0x7063607272a06370763063b8b3a586738753b3706370b3105310a0726072b052b271b07172a031707120)) = box30328_14_gram280_run0 := by decide +kernel

private theorem box30328_14_gram280_run : box30328_14_gram279_left.bind (run row30328Orientation.signs 21 0x7063607272a06370763063b8b3a586738753b3706370b3105310a0726072b052b271b07172a031707120) = box30328_14_gram280_run0 :=
  box30328_14_gram280_run0_eq

def box30328_14_gram280 : Tree 12 := .close 21 0x7063607272a06370763063b8b3a586738753b3706370b3105310a0726072b052b271b07172a031707120
private theorem box30328_14_gram280_checked : box30328_14_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram280_run (by decide +kernel)

private def box30328_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram279_right.bind (run row30328Orientation.signs 32 0xb06565838673607385638653873265326370876087307630652063b882b680b6b3a586738273807387536572607272a0b3105310321063b8a2b5b1a5b0a58673b052a05187b0a1b0b2a063703170b310))).map Grid.toRows)
private def box30328_14_gram281_run0 : Option (Grid 12) := box30328_14_gram281_run0Rows.map Grid.ofRows
private theorem box30328_14_gram281_run0_eq : (box30328_14_gram279_right.bind (run row30328Orientation.signs 32 0xb06565838673607385638653873265326370876087307630652063b882b680b6b3a586738273807387536572607272a0b3105310321063b8a2b5b1a5b0a58673b052a05187b0a1b0b2a063703170b310)) = box30328_14_gram281_run0 := by decide +kernel

private def box30328_14_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram281_run0.bind (run row30328Orientation.signs 8 0xb0656583867360738563865387326532))).map Grid.toRows)
private def box30328_14_gram281_run32 : Option (Grid 12) := box30328_14_gram281_run32Rows.map Grid.ofRows
private theorem box30328_14_gram281_run32_eq : (box30328_14_gram281_run0.bind (run row30328Orientation.signs 8 0xb0656583867360738563865387326532)) = box30328_14_gram281_run32 := by decide +kernel

private theorem box30328_14_gram281_run : box30328_14_gram279_right.bind (run row30328Orientation.signs 40 0xb06565838673607385638653873265326370876087307630652063b882b680b6b3a586738273807387536572607272a0b3105310321063b8a2b5b1a5b0a58673b052a05187b0a1b0b2a063703170b310) = box30328_14_gram281_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xb06565838673607385638653873265326370876087307630652063b882b680b6b3a586738273807387536572607272a0b3105310321063b8a2b5b1a5b0a58673b052a05187b0a1b0b2a063703170b310 box30328_14_gram281_run0_eq (box30328_14_gram281_run32_eq)

def box30328_14_gram281 : Tree 12 := .close 40 0xb06565838673607385638653873265326370876087307630652063b882b680b6b3a586738273807387536572607272a0b3105310321063b8a2b5b1a5b0a58673b052a05187b0a1b0b2a063703170b310
private theorem box30328_14_gram281_checked : box30328_14_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram281_run (by decide +kernel)

def box30328_14_gram279 : Tree 12 := .split 65 0xa2b5a0b5b1a5b0a531726072b052a051a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a0b5b1a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a0327071207210a0b571a5b0a5b052a051a1b0b2a0a0b5b0522150 0 7 (79087867400195) box30328_14_gram280 box30328_14_gram281
private theorem box30328_14_gram279_checked : box30328_14_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram279_run box30328_14_gram279_left_eq box30328_14_gram279_right_eq box30328_14_gram280_checked box30328_14_gram281_checked

private def box30328_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram278_right.bind (run row30328Orientation.signs 32 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251a051a1b0b2a03270652053103172607271527251a05172b571a5a1727152b0527251b2a0327072b5a0b571a5b0a56372a172b052b27153703270725071502150))).map Grid.toRows)
private def box30328_14_gram282_run0 : Option (Grid 12) := box30328_14_gram282_run0Rows.map Grid.ofRows
private theorem box30328_14_gram282_run0_eq : (box30328_14_gram278_right.bind (run row30328Orientation.signs 32 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251a051a1b0b2a03270652053103172607271527251a05172b571a5a1727152b0527251b2a0327072b5a0b571a5b0a56372a172b052b27153703270725071502150)) = box30328_14_gram282_run0 := by decide +kernel

private def box30328_14_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram282_run0.bind (run row30328Orientation.signs 32 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251))).map Grid.toRows)
private def box30328_14_gram282_run32 : Option (Grid 12) := box30328_14_gram282_run32Rows.map Grid.ofRows
private theorem box30328_14_gram282_run32_eq : (box30328_14_gram282_run0.bind (run row30328Orientation.signs 32 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251)) = box30328_14_gram282_run32 := by decide +kernel

private def box30328_14_gram282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram282_run32.bind (run row30328Orientation.signs 8 0x63b8b376b0a5867363b8a8b7b376b3a5))).map Grid.toRows)
private def box30328_14_gram282_run64 : Option (Grid 12) := box30328_14_gram282_run64Rows.map Grid.ofRows
private theorem box30328_14_gram282_run64_eq : (box30328_14_gram282_run32.bind (run row30328Orientation.signs 8 0x63b8b376b0a5867363b8a8b7b376b3a5)) = box30328_14_gram282_run64 := by decide +kernel

private theorem box30328_14_gram282_run : box30328_14_gram278_right.bind (run row30328Orientation.signs 72 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251a051a1b0b2a03270652053103172607271527251a05172b571a5a1727152b0527251b2a0327072b5a0b571a5b0a56372a172b052b27153703270725071502150) = box30328_14_gram282_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251a051a1b0b2a03270652053103172607271527251a05172b571a5a1727152b0527251b2a0327072b5a0b571a5b0a56372a172b052b27153703270725071502150 box30328_14_gram282_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251 box30328_14_gram282_run32_eq (box30328_14_gram282_run64_eq))

private def box30328_14_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram282_run64 0 0 0 7 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram282_left : Option (Grid 12) := box30328_14_gram282_leftRows.map Grid.ofRows
private theorem box30328_14_gram282_left_eq : splitChild? row30328Orientation.signs box30328_14_gram282_run64 0 0 0 7 (79087867400195) false = box30328_14_gram282_left := by decide +kernel

private def box30328_14_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram282_run64 0 0 0 7 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram282_right : Option (Grid 12) := box30328_14_gram282_rightRows.map Grid.ofRows
private theorem box30328_14_gram282_right_eq : splitChild? row30328Orientation.signs box30328_14_gram282_run64 0 0 0 7 (79087867400195) true = box30328_14_gram282_right := by decide +kernel

private def box30328_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram282_left.bind (run row30328Orientation.signs 32 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376a2b5a0b5b3a5b1a5b0a587658073a85387538653a372b052a051ba21a1b0b2a063706520531063b8b376a0b5b0a531726072b052a051a1b0b2a0637053703270))).map Grid.toRows)
private def box30328_14_gram283_run0 : Option (Grid 12) := box30328_14_gram283_run0Rows.map Grid.ofRows
private theorem box30328_14_gram283_run0_eq : (box30328_14_gram282_left.bind (run row30328Orientation.signs 32 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376a2b5a0b5b3a5b1a5b0a587658073a85387538653a372b052a051ba21a1b0b2a063706520531063b8b376a0b5b0a531726072b052a051a1b0b2a0637053703270)) = box30328_14_gram283_run0 := by decide +kernel

private def box30328_14_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram283_run0.bind (run row30328Orientation.signs 32 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376))).map Grid.toRows)
private def box30328_14_gram283_run32 : Option (Grid 12) := box30328_14_gram283_run32Rows.map Grid.ofRows
private theorem box30328_14_gram283_run32_eq : (box30328_14_gram283_run0.bind (run row30328Orientation.signs 32 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376)) = box30328_14_gram283_run32 := by decide +kernel

private def box30328_14_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram283_run32.bind (run row30328Orientation.signs 15 0x70636052653263b86587b387876387b08670873063b8b376867380738052))).map Grid.toRows)
private def box30328_14_gram283_run64 : Option (Grid 12) := box30328_14_gram283_run64Rows.map Grid.ofRows
private theorem box30328_14_gram283_run64_eq : (box30328_14_gram283_run32.bind (run row30328Orientation.signs 15 0x70636052653263b86587b387876387b08670873063b8b376867380738052)) = box30328_14_gram283_run64 := by decide +kernel

private theorem box30328_14_gram283_run : box30328_14_gram282_left.bind (run row30328Orientation.signs 79 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376a2b5a0b5b3a5b1a5b0a587658073a85387538653a372b052a051ba21a1b0b2a063706520531063b8b376a0b5b0a531726072b052a051a1b0b2a0637053703270) = box30328_14_gram283_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376a2b5a0b5b3a5b1a5b0a587658073a85387538653a372b052a051ba21a1b0b2a063706520531063b8b376a0b5b0a531726072b052a051a1b0b2a0637053703270 box30328_14_gram283_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376 box30328_14_gram283_run32_eq (box30328_14_gram283_run64_eq))

def box30328_14_gram283 : Tree 12 := .close 79 0x70636052653263b86587b387876387b08670873063b8b37686738073805287b063b882b6b376b0a5867382538052a051a1b082a0873063b882b6b376a2b5a0b5b1a5b0a580738653b0528052a832a051ba21a1b0b2a082a063b882b6b376a2b5a0b5b3a5b1a5b0a587658073a85387538653a372b052a051ba21a1b0b2a063706520531063b8b376a0b5b0a531726072b052a051a1b0b2a0637053703270
private theorem box30328_14_gram283_checked : box30328_14_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram282_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram283_run (by decide +kernel)

private def box30328_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram282_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram284_run0 : Option (Grid 12) := box30328_14_gram284_run0Rows.map Grid.ofRows
private theorem box30328_14_gram284_run0_eq : (box30328_14_gram282_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram284_run0 := by decide +kernel

private theorem box30328_14_gram284_run : box30328_14_gram282_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram284_run0 :=
  box30328_14_gram284_run0_eq

def box30328_14_gram284 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram284_checked : box30328_14_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram284_run (by decide +kernel)

def box30328_14_gram282 : Tree 12 := .split 72 0x63b8b376b0a5867363b8a8b7b376b3a586738753531063b8b376a0b5b3a586738753317263703270531063b8b376b3a531726072725186706370327053108765807387536572317260727152b0527251a051a1b0b2a03270652053103172607271527251a05172b571a5a1727152b0527251b2a0327072b5a0b571a5b0a56372a172b052b27153703270725071502150 0 7 (79087867400195) box30328_14_gram283 box30328_14_gram284
private theorem box30328_14_gram282_checked : box30328_14_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram282_run box30328_14_gram282_left_eq box30328_14_gram282_right_eq box30328_14_gram283_checked box30328_14_gram284_checked

def box30328_14_gram278 : Tree 12 := .split 11 0x72b5b2a0b052b2a0a0b571a5b0a7a1b5a0b5b0a5ba75 0 5 (194970399255025) box30328_14_gram279 box30328_14_gram282
private theorem box30328_14_gram278_checked : box30328_14_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram277_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram278_run box30328_14_gram278_left_eq box30328_14_gram278_right_eq box30328_14_gram279_checked box30328_14_gram282_checked

private def box30328_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram277_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75))).map Grid.toRows)
private def box30328_14_gram285_run0 : Option (Grid 12) := box30328_14_gram285_run0Rows.map Grid.ofRows
private theorem box30328_14_gram285_run0_eq : (box30328_14_gram277_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75)) = box30328_14_gram285_run0 := by decide +kernel

private theorem box30328_14_gram285_run : box30328_14_gram277_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75) = box30328_14_gram285_run0 :=
  box30328_14_gram285_run0_eq

private def box30328_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram285_run0 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram285_left : Option (Grid 12) := box30328_14_gram285_leftRows.map Grid.ofRows
private theorem box30328_14_gram285_left_eq : splitChild? row30328Orientation.signs box30328_14_gram285_run0 0 0 0 5 (194970399255025) false = box30328_14_gram285_left := by decide +kernel

private def box30328_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram285_run0 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram285_right : Option (Grid 12) := box30328_14_gram285_rightRows.map Grid.ofRows
private theorem box30328_14_gram285_right_eq : splitChild? row30328Orientation.signs box30328_14_gram285_run0 0 0 0 5 (194970399255025) true = box30328_14_gram285_right := by decide +kernel

private def box30328_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram285_left.bind (run row30328Orientation.signs 32 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b071327065207120b3107210a2b572b5b1a571a5b275a175a17231726072b052b271b07132707120721072b571a56372a172b27132707120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_14_gram286_run0 : Option (Grid 12) := box30328_14_gram286_run0Rows.map Grid.ofRows
private theorem box30328_14_gram286_run0_eq : (box30328_14_gram285_left.bind (run row30328Orientation.signs 32 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b071327065207120b3107210a2b572b5b1a571a5b275a175a17231726072b052b271b07132707120721072b571a56372a172b27132707120721072b571a5b0a5a152b2512150)) = box30328_14_gram286_run0 := by decide +kernel

private def box30328_14_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram286_run0.bind (run row30328Orientation.signs 32 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b07132706520))).map Grid.toRows)
private def box30328_14_gram286_run32 : Option (Grid 12) := box30328_14_gram286_run32Rows.map Grid.ofRows
private theorem box30328_14_gram286_run32_eq : (box30328_14_gram286_run0.bind (run row30328Orientation.signs 32 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b07132706520)) = box30328_14_gram286_run32 := by decide +kernel

private def box30328_14_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram286_run32.bind (run row30328Orientation.signs 18 0x608386738073607287528052637072608730763063b882b680b660738653825360726532))).map Grid.toRows)
private def box30328_14_gram286_run64 : Option (Grid 12) := box30328_14_gram286_run64Rows.map Grid.ofRows
private theorem box30328_14_gram286_run64_eq : (box30328_14_gram286_run32.bind (run row30328Orientation.signs 18 0x608386738073607287528052637072608730763063b882b680b660738653825360726532)) = box30328_14_gram286_run64 := by decide +kernel

private theorem box30328_14_gram286_run : box30328_14_gram285_left.bind (run row30328Orientation.signs 82 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b071327065207120b3107210a2b572b5b1a571a5b275a175a17231726072b052b271b07132707120721072b571a56372a172b27132707120721072b571a5b0a5a152b2512150) = box30328_14_gram286_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b071327065207120b3107210a2b572b5b1a571a5b275a175a17231726072b052b271b07132707120721072b571a56372a172b27132707120721072b571a5b0a5a152b2512150 box30328_14_gram286_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b07132706520 box30328_14_gram286_run32_eq (box30328_14_gram286_run64_eq))

def box30328_14_gram286 : Tree 12 := .close 82 0x608386738073607287528052637072608730763063b882b680b66073865382536072653282a072a032a0b310531063b8a8b7a3b731b786738073b071a05171b06370b31063b882b6a2b5b1a5867587656572a1723172a0726072b052b271b071327065207120b3107210a2b572b5b1a571a5b275a175a17231726072b052b271b07132707120721072b571a56372a172b27132707120721072b571a5b0a5a152b2512150
private theorem box30328_14_gram286_checked : box30328_14_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram286_run (by decide +kernel)

private def box30328_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram285_right.bind (run row30328Orientation.signs 15 0x8273a8b7867587656520637260723270721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_14_gram287_run0 : Option (Grid 12) := box30328_14_gram287_run0Rows.map Grid.ofRows
private theorem box30328_14_gram287_run0_eq : (box30328_14_gram285_right.bind (run row30328Orientation.signs 15 0x8273a8b7867587656520637260723270721072b571a5a152b052b2512150)) = box30328_14_gram287_run0 := by decide +kernel

private theorem box30328_14_gram287_run : box30328_14_gram285_right.bind (run row30328Orientation.signs 15 0x8273a8b7867587656520637260723270721072b571a5a152b052b2512150) = box30328_14_gram287_run0 :=
  box30328_14_gram287_run0_eq

private def box30328_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram287_run0 0 0 0 7 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram287_left : Option (Grid 12) := box30328_14_gram287_leftRows.map Grid.ofRows
private theorem box30328_14_gram287_left_eq : splitChild? row30328Orientation.signs box30328_14_gram287_run0 0 0 0 7 (79087867400195) false = box30328_14_gram287_left := by decide +kernel

private def box30328_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram287_run0 0 0 0 7 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram287_right : Option (Grid 12) := box30328_14_gram287_rightRows.map Grid.ofRows
private theorem box30328_14_gram287_right_eq : splitChild? row30328Orientation.signs box30328_14_gram287_run0 0 0 0 7 (79087867400195) true = box30328_14_gram287_right := by decide +kernel

private def box30328_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram287_left.bind (run row30328Orientation.signs 32 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051637031706520b310531063b8b37687658673a1723172a0726072b052b271b0716370327065207120721063b8b37672b5b1a571a5a1726072b271637071207210))).map Grid.toRows)
private def box30328_14_gram288_run0 : Option (Grid 12) := box30328_14_gram288_run0Rows.map Grid.ofRows
private theorem box30328_14_gram288_run0_eq : (box30328_14_gram287_left.bind (run row30328Orientation.signs 32 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051637031706520b310531063b8b37687658673a1723172a0726072b052b271b0716370327065207120721063b8b37672b5b1a571a5a1726072b271637071207210)) = box30328_14_gram288_run0 := by decide +kernel

private def box30328_14_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram288_run0.bind (run row30328Orientation.signs 20 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051))).map Grid.toRows)
private def box30328_14_gram288_run32 : Option (Grid 12) := box30328_14_gram288_run32Rows.map Grid.ofRows
private theorem box30328_14_gram288_run32_eq : (box30328_14_gram288_run0.bind (run row30328Orientation.signs 20 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051)) = box30328_14_gram288_run32 := by decide +kernel

private theorem box30328_14_gram288_run : box30328_14_gram287_left.bind (run row30328Orientation.signs 52 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051637031706520b310531063b8b37687658673a1723172a0726072b052b271b0716370327065207120721063b8b37672b5b1a571a5a1726072b271637071207210) = box30328_14_gram288_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051637031706520b310531063b8b37687658673a1723172a0726072b052b271b0716370327065207120721063b8b37672b5b1a571a5a1726072b271637071207210 box30328_14_gram288_run0_eq (box30328_14_gram288_run32_eq)

def box30328_14_gram288 : Tree 12 := .close 52 0x8076768586758765807387638732653282a087305310321063b882b680b6876586738073a853a051637031706520b310531063b8b37687658673a1723172a0726072b052b271b0716370327065207120721063b8b37672b5b1a571a5a1726072b271637071207210
private theorem box30328_14_gram288_checked : box30328_14_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram288_run (by decide +kernel)

private def box30328_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram287_right.bind (run row30328Orientation.signs 32 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072b0528052b2a082a072a0637032707130652063b882b6b376a2b572b5a0b5b0a58673a85331726072b052b2a072a063b8b376a0b5b0a5a0738073637053703270))).map Grid.toRows)
private def box30328_14_gram289_run0 : Option (Grid 12) := box30328_14_gram289_run0Rows.map Grid.ofRows
private theorem box30328_14_gram289_run0_eq : (box30328_14_gram287_right.bind (run row30328Orientation.signs 32 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072b0528052b2a082a072a0637032707130652063b882b6b376a2b572b5a0b5b0a58673a85331726072b052b2a072a063b8b376a0b5b0a5a0738073637053703270)) = box30328_14_gram289_run0 := by decide +kernel

private def box30328_14_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram289_run0.bind (run row30328Orientation.signs 32 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072))).map Grid.toRows)
private def box30328_14_gram289_run32 : Option (Grid 12) := box30328_14_gram289_run32Rows.map Grid.ofRows
private theorem box30328_14_gram289_run32_eq : (box30328_14_gram289_run0.bind (run row30328Orientation.signs 32 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072)) = box30328_14_gram289_run32 := by decide +kernel

private def box30328_14_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram289_run32.bind (run row30328Orientation.signs 2 0x85767685))).map Grid.toRows)
private def box30328_14_gram289_run64 : Option (Grid 12) := box30328_14_gram289_run64Rows.map Grid.ofRows
private theorem box30328_14_gram289_run64_eq : (box30328_14_gram289_run32.bind (run row30328Orientation.signs 2 0x85767685)) = box30328_14_gram289_run64 := by decide +kernel

private theorem box30328_14_gram289_run : box30328_14_gram287_right.bind (run row30328Orientation.signs 66 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072b0528052b2a082a072a0637032707130652063b882b6b376a2b572b5a0b5b0a58673a85331726072b052b2a072a063b8b376a0b5b0a5a0738073637053703270) = box30328_14_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072b0528052b2a082a072a0637032707130652063b882b6b376a2b572b5a0b5b0a58673a85331726072b052b2a072a063b8b376a0b5b0a5a0738073637053703270 box30328_14_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072 box30328_14_gram289_run32_eq (box30328_14_gram289_run64_eq))

def box30328_14_gram289 : Tree 12 := .close 66 0x857676858675876387326532637087305310321063b882b6b376867360736072805272a0637031708730713063b882b6b376a2b572b5a0b571a587658673a17231726072b0528052b2a082a072a0637032707130652063b882b6b376a2b572b5a0b5b0a58673a85331726072b052b2a072a063b8b376a0b5b0a5a0738073637053703270
private theorem box30328_14_gram289_checked : box30328_14_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram289_run (by decide +kernel)

def box30328_14_gram287 : Tree 12 := .split 15 0x8273a8b7867587656520637260723270721072b571a5a152b052b2512150 0 7 (79087867400195) box30328_14_gram288 box30328_14_gram289
private theorem box30328_14_gram287_checked : box30328_14_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram287_run box30328_14_gram287_left_eq box30328_14_gram287_right_eq box30328_14_gram288_checked box30328_14_gram289_checked

def box30328_14_gram285 : Tree 12 := .split 9 0x71303120327072a065b7b3a772b5a0b5ba75 0 5 (194970399255025) box30328_14_gram286 box30328_14_gram287
private theorem box30328_14_gram285_checked : box30328_14_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram285_run box30328_14_gram285_left_eq box30328_14_gram285_right_eq box30328_14_gram286_checked box30328_14_gram287_checked

def box30328_14_gram277 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram278 box30328_14_gram285
theorem box30328_14_gram277_checked : box30328_14_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram277_run box30328_14_gram277_left_eq box30328_14_gram277_right_eq box30328_14_gram278_checked box30328_14_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
