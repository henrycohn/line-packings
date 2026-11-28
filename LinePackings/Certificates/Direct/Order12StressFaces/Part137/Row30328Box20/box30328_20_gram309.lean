module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram309_run : box30328_20_gram308_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram308_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram308_left

private def box30328_20_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_left 0 0 0 5 (184759304999174) false).map Grid.toRows)
private def box30328_20_gram309_left : Option (Grid 12) := box30328_20_gram309_leftRows.map Grid.ofRows
private theorem box30328_20_gram309_left_eq : splitChild? row30328Orientation.signs box30328_20_gram308_left 0 0 0 5 (184759304999174) false = box30328_20_gram309_left := by decide +kernel

private def box30328_20_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_left 0 0 0 5 (184759304999174) true).map Grid.toRows)
private def box30328_20_gram309_right : Option (Grid 12) := box30328_20_gram309_rightRows.map Grid.ofRows
private theorem box30328_20_gram309_right_eq : splitChild? row30328Orientation.signs box30328_20_gram308_left 0 0 0 5 (184759304999174) true = box30328_20_gram309_right := by decide +kernel

private theorem box30328_20_gram310_run : box30328_20_gram309_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram309_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram309_left

private def box30328_20_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram309_left 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram310_left : Option (Grid 12) := box30328_20_gram310_leftRows.map Grid.ofRows
private theorem box30328_20_gram310_left_eq : splitChild? row30328Orientation.signs box30328_20_gram309_left 0 0 0 7 (93128684350646) false = box30328_20_gram310_left := by decide +kernel

private def box30328_20_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram309_left 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram310_right : Option (Grid 12) := box30328_20_gram310_rightRows.map Grid.ofRows
private theorem box30328_20_gram310_right_eq : splitChild? row30328Orientation.signs box30328_20_gram309_left 0 0 0 7 (93128684350646) true = box30328_20_gram310_right := by decide +kernel

private theorem box30328_20_gram311_run : box30328_20_gram310_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram310_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram310_left

private def box30328_20_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram310_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram311_left : Option (Grid 12) := box30328_20_gram311_leftRows.map Grid.ofRows
private theorem box30328_20_gram311_left_eq : splitChild? row30328Orientation.signs box30328_20_gram310_left 0 0 5 7 (-186531036850064) false = box30328_20_gram311_left := by decide +kernel

private def box30328_20_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram310_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram311_right : Option (Grid 12) := box30328_20_gram311_rightRows.map Grid.ofRows
private theorem box30328_20_gram311_right_eq : splitChild? row30328Orientation.signs box30328_20_gram310_left 0 0 5 7 (-186531036850064) true = box30328_20_gram311_right := by decide +kernel

private def box30328_20_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram311_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram312_run0 : Option (Grid 12) := box30328_20_gram312_run0Rows.map Grid.ofRows
private theorem box30328_20_gram312_run0_eq : (box30328_20_gram311_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram312_run0 := by decide +kernel

private theorem box30328_20_gram312_run : box30328_20_gram311_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram312_run0 :=
  box30328_20_gram312_run0_eq

def box30328_20_gram312 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram312_checked : box30328_20_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram312_run (by decide +kernel)

private def box30328_20_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram311_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram313_run0 : Option (Grid 12) := box30328_20_gram313_run0Rows.map Grid.ofRows
private theorem box30328_20_gram313_run0_eq : (box30328_20_gram311_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_20_gram313_run0 := by decide +kernel

private theorem box30328_20_gram313_run : box30328_20_gram311_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_20_gram313_run0 :=
  box30328_20_gram313_run0_eq

private def box30328_20_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram313_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram313_left : Option (Grid 12) := box30328_20_gram313_leftRows.map Grid.ofRows
private theorem box30328_20_gram313_left_eq : splitChild? row30328Orientation.signs box30328_20_gram313_run0 0 0 0 5 (173305477418108) false = box30328_20_gram313_left := by decide +kernel

private def box30328_20_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram313_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram313_right : Option (Grid 12) := box30328_20_gram313_rightRows.map Grid.ofRows
private theorem box30328_20_gram313_right_eq : splitChild? row30328Orientation.signs box30328_20_gram313_run0 0 0 0 5 (173305477418108) true = box30328_20_gram313_right := by decide +kernel

private def box30328_20_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram313_left.bind (run row30328Orientation.signs 23 0xa3726072b052a051a1b071b0b2a06520a0b5b052b2a072a032a0a370b0a5a051a1b0a0b5b0a56072b052a0512150))).map Grid.toRows)
private def box30328_20_gram314_run0 : Option (Grid 12) := box30328_20_gram314_run0Rows.map Grid.ofRows
private theorem box30328_20_gram314_run0_eq : (box30328_20_gram313_left.bind (run row30328Orientation.signs 23 0xa3726072b052a051a1b071b0b2a06520a0b5b052b2a072a032a0a370b0a5a051a1b0a0b5b0a56072b052a0512150)) = box30328_20_gram314_run0 := by decide +kernel

private theorem box30328_20_gram314_run : box30328_20_gram313_left.bind (run row30328Orientation.signs 23 0xa3726072b052a051a1b071b0b2a06520a0b5b052b2a072a032a0a370b0a5a051a1b0a0b5b0a56072b052a0512150) = box30328_20_gram314_run0 :=
  box30328_20_gram314_run0_eq

private def box30328_20_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram314_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram314_left : Option (Grid 12) := box30328_20_gram314_leftRows.map Grid.ofRows
private theorem box30328_20_gram314_left_eq : splitChild? row30328Orientation.signs box30328_20_gram314_run0 0 0 0 7 (81674856769580) false = box30328_20_gram314_left := by decide +kernel

private def box30328_20_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram314_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram314_right : Option (Grid 12) := box30328_20_gram314_rightRows.map Grid.ofRows
private theorem box30328_20_gram314_right_eq : splitChild? row30328Orientation.signs box30328_20_gram314_run0 0 0 0 7 (81674856769580) true = box30328_20_gram314_right := by decide +kernel

private def box30328_20_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram314_left.bind (run row30328Orientation.signs 32 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0b370a37063703170a8b73172a0726072b052b271b07187b071b072a032a0))).map Grid.toRows)
private def box30328_20_gram315_run0 : Option (Grid 12) := box30328_20_gram315_run0Rows.map Grid.ofRows
private theorem box30328_20_gram315_run0_eq : (box30328_20_gram314_left.bind (run row30328Orientation.signs 32 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0b370a37063703170a8b73172a0726072b052b271b07187b071b072a032a0)) = box30328_20_gram315_run0 := by decide +kernel

private def box30328_20_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram315_run0.bind (run row30328Orientation.signs 32 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b31053103210))).map Grid.toRows)
private def box30328_20_gram315_run32 : Option (Grid 12) := box30328_20_gram315_run32Rows.map Grid.ofRows
private theorem box30328_20_gram315_run32_eq : (box30328_20_gram315_run0.bind (run row30328Orientation.signs 32 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b31053103210)) = box30328_20_gram315_run32 := by decide +kernel

private def box30328_20_gram315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram315_run32.bind (run row30328Orientation.signs 15 0x853232a0a270723082b6327676b572b56385b265658386535382a372a072))).map Grid.toRows)
private def box30328_20_gram315_run64 : Option (Grid 12) := box30328_20_gram315_run64Rows.map Grid.ofRows
private theorem box30328_20_gram315_run64_eq : (box30328_20_gram315_run32.bind (run row30328Orientation.signs 15 0x853232a0a270723082b6327676b572b56385b265658386535382a372a072)) = box30328_20_gram315_run64 := by decide +kernel

private theorem box30328_20_gram315_run : box30328_20_gram314_left.bind (run row30328Orientation.signs 79 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0b370a37063703170a8b73172a0726072b052b271b07187b071b072a032a0) = box30328_20_gram315_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0b370a37063703170a8b73172a0726072b052b271b07187b071b072a032a0 box30328_20_gram315_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b31053103210 box30328_20_gram315_run32_eq (box30328_20_gram315_run64_eq))

def box30328_20_gram315 : Tree 12 := .close 79 0x853232a0a270723082b6327676b572b56385b265658386535382a372a07285326532a05165b082a072a06370321063b853b782b680b686738073a8538753a253a372a172a0726072b052b271a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0b370a37063703170a8b73172a0726072b052b271b07187b071b072a032a0
private theorem box30328_20_gram315_checked : box30328_20_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram314_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram315_run (by decide +kernel)

private def box30328_20_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram314_right.bind (run row30328Orientation.signs 27 0x652065836073865353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321031703172637053703270))).map Grid.toRows)
private def box30328_20_gram316_run0 : Option (Grid 12) := box30328_20_gram316_run0Rows.map Grid.ofRows
private theorem box30328_20_gram316_run0_eq : (box30328_20_gram314_right.bind (run row30328Orientation.signs 27 0x652065836073865353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321031703172637053703270)) = box30328_20_gram316_run0 := by decide +kernel

private theorem box30328_20_gram316_run : box30328_20_gram314_right.bind (run row30328Orientation.signs 27 0x652065836073865353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321031703172637053703270) = box30328_20_gram316_run0 :=
  box30328_20_gram316_run0_eq

def box30328_20_gram316 : Tree 12 := .close 27 0x652065836073865353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321031703172637053703270
private theorem box30328_20_gram316_checked : box30328_20_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram316_run (by decide +kernel)

def box30328_20_gram314 : Tree 12 := .split 23 0xa3726072b052a051a1b071b0b2a06520a0b5b052b2a072a032a0a370b0a5a051a1b0a0b5b0a56072b052a0512150 0 7 (81674856769580) box30328_20_gram315 box30328_20_gram316
private theorem box30328_20_gram314_checked : box30328_20_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram313_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram314_run box30328_20_gram314_left_eq box30328_20_gram314_right_eq box30328_20_gram315_checked box30328_20_gram316_checked

private def box30328_20_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram313_right.bind (run row30328Orientation.signs 13 0xa8b7a051a1b0a0b5b0a587536072b052b2715370725071502150))).map Grid.toRows)
private def box30328_20_gram317_run0 : Option (Grid 12) := box30328_20_gram317_run0Rows.map Grid.ofRows
private theorem box30328_20_gram317_run0_eq : (box30328_20_gram313_right.bind (run row30328Orientation.signs 13 0xa8b7a051a1b0a0b5b0a587536072b052b2715370725071502150)) = box30328_20_gram317_run0 := by decide +kernel

private theorem box30328_20_gram317_run : box30328_20_gram313_right.bind (run row30328Orientation.signs 13 0xa8b7a051a1b0a0b5b0a587536072b052b2715370725071502150) = box30328_20_gram317_run0 :=
  box30328_20_gram317_run0_eq

private def box30328_20_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram317_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram317_left : Option (Grid 12) := box30328_20_gram317_leftRows.map Grid.ofRows
private theorem box30328_20_gram317_left_eq : splitChild? row30328Orientation.signs box30328_20_gram317_run0 0 0 0 7 (81674856769580) false = box30328_20_gram317_left := by decide +kernel

private def box30328_20_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram317_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram317_right : Option (Grid 12) := box30328_20_gram317_rightRows.map Grid.ofRows
private theorem box30328_20_gram317_right_eq : splitChild? row30328Orientation.signs box30328_20_gram317_run0 0 0 0 7 (81674856769580) true = box30328_20_gram317_right := by decide +kernel

private def box30328_20_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram317_left.bind (run row30328Orientation.signs 32 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6b0a586738253b3a2a051a1b071b0b2a082a072a0b370a3706370327063b882b6a0b5b0a586738073a8538753b3a26072b052ba21b2a072a0a370637053703270))).map Grid.toRows)
private def box30328_20_gram318_run0 : Option (Grid 12) := box30328_20_gram318_run0Rows.map Grid.ofRows
private theorem box30328_20_gram318_run0_eq : (box30328_20_gram317_left.bind (run row30328Orientation.signs 32 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6b0a586738253b3a2a051a1b071b0b2a082a072a0b370a3706370327063b882b6a0b5b0a586738073a8538753b3a26072b052ba21b2a072a0a370637053703270)) = box30328_20_gram318_run0 := by decide +kernel

private def box30328_20_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram318_run0.bind (run row30328Orientation.signs 32 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6))).map Grid.toRows)
private def box30328_20_gram318_run32 : Option (Grid 12) := box30328_20_gram318_run32Rows.map Grid.ofRows
private theorem box30328_20_gram318_run32_eq : (box30328_20_gram318_run0.bind (run row30328Orientation.signs 32 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6)) = box30328_20_gram318_run32 := by decide +kernel

private def box30328_20_gram318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram318_run32.bind (run row30328Orientation.signs 6 0x206565836073865353828532))).map Grid.toRows)
private def box30328_20_gram318_run64 : Option (Grid 12) := box30328_20_gram318_run64Rows.map Grid.ofRows
private theorem box30328_20_gram318_run64_eq : (box30328_20_gram318_run32.bind (run row30328Orientation.signs 6 0x206565836073865353828532)) = box30328_20_gram318_run64 := by decide +kernel

private theorem box30328_20_gram318_run : box30328_20_gram317_left.bind (run row30328Orientation.signs 70 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6b0a586738253b3a2a051a1b071b0b2a082a072a0b370a3706370327063b882b6a0b5b0a586738073a8538753b3a26072b052ba21b2a072a0a370637053703270) = box30328_20_gram318_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6b0a586738253b3a2a051a1b071b0b2a082a072a0b370a3706370327063b882b6a0b5b0a586738073a8538753b3a26072b052ba21b2a072a0a370637053703270 box30328_20_gram318_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6 box30328_20_gram318_run32_eq (box30328_20_gram318_run64_eq))

def box30328_20_gram318 : Tree 12 := .close 70 0x20656583607386535382853265326370763063b882b6b3a5867387538253b37063708730b3105310321063b88653b3a28672a3726072b0528052b2a072a0b370327031706520312063b882b6b0a586738253b3a2a051a1b071b0b2a082a072a0b370a3706370327063b882b6a0b5b0a586738073a8538753b3a26072b052ba21b2a072a0a370637053703270
private theorem box30328_20_gram318_checked : box30328_20_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram318_run (by decide +kernel)

private def box30328_20_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram317_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram319_run0 : Option (Grid 12) := box30328_20_gram319_run0Rows.map Grid.ofRows
private theorem box30328_20_gram319_run0_eq : (box30328_20_gram317_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram319_run0 := by decide +kernel

private theorem box30328_20_gram319_run : box30328_20_gram317_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram319_run0 :=
  box30328_20_gram319_run0_eq

def box30328_20_gram319 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram319_checked : box30328_20_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram319_run (by decide +kernel)

def box30328_20_gram317 : Tree 12 := .split 13 0xa8b7a051a1b0a0b5b0a587536072b052b2715370725071502150 0 7 (81674856769580) box30328_20_gram318 box30328_20_gram319
private theorem box30328_20_gram317_checked : box30328_20_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram313_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram317_run box30328_20_gram317_left_eq box30328_20_gram317_right_eq box30328_20_gram318_checked box30328_20_gram319_checked

def box30328_20_gram313 : Tree 12 := .split 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (173305477418108) box30328_20_gram314 box30328_20_gram317
private theorem box30328_20_gram313_checked : box30328_20_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram313_run box30328_20_gram313_left_eq box30328_20_gram313_right_eq box30328_20_gram314_checked box30328_20_gram317_checked

def box30328_20_gram311 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram312 box30328_20_gram313
private theorem box30328_20_gram311_checked : box30328_20_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram310_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram311_run box30328_20_gram311_left_eq box30328_20_gram311_right_eq box30328_20_gram312_checked box30328_20_gram313_checked

private def box30328_20_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram310_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram320_run0 : Option (Grid 12) := box30328_20_gram320_run0Rows.map Grid.ofRows
private theorem box30328_20_gram320_run0_eq : (box30328_20_gram310_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram320_run0 := by decide +kernel

private theorem box30328_20_gram320_run : box30328_20_gram310_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram320_run0 :=
  box30328_20_gram320_run0_eq

def box30328_20_gram320 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram320_checked : box30328_20_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram320_run (by decide +kernel)

def box30328_20_gram310 : Tree 12 := .split 0 0x0 0 7 (93128684350646) box30328_20_gram311 box30328_20_gram320
private theorem box30328_20_gram310_checked : box30328_20_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram310_run box30328_20_gram310_left_eq box30328_20_gram310_right_eq box30328_20_gram311_checked box30328_20_gram320_checked

private def box30328_20_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram309_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram321_run0 : Option (Grid 12) := box30328_20_gram321_run0Rows.map Grid.ofRows
private theorem box30328_20_gram321_run0_eq : (box30328_20_gram309_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram321_run0 := by decide +kernel

private theorem box30328_20_gram321_run : box30328_20_gram309_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram321_run0 :=
  box30328_20_gram321_run0_eq

def box30328_20_gram321 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram321_checked : box30328_20_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram321_run (by decide +kernel)

def box30328_20_gram309 : Tree 12 := .split 0 0x0 0 5 (184759304999174) box30328_20_gram310 box30328_20_gram321
theorem box30328_20_gram309_checked : box30328_20_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram309_run box30328_20_gram309_left_eq box30328_20_gram309_right_eq box30328_20_gram310_checked box30328_20_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
