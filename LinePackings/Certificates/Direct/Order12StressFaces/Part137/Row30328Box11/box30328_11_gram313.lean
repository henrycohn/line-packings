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
private theorem box30328_11_gram313_run : box30328_11_gram299_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram299_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram299_right

private def box30328_11_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram299_right 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram313_left : Option (Grid 12) := box30328_11_gram313_leftRows.map Grid.ofRows
private theorem box30328_11_gram313_left_eq : splitChild? row30328Orientation.signs box30328_11_gram299_right 0 0 0 7 (136074157382387) false = box30328_11_gram313_left := by decide +kernel

private def box30328_11_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram299_right 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram313_right : Option (Grid 12) := box30328_11_gram313_rightRows.map Grid.ofRows
private theorem box30328_11_gram313_right_eq : splitChild? row30328Orientation.signs box30328_11_gram299_right 0 0 0 7 (136074157382387) true = box30328_11_gram313_right := by decide +kernel

private def box30328_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram313_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0))).map Grid.toRows)
private def box30328_11_gram314_run0 : Option (Grid 12) := box30328_11_gram314_run0Rows.map Grid.ofRows
private theorem box30328_11_gram314_run0_eq : (box30328_11_gram313_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0)) = box30328_11_gram314_run0 := by decide +kernel

private theorem box30328_11_gram314_run : box30328_11_gram313_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0) = box30328_11_gram314_run0 :=
  box30328_11_gram314_run0_eq

private def box30328_11_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram314_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram314_left : Option (Grid 12) := box30328_11_gram314_leftRows.map Grid.ofRows
private theorem box30328_11_gram314_left_eq : splitChild? row30328Orientation.signs box30328_11_gram314_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram314_left := by decide +kernel

private def box30328_11_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram314_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram314_right : Option (Grid 12) := box30328_11_gram314_rightRows.map Grid.ofRows
private theorem box30328_11_gram314_right_eq : splitChild? row30328Orientation.signs box30328_11_gram314_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram314_right := by decide +kernel

private def box30328_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram314_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram315_run0 : Option (Grid 12) := box30328_11_gram315_run0Rows.map Grid.ofRows
private theorem box30328_11_gram315_run0_eq : (box30328_11_gram314_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75)) = box30328_11_gram315_run0 := by decide +kernel

private def box30328_11_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram315_run0.bind (run row30328Orientation.signs 28 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a0))).map Grid.toRows)
private def box30328_11_gram315_run32 : Option (Grid 12) := box30328_11_gram315_run32Rows.map Grid.ofRows
private theorem box30328_11_gram315_run32_eq : (box30328_11_gram315_run0.bind (run row30328Orientation.signs 28 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a0)) = box30328_11_gram315_run32 := by decide +kernel

private theorem box30328_11_gram315_run : box30328_11_gram314_left.bind (run row30328Orientation.signs 60 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75) = box30328_11_gram315_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75 box30328_11_gram315_run0_eq (box30328_11_gram315_run32_eq)

private def box30328_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram315_run32 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram315_left : Option (Grid 12) := box30328_11_gram315_leftRows.map Grid.ofRows
private theorem box30328_11_gram315_left_eq : splitChild? row30328Orientation.signs box30328_11_gram315_run32 0 0 0 5 (147729214248674) false = box30328_11_gram315_left := by decide +kernel

private def box30328_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram315_run32 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram315_right : Option (Grid 12) := box30328_11_gram315_rightRows.map Grid.ofRows
private theorem box30328_11_gram315_right_eq : splitChild? row30328Orientation.signs box30328_11_gram315_run32 0 0 0 5 (147729214248674) true = box30328_11_gram315_right := by decide +kernel

private def box30328_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram315_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7b07380738753a67231726072b3a072a032a07130531053b7a0b571a5a3723172b052a051a1b0b3a0b2a072a03120a0b571a5b073b052a051a1b0b3a0b2a02150))).map Grid.toRows)
private def box30328_11_gram316_run0 : Option (Grid 12) := box30328_11_gram316_run0Rows.map Grid.ofRows
private theorem box30328_11_gram316_run0_eq : (box30328_11_gram315_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7b07380738753a67231726072b3a072a032a07130531053b7a0b571a5a3723172b052a051a1b0b3a0b2a072a03120a0b571a5b073b052a051a1b0b3a0b2a02150)) = box30328_11_gram316_run0 := by decide +kernel

private def box30328_11_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram316_run0.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7))).map Grid.toRows)
private def box30328_11_gram316_run32 : Option (Grid 12) := box30328_11_gram316_run32Rows.map Grid.ofRows
private theorem box30328_11_gram316_run32_eq : (box30328_11_gram316_run0.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7)) = box30328_11_gram316_run32 := by decide +kernel

private theorem box30328_11_gram316_run : box30328_11_gram315_left.bind (run row30328Orientation.signs 56 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7b07380738753a67231726072b3a072a032a07130531053b7a0b571a5a3723172b052a051a1b0b3a0b2a072a03120a0b571a5b073b052a051a1b0b3a0b2a02150) = box30328_11_gram316_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7b07380738753a67231726072b3a072a032a07130531053b7a0b571a5a3723172b052a051a1b0b3a0b2a072a03120a0b571a5b073b052a051a1b0b3a0b2a02150 box30328_11_gram316_run0_eq (box30328_11_gram316_run32_eq)

def box30328_11_gram316 : Tree 12 := .close 56 0x80738762805272a082b6a253a37286a08073a8538753a253825353103210a8b7a3b78753b370317082307130321053b7b07380738753a67231726072b3a072a032a07130531053b7a0b571a5a3723172b052a051a1b0b3a0b2a072a03120a0b571a5b073b052a051a1b0b3a0b2a02150
private theorem box30328_11_gram316_checked : box30328_11_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram316_run (by decide +kernel)

private def box30328_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram315_right.bind (run row30328Orientation.signs 32 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a02150))).map Grid.toRows)
private def box30328_11_gram317_run0 : Option (Grid 12) := box30328_11_gram317_run0Rows.map Grid.ofRows
private theorem box30328_11_gram317_run0_eq : (box30328_11_gram315_right.bind (run row30328Orientation.signs 32 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a02150)) = box30328_11_gram317_run0 := by decide +kernel

private def box30328_11_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram317_run0.bind (run row30328Orientation.signs 30 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310))).map Grid.toRows)
private def box30328_11_gram317_run32 : Option (Grid 12) := box30328_11_gram317_run32Rows.map Grid.ofRows
private theorem box30328_11_gram317_run32_eq : (box30328_11_gram317_run0.bind (run row30328Orientation.signs 30 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310)) = box30328_11_gram317_run32 := by decide +kernel

private theorem box30328_11_gram317_run : box30328_11_gram315_right.bind (run row30328Orientation.signs 62 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a02150) = box30328_11_gram317_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a02150 box30328_11_gram317_run0_eq (box30328_11_gram317_run32_eq)

def box30328_11_gram317 : Tree 12 := .close 62 0x7063605263b865878675873065206073805263b882b686a0a8538253a672a8b08230a8b7a3b7b073807387536372b052a051a1b0b3a0b2a032a05310a3b753b7a0b5b0733172b0526052b3a0b2a072a032a07130a0b571a56572a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a02150
private theorem box30328_11_gram317_checked : box30328_11_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram317_run (by decide +kernel)

def box30328_11_gram315 : Tree 12 := .split 60 0xa0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75 0 5 (147729214248674) box30328_11_gram316 box30328_11_gram317
private theorem box30328_11_gram315_checked : box30328_11_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram315_run box30328_11_gram315_left_eq box30328_11_gram315_right_eq box30328_11_gram316_checked box30328_11_gram317_checked

private def box30328_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram314_right.bind (run row30328Orientation.signs 10 0xa0b586758073a8b765b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_11_gram318_run0 : Option (Grid 12) := box30328_11_gram318_run0Rows.map Grid.ofRows
private theorem box30328_11_gram318_run0_eq : (box30328_11_gram314_right.bind (run row30328Orientation.signs 10 0xa0b586758073a8b765b765a7b3a7b0a787b5ba75)) = box30328_11_gram318_run0 := by decide +kernel

private theorem box30328_11_gram318_run : box30328_11_gram314_right.bind (run row30328Orientation.signs 10 0xa0b586758073a8b765b765a7b3a7b0a787b5ba75) = box30328_11_gram318_run0 :=
  box30328_11_gram318_run0_eq

private def box30328_11_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram318_run0 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram318_left : Option (Grid 12) := box30328_11_gram318_leftRows.map Grid.ofRows
private theorem box30328_11_gram318_left_eq : splitChild? row30328Orientation.signs box30328_11_gram318_run0 0 0 0 5 (147729214248674) false = box30328_11_gram318_left := by decide +kernel

private def box30328_11_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram318_run0 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram318_right : Option (Grid 12) := box30328_11_gram318_rightRows.map Grid.ofRows
private theorem box30328_11_gram318_right_eq : splitChild? row30328Orientation.signs box30328_11_gram318_run0 0 0 0 5 (147729214248674) true = box30328_11_gram318_right := by decide +kernel

private def box30328_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram318_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_11_gram319_run0 : Option (Grid 12) := box30328_11_gram319_run0Rows.map Grid.ofRows
private theorem box30328_11_gram319_run0_eq : (box30328_11_gram318_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_11_gram319_run0 := by decide +kernel

private theorem box30328_11_gram319_run : box30328_11_gram318_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_11_gram319_run0 :=
  box30328_11_gram319_run0_eq

private def box30328_11_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram319_run0 0 0 0 7 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram319_left : Option (Grid 12) := box30328_11_gram319_leftRows.map Grid.ofRows
private theorem box30328_11_gram319_left_eq : splitChild? row30328Orientation.signs box30328_11_gram319_run0 0 0 0 7 (124419100516100) false = box30328_11_gram319_left := by decide +kernel

private def box30328_11_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram319_run0 0 0 0 7 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram319_right : Option (Grid 12) := box30328_11_gram319_rightRows.map Grid.ofRows
private theorem box30328_11_gram319_right_eq : splitChild? row30328Orientation.signs box30328_11_gram319_run0 0 0 0 7 (124419100516100) true = box30328_11_gram319_right := by decide +kernel

private def box30328_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram319_left.bind (run row30328Orientation.signs 32 0x7653538285728732653272a032a082508230531063b8a3b753b782b680b6a2b58675b2756572a051b3a07210a0b7b2a7b0a771a5a372a17231726072b052b27172a032707120))).map Grid.toRows)
private def box30328_11_gram320_run0 : Option (Grid 12) := box30328_11_gram320_run0Rows.map Grid.ofRows
private theorem box30328_11_gram320_run0_eq : (box30328_11_gram319_left.bind (run row30328Orientation.signs 32 0x7653538285728732653272a032a082508230531063b8a3b753b782b680b6a2b58675b2756572a051b3a07210a0b7b2a7b0a771a5a372a17231726072b052b27172a032707120)) = box30328_11_gram320_run0 := by decide +kernel

private def box30328_11_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram320_run0.bind (run row30328Orientation.signs 3 0x765353828572))).map Grid.toRows)
private def box30328_11_gram320_run32 : Option (Grid 12) := box30328_11_gram320_run32Rows.map Grid.ofRows
private theorem box30328_11_gram320_run32_eq : (box30328_11_gram320_run0.bind (run row30328Orientation.signs 3 0x765353828572)) = box30328_11_gram320_run32 := by decide +kernel

private theorem box30328_11_gram320_run : box30328_11_gram319_left.bind (run row30328Orientation.signs 35 0x7653538285728732653272a032a082508230531063b8a3b753b782b680b6a2b58675b2756572a051b3a07210a0b7b2a7b0a771a5a372a17231726072b052b27172a032707120) = box30328_11_gram320_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7653538285728732653272a032a082508230531063b8a3b753b782b680b6a2b58675b2756572a051b3a07210a0b7b2a7b0a771a5a372a17231726072b052b27172a032707120 box30328_11_gram320_run0_eq (box30328_11_gram320_run32_eq)

def box30328_11_gram320 : Tree 12 := .close 35 0x7653538285728732653272a032a082508230531063b8a3b753b782b680b6a2b58675b2756572a051b3a07210a0b7b2a7b0a771a5a372a17231726072b052b27172a032707120
private theorem box30328_11_gram320_checked : box30328_11_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram319_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram320_run (by decide +kernel)

private def box30328_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram319_right.bind (run row30328Orientation.signs 32 0x658363727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230))).map Grid.toRows)
private def box30328_11_gram321_run0 : Option (Grid 12) := box30328_11_gram321_run0Rows.map Grid.ofRows
private theorem box30328_11_gram321_run0_eq : (box30328_11_gram319_right.bind (run row30328Orientation.signs 32 0x658363727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230)) = box30328_11_gram321_run0 := by decide +kernel

private theorem box30328_11_gram321_run : box30328_11_gram319_right.bind (run row30328Orientation.signs 32 0x658363727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230) = box30328_11_gram321_run0 :=
  box30328_11_gram321_run0_eq

def box30328_11_gram321 : Tree 12 := .close 32 0x658363727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230
private theorem box30328_11_gram321_checked : box30328_11_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram319_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram321_run (by decide +kernel)

def box30328_11_gram319 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (124419100516100) box30328_11_gram320 box30328_11_gram321
private theorem box30328_11_gram319_checked : box30328_11_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram318_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram319_run box30328_11_gram319_left_eq box30328_11_gram319_right_eq box30328_11_gram320_checked box30328_11_gram321_checked

private def box30328_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram318_right.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052327086507120b210a0b5b0a5605272a02150))).map Grid.toRows)
private def box30328_11_gram322_run0 : Option (Grid 12) := box30328_11_gram322_run0Rows.map Grid.ofRows
private theorem box30328_11_gram322_run0_eq : (box30328_11_gram318_right.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052327086507120b210a0b5b0a5605272a02150)) = box30328_11_gram322_run0 := by decide +kernel

private def box30328_11_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_run0.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130))).map Grid.toRows)
private def box30328_11_gram322_run32 : Option (Grid 12) := box30328_11_gram322_run32Rows.map Grid.ofRows
private theorem box30328_11_gram322_run32_eq : (box30328_11_gram322_run0.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130)) = box30328_11_gram322_run32 := by decide +kernel

private def box30328_11_gram322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_run32.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073))).map Grid.toRows)
private def box30328_11_gram322_run64 : Option (Grid 12) := box30328_11_gram322_run64Rows.map Grid.ofRows
private theorem box30328_11_gram322_run64_eq : (box30328_11_gram322_run32.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073)) = box30328_11_gram322_run64 := by decide +kernel

private def box30328_11_gram322_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_run64.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052))).map Grid.toRows)
private def box30328_11_gram322_run96 : Option (Grid 12) := box30328_11_gram322_run96Rows.map Grid.ofRows
private theorem box30328_11_gram322_run96_eq : (box30328_11_gram322_run64.bind (run row30328Orientation.signs 32 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052)) = box30328_11_gram322_run96 := by decide +kernel

private def box30328_11_gram322_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_run96.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_11_gram322_run128 : Option (Grid 12) := box30328_11_gram322_run128Rows.map Grid.ofRows
private theorem box30328_11_gram322_run128_eq : (box30328_11_gram322_run96.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_11_gram322_run128 := by decide +kernel

private theorem box30328_11_gram322_run : box30328_11_gram318_right.bind (run row30328Orientation.signs 129 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052327086507120b210a0b5b0a5605272a02150) = box30328_11_gram322_run128 :=
  run_from_eq row30328Orientation.signs 32 97 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052327086507120b210a0b5b0a5605272a02150 box30328_11_gram322_run0_eq (run_from_eq row30328Orientation.signs 32 65 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130 box30328_11_gram322_run32_eq (run_from_eq row30328Orientation.signs 32 33 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073 box30328_11_gram322_run64_eq (run_from_eq row30328Orientation.signs 32 1 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052 box30328_11_gram322_run96_eq (box30328_11_gram322_run128_eq))))

private def box30328_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram322_run128 0 0 0 7 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram322_left : Option (Grid 12) := box30328_11_gram322_leftRows.map Grid.ofRows
private theorem box30328_11_gram322_left_eq : splitChild? row30328Orientation.signs box30328_11_gram322_run128 0 0 0 7 (124419100516100) false = box30328_11_gram322_left := by decide +kernel

private def box30328_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram322_run128 0 0 0 7 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram322_right : Option (Grid 12) := box30328_11_gram322_rightRows.map Grid.ofRows
private theorem box30328_11_gram322_right_eq : splitChild? row30328Orientation.signs box30328_11_gram322_run128 0 0 0 7 (124419100516100) true = box30328_11_gram322_right := by decide +kernel

private def box30328_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_left.bind (run row30328Orientation.signs 32 0x32a8a8b7a3b782b6b386a2b56385b2758765b2656583726386536372653272a0b370b3105310321063b8a0b7b0a7a2b572b5b3a5b1a58675b2756572a372a172b052b27172a032a031705310))).map Grid.toRows)
private def box30328_11_gram323_run0 : Option (Grid 12) := box30328_11_gram323_run0Rows.map Grid.ofRows
private theorem box30328_11_gram323_run0_eq : (box30328_11_gram322_left.bind (run row30328Orientation.signs 32 0x32a8a8b7a3b782b6b386a2b56385b2758765b2656583726386536372653272a0b370b3105310321063b8a0b7b0a7a2b572b5b3a5b1a58675b2756572a372a172b052b27172a032a031705310)) = box30328_11_gram323_run0 := by decide +kernel

private def box30328_11_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram323_run0.bind (run row30328Orientation.signs 6 0x32a8a8b7a3b782b6b386a2b5))).map Grid.toRows)
private def box30328_11_gram323_run32 : Option (Grid 12) := box30328_11_gram323_run32Rows.map Grid.ofRows
private theorem box30328_11_gram323_run32_eq : (box30328_11_gram323_run0.bind (run row30328Orientation.signs 6 0x32a8a8b7a3b782b6b386a2b5)) = box30328_11_gram323_run32 := by decide +kernel

private theorem box30328_11_gram323_run : box30328_11_gram322_left.bind (run row30328Orientation.signs 38 0x32a8a8b7a3b782b6b386a2b56385b2758765b2656583726386536372653272a0b370b3105310321063b8a0b7b0a7a2b572b5b3a5b1a58675b2756572a372a172b052b27172a032a031705310) = box30328_11_gram323_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x32a8a8b7a3b782b6b386a2b56385b2758765b2656583726386536372653272a0b370b3105310321063b8a0b7b0a7a2b572b5b3a5b1a58675b2756572a372a172b052b27172a032a031705310 box30328_11_gram323_run0_eq (box30328_11_gram323_run32_eq)

def box30328_11_gram323 : Tree 12 := .close 38 0x32a8a8b7a3b782b6b386a2b56385b2758765b2656583726386536372653272a0b370b3105310321063b8a0b7b0a7a2b572b5b3a5b1a58675b2756572a372a172b052b27172a032a031705310
private theorem box30328_11_gram323_checked : box30328_11_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram322_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram323_run (by decide +kernel)

private def box30328_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram322_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a37286a072a05310321063b853b7a2b5a0b5b3a58673b073a0738073a853a672a3726072b052a8b0b3a0b2a072a032a063703170723071305310))).map Grid.toRows)
private def box30328_11_gram324_run0 : Option (Grid 12) := box30328_11_gram324_run0Rows.map Grid.ofRows
private theorem box30328_11_gram324_run0_eq : (box30328_11_gram322_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a37286a072a05310321063b853b7a2b5a0b5b3a58673b073a0738073a853a672a3726072b052a8b0b3a0b2a072a032a063703170723071305310)) = box30328_11_gram324_run0 := by decide +kernel

private def box30328_11_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram324_run0.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_11_gram324_run32 : Option (Grid 12) := box30328_11_gram324_run32Rows.map Grid.ofRows
private theorem box30328_11_gram324_run32_eq : (box30328_11_gram324_run0.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_11_gram324_run32 := by decide +kernel

private theorem box30328_11_gram324_run : box30328_11_gram322_right.bind (run row30328Orientation.signs 34 0x763063b8b3a586536572a37286a072a05310321063b853b7a2b5a0b5b3a58673b073a0738073a853a672a3726072b052a8b0b3a0b2a072a032a063703170723071305310) = box30328_11_gram324_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x763063b8b3a586536572a37286a072a05310321063b853b7a2b5a0b5b3a58673b073a0738073a853a672a3726072b052a8b0b3a0b2a072a032a063703170723071305310 box30328_11_gram324_run0_eq (box30328_11_gram324_run32_eq)

def box30328_11_gram324 : Tree 12 := .close 34 0x763063b8b3a586536572a37286a072a05310321063b853b7a2b5a0b5b3a58673b073a0738073a853a672a3726072b052a8b0b3a0b2a072a032a063703170723071305310
private theorem box30328_11_gram324_checked : box30328_11_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram324_run (by decide +kernel)

def box30328_11_gram322 : Tree 12 := .split 129 0x63b8a3b753b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052327086507120b210a0b5b0a5605272a02150 0 7 (124419100516100) box30328_11_gram323 box30328_11_gram324
private theorem box30328_11_gram322_checked : box30328_11_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram318_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram322_run box30328_11_gram322_left_eq box30328_11_gram322_right_eq box30328_11_gram323_checked box30328_11_gram324_checked

def box30328_11_gram318 : Tree 12 := .split 10 0xa0b586758073a8b765b765a7b3a7b0a787b5ba75 0 5 (147729214248674) box30328_11_gram319 box30328_11_gram322
private theorem box30328_11_gram318_checked : box30328_11_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram318_run box30328_11_gram318_left_eq box30328_11_gram318_right_eq box30328_11_gram319_checked box30328_11_gram322_checked

def box30328_11_gram314 : Tree 12 := .split 5 0x637272a03270a07272a0 5 7 (-139553239845029) box30328_11_gram315 box30328_11_gram318
private theorem box30328_11_gram314_checked : box30328_11_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram313_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram314_run box30328_11_gram314_left_eq box30328_11_gram314_right_eq box30328_11_gram315_checked box30328_11_gram318_checked

private def box30328_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram313_right.bind (run row30328Orientation.signs 11 0xb076a072605272a06372a072a0738073327072507230))).map Grid.toRows)
private def box30328_11_gram325_run0 : Option (Grid 12) := box30328_11_gram325_run0Rows.map Grid.ofRows
private theorem box30328_11_gram325_run0_eq : (box30328_11_gram313_right.bind (run row30328Orientation.signs 11 0xb076a072605272a06372a072a0738073327072507230)) = box30328_11_gram325_run0 := by decide +kernel

private theorem box30328_11_gram325_run : box30328_11_gram313_right.bind (run row30328Orientation.signs 11 0xb076a072605272a06372a072a0738073327072507230) = box30328_11_gram325_run0 :=
  box30328_11_gram325_run0_eq

private def box30328_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram325_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram325_left : Option (Grid 12) := box30328_11_gram325_leftRows.map Grid.ofRows
private theorem box30328_11_gram325_left_eq : splitChild? row30328Orientation.signs box30328_11_gram325_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram325_left := by decide +kernel

private def box30328_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram325_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram325_right : Option (Grid 12) := box30328_11_gram325_rightRows.map Grid.ofRows
private theorem box30328_11_gram325_right_eq : splitChild? row30328Orientation.signs box30328_11_gram325_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram325_right := by decide +kernel

private def box30328_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram325_left.bind (run row30328Orientation.signs 28 0x80b6b0868073b052605287b086b086a0b2a0a0b58073a6726572b0526052a8b087b0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075657272a0))).map Grid.toRows)
private def box30328_11_gram326_run0 : Option (Grid 12) := box30328_11_gram326_run0Rows.map Grid.ofRows
private theorem box30328_11_gram326_run0_eq : (box30328_11_gram325_left.bind (run row30328Orientation.signs 28 0x80b6b0868073b052605287b086b086a0b2a0a0b58073a6726572b0526052a8b087b0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075657272a0)) = box30328_11_gram326_run0 := by decide +kernel

private theorem box30328_11_gram326_run : box30328_11_gram325_left.bind (run row30328Orientation.signs 28 0x80b6b0868073b052605287b086b086a0b2a0a0b58073a6726572b0526052a8b087b0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075657272a0) = box30328_11_gram326_run0 :=
  box30328_11_gram326_run0_eq

def box30328_11_gram326 : Tree 12 := .close 28 0x80b6b0868073b052605287b086b086a0b2a0a0b58073a6726572b0526052a8b087b0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075657272a0
private theorem box30328_11_gram326_checked : box30328_11_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram326_run (by decide +kernel)

private def box30328_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram325_right.bind (run row30328Orientation.signs 32 0x87658730652060738052605263b882b686a0b3a0b2a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_11_gram327_run0 : Option (Grid 12) := box30328_11_gram327_run0Rows.map Grid.ofRows
private theorem box30328_11_gram327_run0_eq : (box30328_11_gram325_right.bind (run row30328Orientation.signs 32 0x87658730652060738052605263b882b686a0b3a0b2a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba756572a07272a0)) = box30328_11_gram327_run0 := by decide +kernel

private def box30328_11_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram327_run0.bind (run row30328Orientation.signs 7 0x87658730652060738052605263b8))).map Grid.toRows)
private def box30328_11_gram327_run32 : Option (Grid 12) := box30328_11_gram327_run32Rows.map Grid.ofRows
private theorem box30328_11_gram327_run32_eq : (box30328_11_gram327_run0.bind (run row30328Orientation.signs 7 0x87658730652060738052605263b8)) = box30328_11_gram327_run32 := by decide +kernel

private theorem box30328_11_gram327_run : box30328_11_gram325_right.bind (run row30328Orientation.signs 39 0x87658730652060738052605263b882b686a0b3a0b2a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba756572a07272a0) = box30328_11_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x87658730652060738052605263b882b686a0b3a0b2a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba756572a07272a0 box30328_11_gram327_run0_eq (box30328_11_gram327_run32_eq)

def box30328_11_gram327 : Tree 12 := .close 39 0x87658730652060738052605263b882b686a0b3a0b2a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba756572a07272a0
private theorem box30328_11_gram327_checked : box30328_11_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram327_run (by decide +kernel)

def box30328_11_gram325 : Tree 12 := .split 11 0xb076a072605272a06372a072a0738073327072507230 5 7 (-139553239845029) box30328_11_gram326 box30328_11_gram327
private theorem box30328_11_gram325_checked : box30328_11_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram313_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram325_run box30328_11_gram325_left_eq box30328_11_gram325_right_eq box30328_11_gram326_checked box30328_11_gram327_checked

def box30328_11_gram313 : Tree 12 := .split 0 0x0 0 7 (136074157382387) box30328_11_gram314 box30328_11_gram325
theorem box30328_11_gram313_checked : box30328_11_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram313_run box30328_11_gram313_left_eq box30328_11_gram313_right_eq box30328_11_gram314_checked box30328_11_gram325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
