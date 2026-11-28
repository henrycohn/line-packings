module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram305_left.bind (run row30328Orientation.signs 3 0xa672b0522150))).map Grid.toRows)
private def box30328_25_gram306_run0 : Option (Grid 12) := box30328_25_gram306_run0Rows.map Grid.ofRows
private theorem box30328_25_gram306_run0_eq : (box30328_25_gram305_left.bind (run row30328Orientation.signs 3 0xa672b0522150)) = box30328_25_gram306_run0 := by decide +kernel

private theorem box30328_25_gram306_run : box30328_25_gram305_left.bind (run row30328Orientation.signs 3 0xa672b0522150) = box30328_25_gram306_run0 :=
  box30328_25_gram306_run0_eq

private def box30328_25_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram306_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram306_left : Option (Grid 12) := box30328_25_gram306_leftRows.map Grid.ofRows
private theorem box30328_25_gram306_left_eq : splitChild? row30328Orientation.signs box30328_25_gram306_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram306_left := by decide +kernel

private def box30328_25_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram306_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram306_right : Option (Grid 12) := box30328_25_gram306_rightRows.map Grid.ofRows
private theorem box30328_25_gram306_right_eq : splitChild? row30328Orientation.signs box30328_25_gram306_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram306_right := by decide +kernel

private def box30328_25_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram306_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75))).map Grid.toRows)
private def box30328_25_gram307_run0 : Option (Grid 12) := box30328_25_gram307_run0Rows.map Grid.ofRows
private theorem box30328_25_gram307_run0_eq : (box30328_25_gram306_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75)) = box30328_25_gram307_run0 := by decide +kernel

private theorem box30328_25_gram307_run : box30328_25_gram306_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75) = box30328_25_gram307_run0 :=
  box30328_25_gram307_run0_eq

private def box30328_25_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram307_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram307_left : Option (Grid 12) := box30328_25_gram307_leftRows.map Grid.ofRows
private theorem box30328_25_gram307_left_eq : splitChild? row30328Orientation.signs box30328_25_gram307_run0 0 0 0 7 (106521794291261) false = box30328_25_gram307_left := by decide +kernel

private def box30328_25_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram307_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram307_right : Option (Grid 12) := box30328_25_gram307_rightRows.map Grid.ofRows
private theorem box30328_25_gram307_right_eq : splitChild? row30328Orientation.signs box30328_25_gram307_run0 0 0 0 7 (106521794291261) true = box30328_25_gram307_right := by decide +kernel

private def box30328_25_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram307_left.bind (run row30328Orientation.signs 6 0x72a06372a072327071207210))).map Grid.toRows)
private def box30328_25_gram308_run0 : Option (Grid 12) := box30328_25_gram308_run0Rows.map Grid.ofRows
private theorem box30328_25_gram308_run0_eq : (box30328_25_gram307_left.bind (run row30328Orientation.signs 6 0x72a06372a072327071207210)) = box30328_25_gram308_run0 := by decide +kernel

private theorem box30328_25_gram308_run : box30328_25_gram307_left.bind (run row30328Orientation.signs 6 0x72a06372a072327071207210) = box30328_25_gram308_run0 :=
  box30328_25_gram308_run0_eq

private def box30328_25_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram308_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram308_left : Option (Grid 12) := box30328_25_gram308_leftRows.map Grid.ofRows
private theorem box30328_25_gram308_left_eq : splitChild? row30328Orientation.signs box30328_25_gram308_run0 0 0 0 5 (129203739988456) false = box30328_25_gram308_left := by decide +kernel

private def box30328_25_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram308_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram308_right : Option (Grid 12) := box30328_25_gram308_rightRows.map Grid.ofRows
private theorem box30328_25_gram308_right_eq : splitChild? row30328Orientation.signs box30328_25_gram308_run0 0 0 0 5 (129203739988456) true = box30328_25_gram308_right := by decide +kernel

private def box30328_25_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram308_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150))).map Grid.toRows)
private def box30328_25_gram309_run0 : Option (Grid 12) := box30328_25_gram309_run0Rows.map Grid.ofRows
private theorem box30328_25_gram309_run0_eq : (box30328_25_gram308_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150)) = box30328_25_gram309_run0 := by decide +kernel

private theorem box30328_25_gram309_run : box30328_25_gram308_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150) = box30328_25_gram309_run0 :=
  box30328_25_gram309_run0_eq

def box30328_25_gram309 : Tree 12 := .close 8 0x52707250721071a5a172712072102150
private theorem box30328_25_gram309_checked : box30328_25_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram308_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram309_run (by decide +kernel)

private def box30328_25_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram308_right.bind (run row30328Orientation.signs 32 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5b1a5b275a17587656572317271207210b0a772b571a5a1726072b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150))).map Grid.toRows)
private def box30328_25_gram310_run0 : Option (Grid 12) := box30328_25_gram310_run0Rows.map Grid.ofRows
private theorem box30328_25_gram310_run0_eq : (box30328_25_gram308_right.bind (run row30328Orientation.signs 32 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5b1a5b275a17587656572317271207210b0a772b571a5a1726072b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150)) = box30328_25_gram310_run0 := by decide +kernel

private def box30328_25_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram310_run0.bind (run row30328Orientation.signs 18 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5))).map Grid.toRows)
private def box30328_25_gram310_run32 : Option (Grid 12) := box30328_25_gram310_run32Rows.map Grid.ofRows
private theorem box30328_25_gram310_run32_eq : (box30328_25_gram310_run0.bind (run row30328Orientation.signs 18 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5)) = box30328_25_gram310_run32 := by decide +kernel

private theorem box30328_25_gram310_run : box30328_25_gram308_right.bind (run row30328Orientation.signs 50 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5b1a5b275a17587656572317271207210b0a772b571a5a1726072b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150) = box30328_25_gram310_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5b1a5b275a17587656572317271207210b0a772b571a5a1726072b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150 box30328_25_gram310_run0_eq (box30328_25_gram310_run32_eq)

def box30328_25_gram310 : Tree 12 := .close 50 0x765353626352653263b86583865363725310321063b8867363a2b37063703170b310a2b5b1a5b275a17587656572317271207210b0a772b571a5a1726072b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150
private theorem box30328_25_gram310_checked : box30328_25_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram310_run (by decide +kernel)

def box30328_25_gram308 : Tree 12 := .split 6 0x72a06372a072327071207210 0 5 (129203739988456) box30328_25_gram309 box30328_25_gram310
private theorem box30328_25_gram308_checked : box30328_25_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram308_run box30328_25_gram308_left_eq box30328_25_gram308_right_eq box30328_25_gram309_checked box30328_25_gram310_checked

private def box30328_25_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram307_right.bind (run row30328Orientation.signs 9 0x72a0a07272a0a07272a07120a073a0727230))).map Grid.toRows)
private def box30328_25_gram311_run0 : Option (Grid 12) := box30328_25_gram311_run0Rows.map Grid.ofRows
private theorem box30328_25_gram311_run0_eq : (box30328_25_gram307_right.bind (run row30328Orientation.signs 9 0x72a0a07272a0a07272a07120a073a0727230)) = box30328_25_gram311_run0 := by decide +kernel

private theorem box30328_25_gram311_run : box30328_25_gram307_right.bind (run row30328Orientation.signs 9 0x72a0a07272a0a07272a07120a073a0727230) = box30328_25_gram311_run0 :=
  box30328_25_gram311_run0_eq

private def box30328_25_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram311_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram311_left : Option (Grid 12) := box30328_25_gram311_leftRows.map Grid.ofRows
private theorem box30328_25_gram311_left_eq : splitChild? row30328Orientation.signs box30328_25_gram311_run0 0 0 0 5 (129203739988456) false = box30328_25_gram311_left := by decide +kernel

private def box30328_25_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram311_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram311_right : Option (Grid 12) := box30328_25_gram311_rightRows.map Grid.ofRows
private theorem box30328_25_gram311_right_eq : splitChild? row30328Orientation.signs box30328_25_gram311_run0 0 0 0 5 (129203739988456) true = box30328_25_gram311_right := by decide +kernel

private def box30328_25_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram311_left.bind (run row30328Orientation.signs 32 0x653263b865838653865063b88673807387536572637265b05320321053b7b073b3a03170a3723172a0726072b052b271b071a0513270721071a5a172712031207210b0a771a5a1722150))).map Grid.toRows)
private def box30328_25_gram312_run0 : Option (Grid 12) := box30328_25_gram312_run0Rows.map Grid.ofRows
private theorem box30328_25_gram312_run0_eq : (box30328_25_gram311_left.bind (run row30328Orientation.signs 32 0x653263b865838653865063b88673807387536572637265b05320321053b7b073b3a03170a3723172a0726072b052b271b071a0513270721071a5a172712031207210b0a771a5a1722150)) = box30328_25_gram312_run0 := by decide +kernel

private def box30328_25_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram312_run0.bind (run row30328Orientation.signs 5 0x653263b8658386538650))).map Grid.toRows)
private def box30328_25_gram312_run32 : Option (Grid 12) := box30328_25_gram312_run32Rows.map Grid.ofRows
private theorem box30328_25_gram312_run32_eq : (box30328_25_gram312_run0.bind (run row30328Orientation.signs 5 0x653263b8658386538650)) = box30328_25_gram312_run32 := by decide +kernel

private theorem box30328_25_gram312_run : box30328_25_gram311_left.bind (run row30328Orientation.signs 37 0x653263b865838653865063b88673807387536572637265b05320321053b7b073b3a03170a3723172a0726072b052b271b071a0513270721071a5a172712031207210b0a771a5a1722150) = box30328_25_gram312_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x653263b865838653865063b88673807387536572637265b05320321053b7b073b3a03170a3723172a0726072b052b271b071a0513270721071a5a172712031207210b0a771a5a1722150 box30328_25_gram312_run0_eq (box30328_25_gram312_run32_eq)

def box30328_25_gram312 : Tree 12 := .close 37 0x653263b865838653865063b88673807387536572637265b05320321053b7b073b3a03170a3723172a0726072b052b271b071a0513270721071a5a172712031207210b0a771a5a1722150
private theorem box30328_25_gram312_checked : box30328_25_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram312_run (by decide +kernel)

private def box30328_25_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram311_right.bind (run row30328Orientation.signs 32 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370b073a372b3a032a0b073a372a0726072b3a072a032a0a372a072b052b271a0513270721071a5a172721071a5a172721071a5b0a5a1727120312071a5a1722150))).map Grid.toRows)
private def box30328_25_gram313_run0 : Option (Grid 12) := box30328_25_gram313_run0Rows.map Grid.ofRows
private theorem box30328_25_gram313_run0_eq : (box30328_25_gram311_right.bind (run row30328Orientation.signs 32 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370b073a372b3a032a0b073a372a0726072b3a072a032a0a372a072b052b271a0513270721071a5a172721071a5a172721071a5b0a5a1727120312071a5a1722150)) = box30328_25_gram313_run0 := by decide +kernel

private def box30328_25_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram313_run0.bind (run row30328Orientation.signs 32 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370))).map Grid.toRows)
private def box30328_25_gram313_run32 : Option (Grid 12) := box30328_25_gram313_run32Rows.map Grid.ofRows
private theorem box30328_25_gram313_run32_eq : (box30328_25_gram313_run0.bind (run row30328Orientation.signs 32 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370)) = box30328_25_gram313_run32 := by decide +kernel

private def box30328_25_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram313_run32.bind (run row30328Orientation.signs 4 0x60b882b680b66085))).map Grid.toRows)
private def box30328_25_gram313_run64 : Option (Grid 12) := box30328_25_gram313_run64Rows.map Grid.ofRows
private theorem box30328_25_gram313_run64_eq : (box30328_25_gram313_run32.bind (run row30328Orientation.signs 4 0x60b882b680b66085)) = box30328_25_gram313_run64 := by decide +kernel

private theorem box30328_25_gram313_run : box30328_25_gram311_right.bind (run row30328Orientation.signs 68 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370b073a372b3a032a0b073a372a0726072b3a072a032a0a372a072b052b271a0513270721071a5a172721071a5a172721071a5b0a5a1727120312071a5a1722150) = box30328_25_gram313_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370b073a372b3a032a0b073a372a0726072b3a072a032a0a372a072b052b271a0513270721071a5a172721071a5a172721071a5b0a5a1727120312071a5a1722150 box30328_25_gram313_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370 box30328_25_gram313_run32_eq (box30328_25_gram313_run64_eq))

private def box30328_25_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram313_run64 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram313_left : Option (Grid 12) := box30328_25_gram313_leftRows.map Grid.ofRows
private theorem box30328_25_gram313_left_eq : splitChild? row30328Orientation.signs box30328_25_gram313_run64 0 0 5 7 (-157321016203784) false = box30328_25_gram313_left := by decide +kernel

private def box30328_25_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram313_run64 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram313_right : Option (Grid 12) := box30328_25_gram313_rightRows.map Grid.ofRows
private theorem box30328_25_gram313_right_eq : splitChild? row30328Orientation.signs box30328_25_gram313_run64 0 0 5 7 (-157321016203784) true = box30328_25_gram313_right := by decide +kernel

private def box30328_25_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram313_left.bind (run row30328Orientation.signs 4 0x8560865085206520))).map Grid.toRows)
private def box30328_25_gram314_run0 : Option (Grid 12) := box30328_25_gram314_run0Rows.map Grid.ofRows
private theorem box30328_25_gram314_run0_eq : (box30328_25_gram313_left.bind (run row30328Orientation.signs 4 0x8560865085206520)) = box30328_25_gram314_run0 := by decide +kernel

private theorem box30328_25_gram314_run : box30328_25_gram313_left.bind (run row30328Orientation.signs 4 0x8560865085206520) = box30328_25_gram314_run0 :=
  box30328_25_gram314_run0_eq

def box30328_25_gram314 : Tree 12 := .close 4 0x8560865085206520
private theorem box30328_25_gram314_checked : box30328_25_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram313_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram314_run (by decide +kernel)

private def box30328_25_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram313_right.bind (run row30328Orientation.signs 4 0x8560865085206520))).map Grid.toRows)
private def box30328_25_gram315_run0 : Option (Grid 12) := box30328_25_gram315_run0Rows.map Grid.ofRows
private theorem box30328_25_gram315_run0_eq : (box30328_25_gram313_right.bind (run row30328Orientation.signs 4 0x8560865085206520)) = box30328_25_gram315_run0 := by decide +kernel

private theorem box30328_25_gram315_run : box30328_25_gram313_right.bind (run row30328Orientation.signs 4 0x8560865085206520) = box30328_25_gram315_run0 :=
  box30328_25_gram315_run0_eq

def box30328_25_gram315 : Tree 12 := .close 4 0x8560865085206520
private theorem box30328_25_gram315_checked : box30328_25_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram313_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram315_run (by decide +kernel)

def box30328_25_gram313 : Tree 12 := .split 68 0x60b882b680b66085658380738653637260728762653272a063b882b6637286a08073a8538753a2538253a672a372823053103210a8b780738753317053b7317271b072a032a0b370b073a372b3a032a0b073a372a0726072b3a072a032a0a372a072b052b271a0513270721071a5a172721071a5a172721071a5b0a5a1727120312071a5a1722150 5 7 (-157321016203784) box30328_25_gram314 box30328_25_gram315
private theorem box30328_25_gram313_checked : box30328_25_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram313_run box30328_25_gram313_left_eq box30328_25_gram313_right_eq box30328_25_gram314_checked box30328_25_gram315_checked

def box30328_25_gram311 : Tree 12 := .split 9 0x72a0a07272a0a07272a07120a073a0727230 0 5 (129203739988456) box30328_25_gram312 box30328_25_gram313
private theorem box30328_25_gram311_checked : box30328_25_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram307_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram311_run box30328_25_gram311_left_eq box30328_25_gram311_right_eq box30328_25_gram312_checked box30328_25_gram313_checked

def box30328_25_gram307 : Tree 12 := .split 4 0x71a5a051a1b5ba75 0 7 (106521794291261) box30328_25_gram308 box30328_25_gram311
private theorem box30328_25_gram307_checked : box30328_25_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram307_run box30328_25_gram307_left_eq box30328_25_gram307_right_eq box30328_25_gram308_checked box30328_25_gram311_checked

private def box30328_25_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram306_right.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a0b5ba75))).map Grid.toRows)
private def box30328_25_gram316_run0 : Option (Grid 12) := box30328_25_gram316_run0Rows.map Grid.ofRows
private theorem box30328_25_gram316_run0_eq : (box30328_25_gram306_right.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a0b5ba75)) = box30328_25_gram316_run0 := by decide +kernel

private def box30328_25_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram316_run0.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120))).map Grid.toRows)
private def box30328_25_gram316_run32 : Option (Grid 12) := box30328_25_gram316_run32Rows.map Grid.ofRows
private theorem box30328_25_gram316_run32_eq : (box30328_25_gram316_run0.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120)) = box30328_25_gram316_run32 := by decide +kernel

private def box30328_25_gram316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram316_run32.bind (run row30328Orientation.signs 6 0xa0b7b0a772b571a5b052a051))).map Grid.toRows)
private def box30328_25_gram316_run64 : Option (Grid 12) := box30328_25_gram316_run64Rows.map Grid.ofRows
private theorem box30328_25_gram316_run64_eq : (box30328_25_gram316_run32.bind (run row30328Orientation.signs 6 0xa0b7b0a772b571a5b052a051)) = box30328_25_gram316_run64 := by decide +kernel

private theorem box30328_25_gram316_run : box30328_25_gram306_right.bind (run row30328Orientation.signs 70 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a0b5ba75) = box30328_25_gram316_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a0b5ba75 box30328_25_gram316_run0_eq (run_from_eq row30328Orientation.signs 32 6 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120 box30328_25_gram316_run32_eq (box30328_25_gram316_run64_eq))

private def box30328_25_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram316_run64 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram316_left : Option (Grid 12) := box30328_25_gram316_leftRows.map Grid.ofRows
private theorem box30328_25_gram316_left_eq : splitChild? row30328Orientation.signs box30328_25_gram316_run64 0 0 0 7 (106521794291261) false = box30328_25_gram316_left := by decide +kernel

private def box30328_25_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram316_run64 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram316_right : Option (Grid 12) := box30328_25_gram316_rightRows.map Grid.ofRows
private theorem box30328_25_gram316_right_eq : splitChild? row30328Orientation.signs box30328_25_gram316_run64 0 0 0 7 (106521794291261) true = box30328_25_gram316_right := by decide +kernel

private def box30328_25_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram316_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_25_gram317_run0 : Option (Grid 12) := box30328_25_gram317_run0Rows.map Grid.ofRows
private theorem box30328_25_gram317_run0_eq : (box30328_25_gram316_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_25_gram317_run0 := by decide +kernel

private theorem box30328_25_gram317_run : box30328_25_gram316_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_25_gram317_run0 :=
  box30328_25_gram317_run0_eq

def box30328_25_gram317 : Tree 12 := .close 3 0x517071507120
private theorem box30328_25_gram317_checked : box30328_25_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram316_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram317_run (by decide +kernel)

private def box30328_25_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram316_right.bind (run row30328Orientation.signs 32 0x76535382653282a0321063b853b782b6a2b58073a8538653657272a0b370637031705320b310321063b8a8b753b731b7b0a7b1a571a58675b275a1758765657263726072a05171b0b3a072a032a0a370a1207120))).map Grid.toRows)
private def box30328_25_gram318_run0 : Option (Grid 12) := box30328_25_gram318_run0Rows.map Grid.ofRows
private theorem box30328_25_gram318_run0_eq : (box30328_25_gram316_right.bind (run row30328Orientation.signs 32 0x76535382653282a0321063b853b782b6a2b58073a8538653657272a0b370637031705320b310321063b8a8b753b731b7b0a7b1a571a58675b275a1758765657263726072a05171b0b3a072a032a0a370a1207120)) = box30328_25_gram318_run0 := by decide +kernel

private def box30328_25_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram318_run0.bind (run row30328Orientation.signs 10 0x76535382653282a0321063b853b782b6a2b58073))).map Grid.toRows)
private def box30328_25_gram318_run32 : Option (Grid 12) := box30328_25_gram318_run32Rows.map Grid.ofRows
private theorem box30328_25_gram318_run32_eq : (box30328_25_gram318_run0.bind (run row30328Orientation.signs 10 0x76535382653282a0321063b853b782b6a2b58073)) = box30328_25_gram318_run32 := by decide +kernel

private theorem box30328_25_gram318_run : box30328_25_gram316_right.bind (run row30328Orientation.signs 42 0x76535382653282a0321063b853b782b6a2b58073a8538653657272a0b370637031705320b310321063b8a8b753b731b7b0a7b1a571a58675b275a1758765657263726072a05171b0b3a072a032a0a370a1207120) = box30328_25_gram318_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x76535382653282a0321063b853b782b6a2b58073a8538653657272a0b370637031705320b310321063b8a8b753b731b7b0a7b1a571a58675b275a1758765657263726072a05171b0b3a072a032a0a370a1207120 box30328_25_gram318_run0_eq (box30328_25_gram318_run32_eq)

def box30328_25_gram318 : Tree 12 := .close 42 0x76535382653282a0321063b853b782b6a2b58073a8538653657272a0b370637031705320b310321063b8a8b753b731b7b0a7b1a571a58675b275a1758765657263726072a05171b0b3a072a032a0a370a1207120
private theorem box30328_25_gram318_checked : box30328_25_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram316_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram318_run (by decide +kernel)

def box30328_25_gram316 : Tree 12 := .split 70 0xa0b7b0a772b571a5b052a051a120b210a0b7b3a7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a0b5ba75 0 7 (106521794291261) box30328_25_gram317 box30328_25_gram318
private theorem box30328_25_gram316_checked : box30328_25_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram316_run box30328_25_gram316_left_eq box30328_25_gram316_right_eq box30328_25_gram317_checked box30328_25_gram318_checked

def box30328_25_gram306 : Tree 12 := .split 3 0xa672b0522150 5 7 (-147067109458813) box30328_25_gram307 box30328_25_gram316
theorem box30328_25_gram306_checked : box30328_25_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram305_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram306_run box30328_25_gram306_left_eq box30328_25_gram306_right_eq box30328_25_gram307_checked box30328_25_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
