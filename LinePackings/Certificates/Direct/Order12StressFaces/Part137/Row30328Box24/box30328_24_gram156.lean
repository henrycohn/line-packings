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
private theorem box30328_24_gram156_run : box30328_24_gram155_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram155_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram155_left

private def box30328_24_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram155_left 0 0 5 7 (-167131380693633) false).map Grid.toRows)
private def box30328_24_gram156_left : Option (Grid 12) := box30328_24_gram156_leftRows.map Grid.ofRows
private theorem box30328_24_gram156_left_eq : splitChild? row30328Orientation.signs box30328_24_gram155_left 0 0 5 7 (-167131380693633) false = box30328_24_gram156_left := by decide +kernel

private def box30328_24_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram155_left 0 0 5 7 (-167131380693633) true).map Grid.toRows)
private def box30328_24_gram156_right : Option (Grid 12) := box30328_24_gram156_rightRows.map Grid.ofRows
private theorem box30328_24_gram156_right_eq : splitChild? row30328Orientation.signs box30328_24_gram155_left 0 0 5 7 (-167131380693633) true = box30328_24_gram156_right := by decide +kernel

private def box30328_24_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram156_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram157_run0 : Option (Grid 12) := box30328_24_gram157_run0Rows.map Grid.ofRows
private theorem box30328_24_gram157_run0_eq : (box30328_24_gram156_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_24_gram157_run0 := by decide +kernel

private theorem box30328_24_gram157_run : box30328_24_gram156_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_24_gram157_run0 :=
  box30328_24_gram157_run0_eq

private def box30328_24_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram157_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram157_left : Option (Grid 12) := box30328_24_gram157_leftRows.map Grid.ofRows
private theorem box30328_24_gram157_left_eq : splitChild? row30328Orientation.signs box30328_24_gram157_run0 0 0 0 5 (140224205541154) false = box30328_24_gram157_left := by decide +kernel

private def box30328_24_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram157_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram157_right : Option (Grid 12) := box30328_24_gram157_rightRows.map Grid.ofRows
private theorem box30328_24_gram157_right_eq : splitChild? row30328Orientation.signs box30328_24_gram157_run0 0 0 0 5 (140224205541154) true = box30328_24_gram157_right := by decide +kernel

private def box30328_24_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram157_left.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram158_run0 : Option (Grid 12) := box30328_24_gram158_run0Rows.map Grid.ofRows
private theorem box30328_24_gram158_run0_eq : (box30328_24_gram157_left.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_24_gram158_run0 := by decide +kernel

private def box30328_24_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram158_run0.bind (run row30328Orientation.signs 31 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072))).map Grid.toRows)
private def box30328_24_gram158_run32 : Option (Grid 12) := box30328_24_gram158_run32Rows.map Grid.ofRows
private theorem box30328_24_gram158_run32_eq : (box30328_24_gram158_run0.bind (run row30328Orientation.signs 31 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072)) = box30328_24_gram158_run32 := by decide +kernel

private theorem box30328_24_gram158_run : box30328_24_gram157_left.bind (run row30328Orientation.signs 63 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_24_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_24_gram158_run0_eq (box30328_24_gram158_run32_eq)

private def box30328_24_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram158_run32 0 0 0 7 (49511756793628) false).map Grid.toRows)
private def box30328_24_gram158_left : Option (Grid 12) := box30328_24_gram158_leftRows.map Grid.ofRows
private theorem box30328_24_gram158_left_eq : splitChild? row30328Orientation.signs box30328_24_gram158_run32 0 0 0 7 (49511756793628) false = box30328_24_gram158_left := by decide +kernel

private def box30328_24_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram158_run32 0 0 0 7 (49511756793628) true).map Grid.toRows)
private def box30328_24_gram158_right : Option (Grid 12) := box30328_24_gram158_rightRows.map Grid.ofRows
private theorem box30328_24_gram158_right_eq : splitChild? row30328Orientation.signs box30328_24_gram158_run32 0 0 0 7 (49511756793628) true = box30328_24_gram158_right := by decide +kernel

private def box30328_24_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram158_left.bind (run row30328Orientation.signs 10 0xa075a0727052507171b075a072a0a270b1707120))).map Grid.toRows)
private def box30328_24_gram159_run0 : Option (Grid 12) := box30328_24_gram159_run0Rows.map Grid.ofRows
private theorem box30328_24_gram159_run0_eq : (box30328_24_gram158_left.bind (run row30328Orientation.signs 10 0xa075a0727052507171b075a072a0a270b1707120)) = box30328_24_gram159_run0 := by decide +kernel

private theorem box30328_24_gram159_run : box30328_24_gram158_left.bind (run row30328Orientation.signs 10 0xa075a0727052507171b075a072a0a270b1707120) = box30328_24_gram159_run0 :=
  box30328_24_gram159_run0_eq

def box30328_24_gram159 : Tree 12 := .close 10 0xa075a0727052507171b075a072a0a270b1707120
private theorem box30328_24_gram159_checked : box30328_24_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram159_run (by decide +kernel)

private def box30328_24_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram158_right.bind (run row30328Orientation.signs 32 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372a07260726052b07165b071b072a032a075ba92a672b571a5a672a372a072b071a6b0ba5075ba72b571a56072b07171b072a032a0ba5075baa072b07172a0a370))).map Grid.toRows)
private def box30328_24_gram160_run0 : Option (Grid 12) := box30328_24_gram160_run0Rows.map Grid.ofRows
private theorem box30328_24_gram160_run0_eq : (box30328_24_gram158_right.bind (run row30328Orientation.signs 32 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372a07260726052b07165b071b072a032a075ba92a672b571a5a672a372a072b071a6b0ba5075ba72b571a56072b07171b072a032a0ba5075baa072b07172a0a370)) = box30328_24_gram160_run0 := by decide +kernel

private def box30328_24_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram160_run0.bind (run row30328Orientation.signs 13 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372))).map Grid.toRows)
private def box30328_24_gram160_run32 : Option (Grid 12) := box30328_24_gram160_run32Rows.map Grid.ofRows
private theorem box30328_24_gram160_run32_eq : (box30328_24_gram160_run0.bind (run row30328Orientation.signs 13 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372)) = box30328_24_gram160_run32 := by decide +kernel

private theorem box30328_24_gram160_run : box30328_24_gram158_right.bind (run row30328Orientation.signs 45 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372a07260726052b07165b071b072a032a075ba92a672b571a5a672a372a072b071a6b0ba5075ba72b571a56072b07171b072a032a0ba5075baa072b07172a0a370) = box30328_24_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372a07260726052b07165b071b072a032a075ba92a672b571a5a672a372a072b071a6b0ba5075ba72b571a56072b07171b072a032a0ba5075baa072b07172a0a370 box30328_24_gram160_run0_eq (box30328_24_gram160_run32_eq)

private def box30328_24_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram160_run32 0 0 5 7 (-188712463482960) false).map Grid.toRows)
private def box30328_24_gram160_left : Option (Grid 12) := box30328_24_gram160_leftRows.map Grid.ofRows
private theorem box30328_24_gram160_left_eq : splitChild? row30328Orientation.signs box30328_24_gram160_run32 0 0 5 7 (-188712463482960) false = box30328_24_gram160_left := by decide +kernel

private def box30328_24_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram160_run32 0 0 5 7 (-188712463482960) true).map Grid.toRows)
private def box30328_24_gram160_right : Option (Grid 12) := box30328_24_gram160_rightRows.map Grid.ofRows
private theorem box30328_24_gram160_right_eq : splitChild? row30328Orientation.signs box30328_24_gram160_run32 0 0 5 7 (-188712463482960) true = box30328_24_gram160_right := by decide +kernel

private def box30328_24_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram160_left.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a07290726072605286b1b07176b065b071b0b9a097a072a032a0b3703170b31053b731b790a2a3726172a0726072b07171b0b3a072a032a0a270b170217072b571a5ba75a37232a0))).map Grid.toRows)
private def box30328_24_gram161_run0 : Option (Grid 12) := box30328_24_gram161_run0Rows.map Grid.ofRows
private theorem box30328_24_gram161_run0_eq : (box30328_24_gram160_left.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a07290726072605286b1b07176b065b071b0b9a097a072a032a0b3703170b31053b731b790a2a3726172a0726072b07171b0b3a072a032a0a270b170217072b571a5ba75a37232a0)) = box30328_24_gram161_run0 := by decide +kernel

private def box30328_24_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram161_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a072907260726052))).map Grid.toRows)
private def box30328_24_gram161_run32 : Option (Grid 12) := box30328_24_gram161_run32Rows.map Grid.ofRows
private theorem box30328_24_gram161_run32_eq : (box30328_24_gram161_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a072907260726052)) = box30328_24_gram161_run32 := by decide +kernel

private def box30328_24_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram161_run32.bind (run row30328Orientation.signs 4 0x9184987291728732))).map Grid.toRows)
private def box30328_24_gram161_run64 : Option (Grid 12) := box30328_24_gram161_run64Rows.map Grid.ofRows
private theorem box30328_24_gram161_run64_eq : (box30328_24_gram161_run32.bind (run row30328Orientation.signs 4 0x9184987291728732)) = box30328_24_gram161_run64 := by decide +kernel

private theorem box30328_24_gram161_run : box30328_24_gram160_left.bind (run row30328Orientation.signs 68 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a07290726072605286b1b07176b065b071b0b9a097a072a032a0b3703170b31053b731b790a2a3726172a0726072b07171b0b3a072a032a0a270b170217072b571a5ba75a37232a0) = box30328_24_gram161_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a07290726072605286b1b07176b065b071b0b9a097a072a032a0b3703170b31053b731b790a2a3726172a0726072b07171b0b3a072a032a0a270b170217072b571a5ba75a37232a0 box30328_24_gram161_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a072907260726052 box30328_24_gram161_run32_eq (box30328_24_gram161_run64_eq))

def box30328_24_gram161 : Tree 12 := .close 68 0x918498729172873297a032a08730813082b680b69276907680738653a3726372605276b065b097a0b2a072a032a063b853b790b69076876586536572a3726372a07290726072605286b1b07176b065b071b0b9a097a072a032a0b3703170b31053b731b790a2a3726172a0726072b07171b0b3a072a032a0a270b170217072b571a5ba75a37232a0
private theorem box30328_24_gram161_checked : box30328_24_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram161_run (by decide +kernel)

private def box30328_24_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram160_right.bind (run row30328Orientation.signs 3 0x20a772b5a075))).map Grid.toRows)
private def box30328_24_gram162_run0 : Option (Grid 12) := box30328_24_gram162_run0Rows.map Grid.ofRows
private theorem box30328_24_gram162_run0_eq : (box30328_24_gram160_right.bind (run row30328Orientation.signs 3 0x20a772b5a075)) = box30328_24_gram162_run0 := by decide +kernel

private theorem box30328_24_gram162_run : box30328_24_gram160_right.bind (run row30328Orientation.signs 3 0x20a772b5a075) = box30328_24_gram162_run0 :=
  box30328_24_gram162_run0_eq

def box30328_24_gram162 : Tree 12 := .close 3 0x20a772b5a075
private theorem box30328_24_gram162_checked : box30328_24_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram162_run (by decide +kernel)

def box30328_24_gram160 : Tree 12 := .split 45 0xa37232a0a37232a0a37232a0a37232a0a37276b032a072b5a372a07260726052b07165b071b072a032a075ba92a672b571a5a672a372a072b071a6b0ba5075ba72b571a56072b07171b072a032a0ba5075baa072b07172a0a370 5 7 (-188712463482960) box30328_24_gram161 box30328_24_gram162
private theorem box30328_24_gram160_checked : box30328_24_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram160_run box30328_24_gram160_left_eq box30328_24_gram160_right_eq box30328_24_gram161_checked box30328_24_gram162_checked

def box30328_24_gram158 : Tree 12 := .split 63 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0ba70712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 0 7 (49511756793628) box30328_24_gram159 box30328_24_gram160
private theorem box30328_24_gram158_checked : box30328_24_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram158_run box30328_24_gram158_left_eq box30328_24_gram158_right_eq box30328_24_gram159_checked box30328_24_gram160_checked

private def box30328_24_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram157_right.bind (run row30328Orientation.signs 4 0xb052a05140512150))).map Grid.toRows)
private def box30328_24_gram163_run0 : Option (Grid 12) := box30328_24_gram163_run0Rows.map Grid.ofRows
private theorem box30328_24_gram163_run0_eq : (box30328_24_gram157_right.bind (run row30328Orientation.signs 4 0xb052a05140512150)) = box30328_24_gram163_run0 := by decide +kernel

private theorem box30328_24_gram163_run : box30328_24_gram157_right.bind (run row30328Orientation.signs 4 0xb052a05140512150) = box30328_24_gram163_run0 :=
  box30328_24_gram163_run0_eq

private def box30328_24_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram163_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
private def box30328_24_gram163_left : Option (Grid 12) := box30328_24_gram163_leftRows.map Grid.ofRows
private theorem box30328_24_gram163_left_eq : splitChild? row30328Orientation.signs box30328_24_gram163_run0 0 0 0 7 (49315370295797) false = box30328_24_gram163_left := by decide +kernel

private def box30328_24_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram163_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
private def box30328_24_gram163_right : Option (Grid 12) := box30328_24_gram163_rightRows.map Grid.ofRows
private theorem box30328_24_gram163_right_eq : splitChild? row30328Orientation.signs box30328_24_gram163_run0 0 0 0 7 (49315370295797) true = box30328_24_gram163_right := by decide +kernel

private def box30328_24_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram163_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5a672a172a072b052b271a051a1b071b072a0ba7072b5b2a5b0a5a072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_24_gram164_run0 : Option (Grid 12) := box30328_24_gram164_run0Rows.map Grid.ofRows
private theorem box30328_24_gram164_run0_eq : (box30328_24_gram163_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5a672a172a072b052b271a051a1b071b072a0ba7072b5b2a5b0a5a072b052b27172a0ba707120)) = box30328_24_gram164_run0 := by decide +kernel

private def box30328_24_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram164_run0.bind (run row30328Orientation.signs 25 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072))).map Grid.toRows)
private def box30328_24_gram164_run32 : Option (Grid 12) := box30328_24_gram164_run32Rows.map Grid.ofRows
private theorem box30328_24_gram164_run32_eq : (box30328_24_gram164_run0.bind (run row30328Orientation.signs 25 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072)) = box30328_24_gram164_run32 := by decide +kernel

private theorem box30328_24_gram164_run : box30328_24_gram163_left.bind (run row30328Orientation.signs 57 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5a672a172a072b052b271a051a1b071b072a0ba7072b5b2a5b0a5a072b052b27172a0ba707120) = box30328_24_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5a672a172a072b052b271a051a1b071b072a0ba7072b5b2a5b0a5a072b052b27172a0ba707120 box30328_24_gram164_run0_eq (box30328_24_gram164_run32_eq)

def box30328_24_gram164 : Tree 12 := .close 57 0x641064a961a940a990a790a691769076a67291726172a072607270b1a451a6b076b0a1b061b097a072a021ba90a2a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5a672a172a072b052b271a051a1b071b072a0ba7072b5b2a5b0a5a072b052b27172a0ba707120
private theorem box30328_24_gram164_checked : box30328_24_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram164_run (by decide +kernel)

private theorem box30328_24_gram165_run : box30328_24_gram163_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram163_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram163_right

private def box30328_24_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram163_right 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram165_left : Option (Grid 12) := box30328_24_gram165_leftRows.map Grid.ofRows
private theorem box30328_24_gram165_left_eq : splitChild? row30328Orientation.signs box30328_24_gram163_right 0 0 5 7 (-187768606334403) false = box30328_24_gram165_left := by decide +kernel

private def box30328_24_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram163_right 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram165_right : Option (Grid 12) := box30328_24_gram165_rightRows.map Grid.ofRows
private theorem box30328_24_gram165_right_eq : splitChild? row30328Orientation.signs box30328_24_gram163_right 0 0 5 7 (-187768606334403) true = box30328_24_gram165_right := by decide +kernel

private def box30328_24_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram165_left.bind (run row30328Orientation.signs 21 0x65a0a670a0726072b071a05172b571a5a17271b0b2a072a0a072b052a05172b5a1b571b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram166_run0 : Option (Grid 12) := box30328_24_gram166_run0Rows.map Grid.ofRows
private theorem box30328_24_gram166_run0_eq : (box30328_24_gram165_left.bind (run row30328Orientation.signs 21 0x65a0a670a0726072b071a05172b571a5a17271b0b2a072a0a072b052a05172b5a1b571b5b2a5b0a5ba75)) = box30328_24_gram166_run0 := by decide +kernel

private theorem box30328_24_gram166_run : box30328_24_gram165_left.bind (run row30328Orientation.signs 21 0x65a0a670a0726072b071a05172b571a5a17271b0b2a072a0a072b052a05172b5a1b571b5b2a5b0a5ba75) = box30328_24_gram166_run0 :=
  box30328_24_gram166_run0_eq

private def box30328_24_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram166_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram166_left : Option (Grid 12) := box30328_24_gram166_leftRows.map Grid.ofRows
private theorem box30328_24_gram166_left_eq : splitChild? row30328Orientation.signs box30328_24_gram166_run0 0 0 0 5 (151587809946824) false = box30328_24_gram166_left := by decide +kernel

private def box30328_24_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram166_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram166_right : Option (Grid 12) := box30328_24_gram166_rightRows.map Grid.ofRows
private theorem box30328_24_gram166_right_eq : splitChild? row30328Orientation.signs box30328_24_gram166_run0 0 0 0 5 (151587809946824) true = box30328_24_gram166_right := by decide +kernel

private def box30328_24_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram166_left.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a37263729072605276b065b097a032a0531053b790a2a3726072b2a072a032a0b3703170b31031b792a6a0b5b0a5a6b071b0b3a0ba70a370a270b170ba50b052a0512150))).map Grid.toRows)
private def box30328_24_gram167_run0 : Option (Grid 12) := box30328_24_gram167_run0Rows.map Grid.ofRows
private theorem box30328_24_gram167_run0_eq : (box30328_24_gram166_left.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a37263729072605276b065b097a032a0531053b790a2a3726072b2a072a032a0b3703170b31031b792a6a0b5b0a5a6b071b0b3a0ba70a370a270b170ba50b052a0512150)) = box30328_24_gram167_run0 := by decide +kernel

private def box30328_24_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram167_run0.bind (run row30328Orientation.signs 23 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a3726372))).map Grid.toRows)
private def box30328_24_gram167_run32 : Option (Grid 12) := box30328_24_gram167_run32Rows.map Grid.ofRows
private theorem box30328_24_gram167_run32_eq : (box30328_24_gram167_run0.bind (run row30328Orientation.signs 23 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a3726372)) = box30328_24_gram167_run32 := by decide +kernel

private theorem box30328_24_gram167_run : box30328_24_gram166_left.bind (run row30328Orientation.signs 55 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a37263729072605276b065b097a032a0531053b790a2a3726072b2a072a032a0b3703170b31031b792a6a0b5b0a5a6b071b0b3a0ba70a370a270b170ba50b052a0512150) = box30328_24_gram167_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a37263729072605276b065b097a032a0531053b790a2a3726072b2a072a032a0b3703170b31031b792a6a0b5b0a5a6b071b0b3a0ba70a370a270b170ba50b052a0512150 box30328_24_gram167_run0_eq (box30328_24_gram167_run32_eq)

def box30328_24_gram167 : Tree 12 := .close 55 0x918498729172873297a032a0813082b69276907686538253a3726372805297a032a063b882b690768653a37263729072605276b065b097a032a0531053b790a2a3726072b2a072a032a0b3703170b31031b792a6a0b5b0a5a6b071b0b3a0ba70a370a270b170ba50b052a0512150
private theorem box30328_24_gram167_checked : box30328_24_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram167_run (by decide +kernel)

private def box30328_24_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram166_right.bind (run row30328Orientation.signs 32 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051a6b0a1b0b2a072a032a0a0b5b0a56072ba70ba50b052a051a1b0b2a072a0ba70a370a0b5b0a56372b052a051a1b0b2a032a0ba70a370b052b271a05140512150))).map Grid.toRows)
private def box30328_24_gram168_run0 : Option (Grid 12) := box30328_24_gram168_run0Rows.map Grid.ofRows
private theorem box30328_24_gram168_run0_eq : (box30328_24_gram166_right.bind (run row30328Orientation.signs 32 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051a6b0a1b0b2a072a032a0a0b5b0a56072ba70ba50b052a051a1b0b2a072a0ba70a370a0b5b0a56372b052a051a1b0b2a032a0ba70a370b052b271a05140512150)) = box30328_24_gram168_run0 := by decide +kernel

private def box30328_24_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram168_run0.bind (run row30328Orientation.signs 23 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051))).map Grid.toRows)
private def box30328_24_gram168_run32 : Option (Grid 12) := box30328_24_gram168_run32Rows.map Grid.ofRows
private theorem box30328_24_gram168_run32_eq : (box30328_24_gram168_run0.bind (run row30328Orientation.signs 23 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051)) = box30328_24_gram168_run32 := by decide +kernel

private theorem box30328_24_gram168_run : box30328_24_gram166_right.bind (run row30328Orientation.signs 55 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051a6b0a1b0b2a072a032a0a0b5b0a56072ba70ba50b052a051a1b0b2a072a0ba70a370a0b5b0a56372b052a051a1b0b2a032a0ba70a370b052b271a05140512150) = box30328_24_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051a6b0a1b0b2a072a032a0a0b5b0a56072ba70ba50b052a051a1b0b2a072a0ba70a370a0b5b0a56372b052a051a1b0b2a032a0ba70a370b052b271a05140512150 box30328_24_gram168_run0_eq (box30328_24_gram168_run32_eq)

private def box30328_24_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram168_run32 0 0 0 7 (60678974701466) false).map Grid.toRows)
private def box30328_24_gram168_left : Option (Grid 12) := box30328_24_gram168_leftRows.map Grid.ofRows
private theorem box30328_24_gram168_left_eq : splitChild? row30328Orientation.signs box30328_24_gram168_run32 0 0 0 7 (60678974701466) false = box30328_24_gram168_left := by decide +kernel

private def box30328_24_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram168_run32 0 0 0 7 (60678974701466) true).map Grid.toRows)
private def box30328_24_gram168_right : Option (Grid 12) := box30328_24_gram168_rightRows.map Grid.ofRows
private theorem box30328_24_gram168_right_eq : splitChild? row30328Orientation.signs box30328_24_gram168_run32 0 0 0 7 (60678974701466) true = box30328_24_gram168_right := by decide +kernel

private def box30328_24_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram168_left.bind (run row30328Orientation.signs 32 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba70317061a963b831b79276a0b5b0a5865397a2b3a26572a3726372917261726072b052b271a051a6b076b065b0a1b071b097a072a032a0ba70b370a3705370a270b170))).map Grid.toRows)
private def box30328_24_gram169_run0 : Option (Grid 12) := box30328_24_gram169_run0Rows.map Grid.ofRows
private theorem box30328_24_gram169_run0_eq : (box30328_24_gram168_left.bind (run row30328Orientation.signs 32 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba70317061a963b831b79276a0b5b0a5865397a2b3a26572a3726372917261726072b052b271a051a6b076b065b0a1b071b097a072a032a0ba70b370a3705370a270b170)) = box30328_24_gram169_run0 := by decide +kernel

private def box30328_24_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram169_run0.bind (run row30328Orientation.signs 22 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba703170))).map Grid.toRows)
private def box30328_24_gram169_run32 : Option (Grid 12) := box30328_24_gram169_run32Rows.map Grid.ofRows
private theorem box30328_24_gram169_run32_eq : (box30328_24_gram169_run0.bind (run row30328Orientation.signs 22 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba703170)) = box30328_24_gram169_run32 := by decide +kernel

private theorem box30328_24_gram169_run : box30328_24_gram168_left.bind (run row30328Orientation.signs 54 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba70317061a963b831b79276a0b5b0a5865397a2b3a26572a3726372917261726072b052b271a051a6b076b065b0a1b071b097a072a032a0ba70b370a3705370a270b170) = box30328_24_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba70317061a963b831b79276a0b5b0a5865397a2b3a26572a3726372917261726072b052b271a051a6b076b065b0a1b071b097a072a032a0ba70b370a3705370a270b170 box30328_24_gram169_run0_eq (box30328_24_gram169_run32_eq)

def box30328_24_gram169 : Tree 12 := .close 54 0x641064a961a940a9a4969176907697a290a2a67261726072a2b1a4516431a6b076b0a1b0b2a072a0ba70317061a963b831b79276a0b5b0a5865397a2b3a26572a3726372917261726072b052b271a051a6b076b065b0a1b071b097a072a032a0ba70b370a3705370a270b170
private theorem box30328_24_gram169_checked : box30328_24_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram169_run (by decide +kernel)

private def box30328_24_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram168_right.bind (run row30328Orientation.signs 32 0x619491849872917297a08730813064a990a28052a48082b68073a85387538653a2538253805264315310321061a963b882b68653917286b165b097a0a37063703170531043b853b731b7617271b0b370))).map Grid.toRows)
private def box30328_24_gram170_run0 : Option (Grid 12) := box30328_24_gram170_run0Rows.map Grid.ofRows
private theorem box30328_24_gram170_run0_eq : (box30328_24_gram168_right.bind (run row30328Orientation.signs 32 0x619491849872917297a08730813064a990a28052a48082b68073a85387538653a2538253805264315310321061a963b882b68653917286b165b097a0a37063703170531043b853b731b7617271b0b370)) = box30328_24_gram170_run0 := by decide +kernel

private def box30328_24_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram170_run0.bind (run row30328Orientation.signs 8 0x619491849872917297a08730813064a9))).map Grid.toRows)
private def box30328_24_gram170_run32 : Option (Grid 12) := box30328_24_gram170_run32Rows.map Grid.ofRows
private theorem box30328_24_gram170_run32_eq : (box30328_24_gram170_run0.bind (run row30328Orientation.signs 8 0x619491849872917297a08730813064a9)) = box30328_24_gram170_run32 := by decide +kernel

private theorem box30328_24_gram170_run : box30328_24_gram168_right.bind (run row30328Orientation.signs 40 0x619491849872917297a08730813064a990a28052a48082b68073a85387538653a2538253805264315310321061a963b882b68653917286b165b097a0a37063703170531043b853b731b7617271b0b370) = box30328_24_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x619491849872917297a08730813064a990a28052a48082b68073a85387538653a2538253805264315310321061a963b882b68653917286b165b097a0a37063703170531043b853b731b7617271b0b370 box30328_24_gram170_run0_eq (box30328_24_gram170_run32_eq)

def box30328_24_gram170 : Tree 12 := .close 40 0x619491849872917297a08730813064a990a28052a48082b68073a85387538653a2538253805264315310321061a963b882b68653917286b165b097a0a37063703170531043b853b731b7617271b0b370
private theorem box30328_24_gram170_checked : box30328_24_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram170_run (by decide +kernel)

def box30328_24_gram168 : Tree 12 := .split 55 0xb3a0ba70ba50b0a590a2a372b052a051a1b0b2a072a032a092a6a8b5a0b5b0a5a672a37232a0ba70a372b052a051a6b0a1b0b2a072a032a0a0b5b0a56072ba70ba50b052a051a1b0b2a072a0ba70a370a0b5b0a56372b052a051a1b0b2a032a0ba70a370b052b271a05140512150 0 7 (60678974701466) box30328_24_gram169 box30328_24_gram170
private theorem box30328_24_gram168_checked : box30328_24_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram168_run box30328_24_gram168_left_eq box30328_24_gram168_right_eq box30328_24_gram169_checked box30328_24_gram170_checked

def box30328_24_gram166 : Tree 12 := .split 21 0x65a0a670a0726072b071a05172b571a5a17271b0b2a072a0a072b052a05172b5a1b571b5b2a5b0a5ba75 0 5 (151587809946824) box30328_24_gram167 box30328_24_gram168
private theorem box30328_24_gram166_checked : box30328_24_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram166_run box30328_24_gram166_left_eq box30328_24_gram166_right_eq box30328_24_gram167_checked box30328_24_gram168_checked

private def box30328_24_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram165_right.bind (run row30328Orientation.signs 32 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram171_run0 : Option (Grid 12) := box30328_24_gram171_run0Rows.map Grid.ofRows
private theorem box30328_24_gram171_run0_eq : (box30328_24_gram165_right.bind (run row30328Orientation.signs 32 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_24_gram171_run0 := by decide +kernel

private def box30328_24_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram171_run0.bind (run row30328Orientation.signs 32 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_24_gram171_run32 : Option (Grid 12) := box30328_24_gram171_run32Rows.map Grid.ofRows
private theorem box30328_24_gram171_run32_eq : (box30328_24_gram171_run0.bind (run row30328Orientation.signs 32 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a0)) = box30328_24_gram171_run32 := by decide +kernel

private def box30328_24_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram171_run32.bind (run row30328Orientation.signs 24 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172))).map Grid.toRows)
private def box30328_24_gram171_run64 : Option (Grid 12) := box30328_24_gram171_run64Rows.map Grid.ofRows
private theorem box30328_24_gram171_run64_eq : (box30328_24_gram171_run32.bind (run row30328Orientation.signs 24 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172)) = box30328_24_gram171_run64 := by decide +kernel

private theorem box30328_24_gram171_run : box30328_24_gram165_right.bind (run row30328Orientation.signs 88 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_24_gram171_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_24_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a0 box30328_24_gram171_run32_eq (box30328_24_gram171_run64_eq))

def box30328_24_gram171 : Tree 12 := .close 88 0x742174b0b46074607430b41064104310421064a942a961a940a943b831b790a69276917697a290a270a2a67291726172a0726072a451a051a6b076b0a1b072a0ba70b370a270b1702170b31031b792a697a2b3a270a2a672a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_24_gram171_checked : box30328_24_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram171_run (by decide +kernel)

def box30328_24_gram165 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram166 box30328_24_gram171
private theorem box30328_24_gram165_checked : box30328_24_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram165_run box30328_24_gram165_left_eq box30328_24_gram165_right_eq box30328_24_gram166_checked box30328_24_gram171_checked

def box30328_24_gram163 : Tree 12 := .split 4 0xb052a05140512150 0 7 (49315370295797) box30328_24_gram164 box30328_24_gram165
private theorem box30328_24_gram163_checked : box30328_24_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram163_run box30328_24_gram163_left_eq box30328_24_gram163_right_eq box30328_24_gram164_checked box30328_24_gram165_checked

def box30328_24_gram157 : Tree 12 := .split 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (140224205541154) box30328_24_gram158 box30328_24_gram163
private theorem box30328_24_gram157_checked : box30328_24_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram156_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram157_run box30328_24_gram157_left_eq box30328_24_gram157_right_eq box30328_24_gram158_checked box30328_24_gram163_checked

private def box30328_24_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram172_run0 : Option (Grid 12) := box30328_24_gram172_run0Rows.map Grid.ofRows
private theorem box30328_24_gram172_run0_eq : (box30328_24_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_24_gram172_run0 := by decide +kernel

private theorem box30328_24_gram172_run : box30328_24_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_24_gram172_run0 :=
  box30328_24_gram172_run0_eq

private def box30328_24_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram172_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram172_left : Option (Grid 12) := box30328_24_gram172_leftRows.map Grid.ofRows
private theorem box30328_24_gram172_left_eq : splitChild? row30328Orientation.signs box30328_24_gram172_run0 0 0 0 5 (140224205541154) false = box30328_24_gram172_left := by decide +kernel

private def box30328_24_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram172_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram172_right : Option (Grid 12) := box30328_24_gram172_rightRows.map Grid.ofRows
private theorem box30328_24_gram172_right_eq : splitChild? row30328Orientation.signs box30328_24_gram172_run0 0 0 0 5 (140224205541154) true = box30328_24_gram172_right := by decide +kernel

private def box30328_24_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram172_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150))).map Grid.toRows)
private def box30328_24_gram173_run0 : Option (Grid 12) := box30328_24_gram173_run0Rows.map Grid.ofRows
private theorem box30328_24_gram173_run0_eq : (box30328_24_gram172_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150)) = box30328_24_gram173_run0 := by decide +kernel

private theorem box30328_24_gram173_run : box30328_24_gram172_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150) = box30328_24_gram173_run0 :=
  box30328_24_gram173_run0_eq

private def box30328_24_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram173_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
private def box30328_24_gram173_left : Option (Grid 12) := box30328_24_gram173_leftRows.map Grid.ofRows
private theorem box30328_24_gram173_left_eq : splitChild? row30328Orientation.signs box30328_24_gram173_run0 0 0 0 7 (49315370295797) false = box30328_24_gram173_left := by decide +kernel

private def box30328_24_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram173_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
private def box30328_24_gram173_right : Option (Grid 12) := box30328_24_gram173_rightRows.map Grid.ofRows
private theorem box30328_24_gram173_right_eq : splitChild? row30328Orientation.signs box30328_24_gram173_run0 0 0 0 7 (49315370295797) true = box30328_24_gram173_right := by decide +kernel

private def box30328_24_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram173_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_24_gram174_run0 : Option (Grid 12) := box30328_24_gram174_run0Rows.map Grid.ofRows
private theorem box30328_24_gram174_run0_eq : (box30328_24_gram173_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072)) = box30328_24_gram174_run0 := by decide +kernel

private theorem box30328_24_gram174_run : box30328_24_gram173_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072) = box30328_24_gram174_run0 :=
  box30328_24_gram174_run0_eq

def box30328_24_gram174 : Tree 12 := .close 7 0x70a5a075a051a120a0b7b0a7a072
private theorem box30328_24_gram174_checked : box30328_24_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram174_run (by decide +kernel)

private theorem box30328_24_gram175_run : box30328_24_gram173_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram173_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram173_right

private def box30328_24_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram173_right 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram175_left : Option (Grid 12) := box30328_24_gram175_leftRows.map Grid.ofRows
private theorem box30328_24_gram175_left_eq : splitChild? row30328Orientation.signs box30328_24_gram173_right 0 0 5 7 (-146494155052863) false = box30328_24_gram175_left := by decide +kernel

private def box30328_24_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram173_right 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram175_right : Option (Grid 12) := box30328_24_gram175_rightRows.map Grid.ofRows
private theorem box30328_24_gram175_right_eq : splitChild? row30328Orientation.signs box30328_24_gram173_right 0 0 5 7 (-146494155052863) true = box30328_24_gram175_right := by decide +kernel

private def box30328_24_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram175_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram176_run0 : Option (Grid 12) := box30328_24_gram176_run0Rows.map Grid.ofRows
private theorem box30328_24_gram176_run0_eq : (box30328_24_gram175_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_24_gram176_run0 := by decide +kernel

private theorem box30328_24_gram176_run : box30328_24_gram175_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_24_gram176_run0 :=
  box30328_24_gram176_run0_eq

def box30328_24_gram176 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_24_gram176_checked : box30328_24_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram176_run (by decide +kernel)

private def box30328_24_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram175_right.bind (run row30328Orientation.signs 8 0x205121707250721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram177_run0 : Option (Grid 12) := box30328_24_gram177_run0Rows.map Grid.ofRows
private theorem box30328_24_gram177_run0_eq : (box30328_24_gram175_right.bind (run row30328Orientation.signs 8 0x205121707250721072b5b2a571a5ba75)) = box30328_24_gram177_run0 := by decide +kernel

private theorem box30328_24_gram177_run : box30328_24_gram175_right.bind (run row30328Orientation.signs 8 0x205121707250721072b5b2a571a5ba75) = box30328_24_gram177_run0 :=
  box30328_24_gram177_run0_eq

def box30328_24_gram177 : Tree 12 := .close 8 0x205121707250721072b5b2a571a5ba75
private theorem box30328_24_gram177_checked : box30328_24_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram177_run (by decide +kernel)

def box30328_24_gram175 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram176 box30328_24_gram177
private theorem box30328_24_gram175_checked : box30328_24_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram175_run box30328_24_gram175_left_eq box30328_24_gram175_right_eq box30328_24_gram176_checked box30328_24_gram177_checked

def box30328_24_gram173 : Tree 12 := .split 6 0x72a0a0b57120b052a0512150 0 7 (49315370295797) box30328_24_gram174 box30328_24_gram175
private theorem box30328_24_gram173_checked : box30328_24_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram172_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram173_run box30328_24_gram173_left_eq box30328_24_gram173_right_eq box30328_24_gram174_checked box30328_24_gram175_checked

private def box30328_24_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram172_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_24_gram178_run0 : Option (Grid 12) := box30328_24_gram178_run0Rows.map Grid.ofRows
private theorem box30328_24_gram178_run0_eq : (box30328_24_gram172_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_24_gram178_run0 := by decide +kernel

private theorem box30328_24_gram178_run : box30328_24_gram172_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_24_gram178_run0 :=
  box30328_24_gram178_run0_eq

private def box30328_24_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram178_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
private def box30328_24_gram178_left : Option (Grid 12) := box30328_24_gram178_leftRows.map Grid.ofRows
private theorem box30328_24_gram178_left_eq : splitChild? row30328Orientation.signs box30328_24_gram178_run0 0 0 0 7 (49315370295797) false = box30328_24_gram178_left := by decide +kernel

private def box30328_24_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram178_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
private def box30328_24_gram178_right : Option (Grid 12) := box30328_24_gram178_rightRows.map Grid.ofRows
private theorem box30328_24_gram178_right_eq : splitChild? row30328Orientation.signs box30328_24_gram178_run0 0 0 0 7 (49315370295797) true = box30328_24_gram178_right := by decide +kernel

private def box30328_24_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram178_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_24_gram179_run0 : Option (Grid 12) := box30328_24_gram179_run0Rows.map Grid.ofRows
private theorem box30328_24_gram179_run0_eq : (box30328_24_gram178_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_24_gram179_run0 := by decide +kernel

private theorem box30328_24_gram179_run : box30328_24_gram178_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_24_gram179_run0 :=
  box30328_24_gram179_run0_eq

private def box30328_24_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram179_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram179_left : Option (Grid 12) := box30328_24_gram179_leftRows.map Grid.ofRows
private theorem box30328_24_gram179_left_eq : splitChild? row30328Orientation.signs box30328_24_gram179_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram179_left := by decide +kernel

private def box30328_24_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram179_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram179_right : Option (Grid 12) := box30328_24_gram179_rightRows.map Grid.ofRows
private theorem box30328_24_gram179_right_eq : splitChild? row30328Orientation.signs box30328_24_gram179_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram179_right := by decide +kernel

private def box30328_24_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram179_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram180_run0 : Option (Grid 12) := box30328_24_gram180_run0Rows.map Grid.ofRows
private theorem box30328_24_gram180_run0_eq : (box30328_24_gram179_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_24_gram180_run0 := by decide +kernel

private theorem box30328_24_gram180_run : box30328_24_gram179_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_24_gram180_run0 :=
  box30328_24_gram180_run0_eq

def box30328_24_gram180 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_24_gram180_checked : box30328_24_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram180_run (by decide +kernel)

private def box30328_24_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram179_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570))).map Grid.toRows)
private def box30328_24_gram181_run0 : Option (Grid 12) := box30328_24_gram181_run0Rows.map Grid.ofRows
private theorem box30328_24_gram181_run0_eq : (box30328_24_gram179_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570)) = box30328_24_gram181_run0 := by decide +kernel

private theorem box30328_24_gram181_run : box30328_24_gram179_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570) = box30328_24_gram181_run0 :=
  box30328_24_gram181_run0_eq

def box30328_24_gram181 : Tree 12 := .close 6 0x107671a5a165615260526570
private theorem box30328_24_gram181_checked : box30328_24_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram181_run (by decide +kernel)

def box30328_24_gram179 : Tree 12 := .split 1 0x7120 5 7 (-146494155052863) box30328_24_gram180 box30328_24_gram181
private theorem box30328_24_gram179_checked : box30328_24_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram179_run box30328_24_gram179_left_eq box30328_24_gram179_right_eq box30328_24_gram180_checked box30328_24_gram181_checked

private theorem box30328_24_gram182_run : box30328_24_gram178_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram178_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram178_right

private def box30328_24_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram178_right 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram182_left : Option (Grid 12) := box30328_24_gram182_leftRows.map Grid.ofRows
private theorem box30328_24_gram182_left_eq : splitChild? row30328Orientation.signs box30328_24_gram178_right 0 0 5 7 (-146494155052863) false = box30328_24_gram182_left := by decide +kernel

private def box30328_24_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram178_right 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram182_right : Option (Grid 12) := box30328_24_gram182_rightRows.map Grid.ofRows
private theorem box30328_24_gram182_right_eq : splitChild? row30328Orientation.signs box30328_24_gram178_right 0 0 5 7 (-146494155052863) true = box30328_24_gram182_right := by decide +kernel

private def box30328_24_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram182_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram183_run0 : Option (Grid 12) := box30328_24_gram183_run0Rows.map Grid.ofRows
private theorem box30328_24_gram183_run0_eq : (box30328_24_gram182_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_24_gram183_run0 := by decide +kernel

private theorem box30328_24_gram183_run : box30328_24_gram182_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_24_gram183_run0 :=
  box30328_24_gram183_run0_eq

def box30328_24_gram183 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_24_gram183_checked : box30328_24_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram183_run (by decide +kernel)

private def box30328_24_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram182_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram184_run0 : Option (Grid 12) := box30328_24_gram184_run0Rows.map Grid.ofRows
private theorem box30328_24_gram184_run0_eq : (box30328_24_gram182_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_24_gram184_run0 := by decide +kernel

private theorem box30328_24_gram184_run : box30328_24_gram182_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_24_gram184_run0 :=
  box30328_24_gram184_run0_eq

def box30328_24_gram184 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_24_gram184_checked : box30328_24_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram184_run (by decide +kernel)

def box30328_24_gram182 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram183 box30328_24_gram184
private theorem box30328_24_gram182_checked : box30328_24_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram182_run box30328_24_gram182_left_eq box30328_24_gram182_right_eq box30328_24_gram183_checked box30328_24_gram184_checked

def box30328_24_gram178 : Tree 12 := .split 2 0x60522150 0 7 (49315370295797) box30328_24_gram179 box30328_24_gram182
private theorem box30328_24_gram178_checked : box30328_24_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram178_run box30328_24_gram178_left_eq box30328_24_gram178_right_eq box30328_24_gram179_checked box30328_24_gram182_checked

def box30328_24_gram172 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (140224205541154) box30328_24_gram173 box30328_24_gram178
private theorem box30328_24_gram172_checked : box30328_24_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram172_run box30328_24_gram172_left_eq box30328_24_gram172_right_eq box30328_24_gram173_checked box30328_24_gram178_checked

def box30328_24_gram156 : Tree 12 := .split 0 0x0 5 7 (-167131380693633) box30328_24_gram157 box30328_24_gram172
theorem box30328_24_gram156_checked : box30328_24_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram156_run box30328_24_gram156_left_eq box30328_24_gram156_right_eq box30328_24_gram157_checked box30328_24_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
