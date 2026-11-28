module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram111_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_12_gram155_run0 : Option (Grid 12) := box30328_12_gram155_run0Rows.map Grid.ofRows
private theorem box30328_12_gram155_run0_eq : (box30328_12_gram111_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_12_gram155_run0 := by decide +kernel

private theorem box30328_12_gram155_run : box30328_12_gram111_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_12_gram155_run0 :=
  box30328_12_gram155_run0_eq

private def box30328_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram155_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram155_left : Option (Grid 12) := box30328_12_gram155_leftRows.map Grid.ofRows
private theorem box30328_12_gram155_left_eq : splitChild? row30328Orientation.signs box30328_12_gram155_run0 0 0 0 7 (89861023753827) false = box30328_12_gram155_left := by decide +kernel

private def box30328_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram155_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram155_right : Option (Grid 12) := box30328_12_gram155_rightRows.map Grid.ofRows
private theorem box30328_12_gram155_right_eq : splitChild? row30328Orientation.signs box30328_12_gram155_run0 0 0 0 7 (89861023753827) true = box30328_12_gram155_right := by decide +kernel

private theorem box30328_12_gram156_run : box30328_12_gram155_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram155_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram155_left

private def box30328_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram155_left 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram156_left : Option (Grid 12) := box30328_12_gram156_leftRows.map Grid.ofRows
private theorem box30328_12_gram156_left_eq : splitChild? row30328Orientation.signs box30328_12_gram155_left 0 0 0 5 (136392300865726) false = box30328_12_gram156_left := by decide +kernel

private def box30328_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram155_left 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram156_right : Option (Grid 12) := box30328_12_gram156_rightRows.map Grid.ofRows
private theorem box30328_12_gram156_right_eq : splitChild? row30328Orientation.signs box30328_12_gram155_left 0 0 0 5 (136392300865726) true = box30328_12_gram156_right := by decide +kernel

private def box30328_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram156_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_12_gram157_run0 : Option (Grid 12) := box30328_12_gram157_run0Rows.map Grid.ofRows
private theorem box30328_12_gram157_run0_eq : (box30328_12_gram156_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_12_gram157_run0 := by decide +kernel

private theorem box30328_12_gram157_run : box30328_12_gram156_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_12_gram157_run0 :=
  box30328_12_gram157_run0_eq

private def box30328_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram157_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram157_left : Option (Grid 12) := box30328_12_gram157_leftRows.map Grid.ofRows
private theorem box30328_12_gram157_left_eq : splitChild? row30328Orientation.signs box30328_12_gram157_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram157_left := by decide +kernel

private def box30328_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram157_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram157_right : Option (Grid 12) := box30328_12_gram157_rightRows.map Grid.ofRows
private theorem box30328_12_gram157_right_eq : splitChild? row30328Orientation.signs box30328_12_gram157_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram157_right := by decide +kernel

private def box30328_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram157_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram158_run0 : Option (Grid 12) := box30328_12_gram158_run0Rows.map Grid.ofRows
private theorem box30328_12_gram158_run0_eq : (box30328_12_gram157_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75)) = box30328_12_gram158_run0 := by decide +kernel

private theorem box30328_12_gram158_run : box30328_12_gram157_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75) = box30328_12_gram158_run0 :=
  box30328_12_gram158_run0_eq

def box30328_12_gram158 : Tree 12 := .close 8 0xb0a7b075a075b052a051a1b5b2a5ba75
private theorem box30328_12_gram158_checked : box30328_12_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram158_run (by decide +kernel)

private def box30328_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram157_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram159_run0 : Option (Grid 12) := box30328_12_gram159_run0Rows.map Grid.ofRows
private theorem box30328_12_gram159_run0_eq : (box30328_12_gram157_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_12_gram159_run0 := by decide +kernel

private theorem box30328_12_gram159_run : box30328_12_gram157_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_12_gram159_run0 :=
  box30328_12_gram159_run0_eq

def box30328_12_gram159 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_12_gram159_checked : box30328_12_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram159_run (by decide +kernel)

def box30328_12_gram157 : Tree 12 := .split 3 0xb052a0512150 5 7 (-140054615874931) box30328_12_gram158 box30328_12_gram159
private theorem box30328_12_gram157_checked : box30328_12_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram156_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram157_run box30328_12_gram157_left_eq box30328_12_gram157_right_eq box30328_12_gram158_checked box30328_12_gram159_checked

private def box30328_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram156_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram160_run0 : Option (Grid 12) := box30328_12_gram160_run0Rows.map Grid.ofRows
private theorem box30328_12_gram160_run0_eq : (box30328_12_gram156_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram160_run0 := by decide +kernel

private theorem box30328_12_gram160_run : box30328_12_gram156_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram160_run0 :=
  box30328_12_gram160_run0_eq

private def box30328_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram160_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram160_left : Option (Grid 12) := box30328_12_gram160_leftRows.map Grid.ofRows
private theorem box30328_12_gram160_left_eq : splitChild? row30328Orientation.signs box30328_12_gram160_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram160_left := by decide +kernel

private def box30328_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram160_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram160_right : Option (Grid 12) := box30328_12_gram160_rightRows.map Grid.ofRows
private theorem box30328_12_gram160_right_eq : splitChild? row30328Orientation.signs box30328_12_gram160_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram160_right := by decide +kernel

private def box30328_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram160_left.bind (run row30328Orientation.signs 32 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a051705187b071b072a032a0a370a270b1702170a0b753a7b0a772b571a5a172b052b271a051a1b071b072a0a370a0b7b0a771a5b052a0517120a8b772b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram161_run0 : Option (Grid 12) := box30328_12_gram161_run0Rows.map Grid.ofRows
private theorem box30328_12_gram161_run0_eq : (box30328_12_gram160_left.bind (run row30328Orientation.signs 32 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a051705187b071b072a032a0a370a270b1702170a0b753a7b0a772b571a5a172b052b271a051a1b071b072a0a370a0b7b0a771a5b052a0517120a8b772b5a1b5b2a5ba75)) = box30328_12_gram161_run0 := by decide +kernel

private def box30328_12_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram161_run0.bind (run row30328Orientation.signs 19 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a0517051))).map Grid.toRows)
private def box30328_12_gram161_run32 : Option (Grid 12) := box30328_12_gram161_run32Rows.map Grid.ofRows
private theorem box30328_12_gram161_run32_eq : (box30328_12_gram161_run0.bind (run row30328Orientation.signs 19 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a0517051)) = box30328_12_gram161_run32 := by decide +kernel

private theorem box30328_12_gram161_run : box30328_12_gram160_left.bind (run row30328Orientation.signs 51 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a051705187b071b072a032a0a370a270b1702170a0b753a7b0a772b571a5a172b052b271a051a1b071b072a0a370a0b7b0a771a5b052a0517120a8b772b5a1b5b2a5ba75) = box30328_12_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a051705187b071b072a032a0a370a270b1702170a0b753a7b0a772b571a5a172b052b271a051a1b071b072a0a370a0b7b0a771a5b052a0517120a8b772b5a1b5b2a5ba75 box30328_12_gram161_run0_eq (box30328_12_gram161_run32_eq)

def box30328_12_gram161 : Tree 12 := .close 51 0x873080b670b58675b075876580a38073a8536572a37253726072b052b271b0715071a051705187b071b072a032a0a370a270b1702170a0b753a7b0a772b571a5a172b052b271a051a1b071b072a0a370a0b7b0a771a5b052a0517120a8b772b5a1b5b2a5ba75
private theorem box30328_12_gram161_checked : box30328_12_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram161_run (by decide +kernel)

private def box30328_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram160_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram162_run0 : Option (Grid 12) := box30328_12_gram162_run0Rows.map Grid.ofRows
private theorem box30328_12_gram162_run0_eq : (box30328_12_gram160_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_12_gram162_run0 := by decide +kernel

private theorem box30328_12_gram162_run : box30328_12_gram160_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_12_gram162_run0 :=
  box30328_12_gram162_run0_eq

def box30328_12_gram162 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_12_gram162_checked : box30328_12_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram162_run (by decide +kernel)

def box30328_12_gram160 : Tree 12 := .split 1 0x2150 5 7 (-140054615874931) box30328_12_gram161 box30328_12_gram162
private theorem box30328_12_gram160_checked : box30328_12_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram160_run box30328_12_gram160_left_eq box30328_12_gram160_right_eq box30328_12_gram161_checked box30328_12_gram162_checked

def box30328_12_gram156 : Tree 12 := .split 0 0x0 0 5 (136392300865726) box30328_12_gram157 box30328_12_gram160
private theorem box30328_12_gram156_checked : box30328_12_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram156_run box30328_12_gram156_left_eq box30328_12_gram156_right_eq box30328_12_gram157_checked box30328_12_gram160_checked

private def box30328_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram155_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_12_gram163_run0 : Option (Grid 12) := box30328_12_gram163_run0Rows.map Grid.ofRows
private theorem box30328_12_gram163_run0_eq : (box30328_12_gram155_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_12_gram163_run0 := by decide +kernel

private theorem box30328_12_gram163_run : box30328_12_gram155_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_12_gram163_run0 :=
  box30328_12_gram163_run0_eq

private def box30328_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram163_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram163_left : Option (Grid 12) := box30328_12_gram163_leftRows.map Grid.ofRows
private theorem box30328_12_gram163_left_eq : splitChild? row30328Orientation.signs box30328_12_gram163_run0 0 0 0 5 (136392300865726) false = box30328_12_gram163_left := by decide +kernel

private def box30328_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram163_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram163_right : Option (Grid 12) := box30328_12_gram163_rightRows.map Grid.ofRows
private theorem box30328_12_gram163_right_eq : splitChild? row30328Orientation.signs box30328_12_gram163_run0 0 0 0 5 (136392300865726) true = box30328_12_gram163_right := by decide +kernel

private def box30328_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram163_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_12_gram164_run0 : Option (Grid 12) := box30328_12_gram164_run0Rows.map Grid.ofRows
private theorem box30328_12_gram164_run0_eq : (box30328_12_gram163_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_12_gram164_run0 := by decide +kernel

private theorem box30328_12_gram164_run : box30328_12_gram163_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_12_gram164_run0 :=
  box30328_12_gram164_run0_eq

private def box30328_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram164_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram164_left : Option (Grid 12) := box30328_12_gram164_leftRows.map Grid.ofRows
private theorem box30328_12_gram164_left_eq : splitChild? row30328Orientation.signs box30328_12_gram164_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram164_left := by decide +kernel

private def box30328_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram164_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram164_right : Option (Grid 12) := box30328_12_gram164_rightRows.map Grid.ofRows
private theorem box30328_12_gram164_right_eq : splitChild? row30328Orientation.signs box30328_12_gram164_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram164_right := by decide +kernel

private def box30328_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram164_left.bind (run row30328Orientation.signs 32 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052a051a1b0b2a032707210a0b7b0a772b571a5b052a051a1b0b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram165_run0 : Option (Grid 12) := box30328_12_gram165_run0Rows.map Grid.ofRows
private theorem box30328_12_gram165_run0_eq : (box30328_12_gram164_left.bind (run row30328Orientation.signs 32 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052a051a1b0b2a032707210a0b7b0a772b571a5b052a051a1b0b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_12_gram165_run0 := by decide +kernel

private def box30328_12_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram165_run0.bind (run row30328Orientation.signs 32 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0))).map Grid.toRows)
private def box30328_12_gram165_run32 : Option (Grid 12) := box30328_12_gram165_run32Rows.map Grid.ofRows
private theorem box30328_12_gram165_run32_eq : (box30328_12_gram165_run0.bind (run row30328Orientation.signs 32 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0)) = box30328_12_gram165_run32 := by decide +kernel

private def box30328_12_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram165_run32.bind (run row30328Orientation.signs 9 0xb275b265658386536572637272a032a05320))).map Grid.toRows)
private def box30328_12_gram165_run64 : Option (Grid 12) := box30328_12_gram165_run64Rows.map Grid.ofRows
private theorem box30328_12_gram165_run64_eq : (box30328_12_gram165_run32.bind (run row30328Orientation.signs 9 0xb275b265658386536572637272a032a05320)) = box30328_12_gram165_run64 := by decide +kernel

private theorem box30328_12_gram165_run : box30328_12_gram164_left.bind (run row30328Orientation.signs 73 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052a051a1b0b2a032707210a0b7b0a772b571a5b052a051a1b0b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_12_gram165_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052a051a1b0b2a032707210a0b7b0a772b571a5b052a051a1b0b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_12_gram165_run0_eq (run_from_eq row30328Orientation.signs 32 9 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0 box30328_12_gram165_run32_eq (box30328_12_gram165_run64_eq))

def box30328_12_gram165 : Tree 12 := .close 73 0xb275b265658386536572637272a032a05320321063b88675a2536572a372a07265b065a072a032a031705320321053b731b7a2b572b5b1a571a5b275a175a372a0726072b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052a051a1b0b2a032707210a0b7b0a772b571a5b052a051a1b0b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_12_gram165_checked : box30328_12_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram165_run (by decide +kernel)

private def box30328_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram164_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b210b0a7ba75))).map Grid.toRows)
private def box30328_12_gram166_run0 : Option (Grid 12) := box30328_12_gram166_run0Rows.map Grid.ofRows
private theorem box30328_12_gram166_run0_eq : (box30328_12_gram164_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b210b0a7ba75)) = box30328_12_gram166_run0 := by decide +kernel

private theorem box30328_12_gram166_run : box30328_12_gram164_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b210b0a7ba75) = box30328_12_gram166_run0 :=
  box30328_12_gram166_run0_eq

def box30328_12_gram166 : Tree 12 := .close 9 0x70a5a075a051a120a0b7b052b210b0a7ba75
private theorem box30328_12_gram166_checked : box30328_12_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram166_run (by decide +kernel)

def box30328_12_gram164 : Tree 12 := .split 3 0x3120b0522150 5 7 (-140054615874931) box30328_12_gram165 box30328_12_gram166
private theorem box30328_12_gram164_checked : box30328_12_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram164_run box30328_12_gram164_left_eq box30328_12_gram164_right_eq box30328_12_gram165_checked box30328_12_gram166_checked

private theorem box30328_12_gram167_run : box30328_12_gram163_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram163_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram163_right

private def box30328_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram163_right 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram167_left : Option (Grid 12) := box30328_12_gram167_leftRows.map Grid.ofRows
private theorem box30328_12_gram167_left_eq : splitChild? row30328Orientation.signs box30328_12_gram163_right 0 0 5 7 (-140054615874931) false = box30328_12_gram167_left := by decide +kernel

private def box30328_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram163_right 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram167_right : Option (Grid 12) := box30328_12_gram167_rightRows.map Grid.ofRows
private theorem box30328_12_gram167_right_eq : splitChild? row30328Orientation.signs box30328_12_gram163_right 0 0 5 7 (-140054615874931) true = box30328_12_gram167_right := by decide +kernel

private def box30328_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram167_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram168_run0 : Option (Grid 12) := box30328_12_gram168_run0Rows.map Grid.ofRows
private theorem box30328_12_gram168_run0_eq : (box30328_12_gram167_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_12_gram168_run0 := by decide +kernel

private theorem box30328_12_gram168_run : box30328_12_gram167_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_12_gram168_run0 :=
  box30328_12_gram168_run0_eq

private def box30328_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram168_run0 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram168_left : Option (Grid 12) := box30328_12_gram168_leftRows.map Grid.ofRows
private theorem box30328_12_gram168_left_eq : splitChild? row30328Orientation.signs box30328_12_gram168_run0 0 0 0 5 (148025120143701) false = box30328_12_gram168_left := by decide +kernel

private def box30328_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram168_run0 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram168_right : Option (Grid 12) := box30328_12_gram168_rightRows.map Grid.ofRows
private theorem box30328_12_gram168_right_eq : splitChild? row30328Orientation.signs box30328_12_gram168_run0 0 0 0 5 (148025120143701) true = box30328_12_gram168_right := by decide +kernel

private def box30328_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram168_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051a1b071b032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b7b0a772b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_12_gram169_run0 : Option (Grid 12) := box30328_12_gram169_run0Rows.map Grid.ofRows
private theorem box30328_12_gram169_run0_eq : (box30328_12_gram168_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051a1b071b032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b7b0a772b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_12_gram169_run0 := by decide +kernel

private def box30328_12_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram169_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_12_gram169_run32 : Option (Grid 12) := box30328_12_gram169_run32Rows.map Grid.ofRows
private theorem box30328_12_gram169_run32_eq : (box30328_12_gram169_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051)) = box30328_12_gram169_run32 := by decide +kernel

private def box30328_12_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram169_run32.bind (run row30328Orientation.signs 6 0x327676b572b56385b2656583))).map Grid.toRows)
private def box30328_12_gram169_run64 : Option (Grid 12) := box30328_12_gram169_run64Rows.map Grid.ofRows
private theorem box30328_12_gram169_run64_eq : (box30328_12_gram169_run32.bind (run row30328Orientation.signs 6 0x327676b572b56385b2656583)) = box30328_12_gram169_run64 := by decide +kernel

private theorem box30328_12_gram169_run : box30328_12_gram168_left.bind (run row30328Orientation.signs 70 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051a1b071b032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b7b0a772b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_12_gram169_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051a1b071b032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b7b0a772b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150 box30328_12_gram169_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051 box30328_12_gram169_run32_eq (box30328_12_gram169_run64_eq))

def box30328_12_gram169 : Tree 12 := .close 70 0x327676b572b56385b265658386536572637272a032a0531063b853b7a2b586756572a372a072b27171b065a072a032a03170b31072b5b1a571a5a175a3723172a0726072b052b271b071a051a1b071b032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b7b0a772b571a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150
private theorem box30328_12_gram169_checked : box30328_12_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram169_run (by decide +kernel)

private def box30328_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram168_right.bind (run row30328Orientation.signs 32 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372a1723172a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_12_gram170_run0 : Option (Grid 12) := box30328_12_gram170_run0Rows.map Grid.ofRows
private theorem box30328_12_gram170_run0_eq : (box30328_12_gram168_right.bind (run row30328Orientation.signs 32 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372a1723172a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_12_gram170_run0 := by decide +kernel

private def box30328_12_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram170_run0.bind (run row30328Orientation.signs 32 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372))).map Grid.toRows)
private def box30328_12_gram170_run32 : Option (Grid 12) := box30328_12_gram170_run32Rows.map Grid.ofRows
private theorem box30328_12_gram170_run32_eq : (box30328_12_gram170_run0.bind (run row30328Orientation.signs 32 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372)) = box30328_12_gram170_run32 := by decide +kernel

private def box30328_12_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram170_run32.bind (run row30328Orientation.signs 27 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b58675876582738753))).map Grid.toRows)
private def box30328_12_gram170_run64 : Option (Grid 12) := box30328_12_gram170_run64Rows.map Grid.ofRows
private theorem box30328_12_gram170_run64_eq : (box30328_12_gram170_run32.bind (run row30328Orientation.signs 27 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b58675876582738753)) = box30328_12_gram170_run64 := by decide +kernel

private theorem box30328_12_gram170_run : box30328_12_gram168_right.bind (run row30328Orientation.signs 91 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372a1723172a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_12_gram170_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372a1723172a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_12_gram170_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372 box30328_12_gram170_run32_eq (box30328_12_gram170_run64_eq))

def box30328_12_gram170 : Tree 12 := .close 91 0x8765768365835382637287628732653272a032a063b882b68673a2538253a3726372a072a05172a032a063b8a2b586758765827387536572a372a172a0726571b271a05165b071b072a032a05310a2b5b1a5a372a1726172a0726072b052b271b071a05171b0b3a072a032a03170a2b572b571a5a372a1723172a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_12_gram170_checked : box30328_12_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram170_run (by decide +kernel)

def box30328_12_gram168 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (148025120143701) box30328_12_gram169 box30328_12_gram170
private theorem box30328_12_gram168_checked : box30328_12_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram168_run box30328_12_gram168_left_eq box30328_12_gram168_right_eq box30328_12_gram169_checked box30328_12_gram170_checked

private def box30328_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram167_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75))).map Grid.toRows)
private def box30328_12_gram171_run0 : Option (Grid 12) := box30328_12_gram171_run0Rows.map Grid.ofRows
private theorem box30328_12_gram171_run0_eq : (box30328_12_gram167_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75)) = box30328_12_gram171_run0 := by decide +kernel

private theorem box30328_12_gram171_run : box30328_12_gram167_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a7b2a5ba75) = box30328_12_gram171_run0 :=
  box30328_12_gram171_run0_eq

private def box30328_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram171_run0 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram171_left : Option (Grid 12) := box30328_12_gram171_leftRows.map Grid.ofRows
private theorem box30328_12_gram171_left_eq : splitChild? row30328Orientation.signs box30328_12_gram171_run0 0 0 0 5 (148025120143701) false = box30328_12_gram171_left := by decide +kernel

private def box30328_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram171_run0 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram171_right : Option (Grid 12) := box30328_12_gram171_rightRows.map Grid.ofRows
private theorem box30328_12_gram171_right_eq : splitChild? row30328Orientation.signs box30328_12_gram171_run0 0 0 0 5 (148025120143701) true = box30328_12_gram171_right := by decide +kernel

private def box30328_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram171_left.bind (run row30328Orientation.signs 16 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150))).map Grid.toRows)
private def box30328_12_gram172_run0 : Option (Grid 12) := box30328_12_gram172_run0Rows.map Grid.ofRows
private theorem box30328_12_gram172_run0_eq : (box30328_12_gram171_left.bind (run row30328Orientation.signs 16 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150)) = box30328_12_gram172_run0 := by decide +kernel

private theorem box30328_12_gram172_run : box30328_12_gram171_left.bind (run row30328Orientation.signs 16 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150) = box30328_12_gram172_run0 :=
  box30328_12_gram172_run0_eq

def box30328_12_gram172 : Tree 12 := .close 16 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b0522150
private theorem box30328_12_gram172_checked : box30328_12_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram172_run (by decide +kernel)

private def box30328_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram171_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150))).map Grid.toRows)
private def box30328_12_gram173_run0 : Option (Grid 12) := box30328_12_gram173_run0Rows.map Grid.ofRows
private theorem box30328_12_gram173_run0_eq : (box30328_12_gram171_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150)) = box30328_12_gram173_run0 := by decide +kernel

private theorem box30328_12_gram173_run : box30328_12_gram171_right.bind (run row30328Orientation.signs 5 0xa0b571a5a152b0522150) = box30328_12_gram173_run0 :=
  box30328_12_gram173_run0_eq

private def box30328_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram173_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram173_left : Option (Grid 12) := box30328_12_gram173_leftRows.map Grid.ofRows
private theorem box30328_12_gram173_left_eq : splitChild? row30328Orientation.signs box30328_12_gram173_run0 0 0 0 7 (101493843031802) false = box30328_12_gram173_left := by decide +kernel

private def box30328_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram173_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram173_right : Option (Grid 12) := box30328_12_gram173_rightRows.map Grid.ofRows
private theorem box30328_12_gram173_right_eq : splitChild? row30328Orientation.signs box30328_12_gram173_run0 0 0 0 7 (101493843031802) true = box30328_12_gram173_right := by decide +kernel

private def box30328_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram173_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120))).map Grid.toRows)
private def box30328_12_gram174_run0 : Option (Grid 12) := box30328_12_gram174_run0Rows.map Grid.ofRows
private theorem box30328_12_gram174_run0_eq : (box30328_12_gram173_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120)) = box30328_12_gram174_run0 := by decide +kernel

private theorem box30328_12_gram174_run : box30328_12_gram173_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120) = box30328_12_gram174_run0 :=
  box30328_12_gram174_run0_eq

def box30328_12_gram174 : Tree 12 := .close 12 0xb0a7b075b052a051a120b210a0b7b0a7b052b27172a07120
private theorem box30328_12_gram174_checked : box30328_12_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram174_run (by decide +kernel)

private def box30328_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram173_right.bind (run row30328Orientation.signs 32 0x8765658387638653657263725372873282a072a032a0a3708730531063b8a8b731b7a0b782b680b6a2b572b5b1a571a5a8758675b275876565726072b052a051b3a0b2a072a0a370a150a1207120a0b772b5b052b210b0a7a0738073))).map Grid.toRows)
private def box30328_12_gram175_run0 : Option (Grid 12) := box30328_12_gram175_run0Rows.map Grid.ofRows
private theorem box30328_12_gram175_run0_eq : (box30328_12_gram173_right.bind (run row30328Orientation.signs 32 0x8765658387638653657263725372873282a072a032a0a3708730531063b8a8b731b7a0b782b680b6a2b572b5b1a571a5a8758675b275876565726072b052a051b3a0b2a072a0a370a150a1207120a0b772b5b052b210b0a7a0738073)) = box30328_12_gram175_run0 := by decide +kernel

private def box30328_12_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram175_run0.bind (run row30328Orientation.signs 14 0x8765658387638653657263725372873282a072a032a0a37087305310))).map Grid.toRows)
private def box30328_12_gram175_run32 : Option (Grid 12) := box30328_12_gram175_run32Rows.map Grid.ofRows
private theorem box30328_12_gram175_run32_eq : (box30328_12_gram175_run0.bind (run row30328Orientation.signs 14 0x8765658387638653657263725372873282a072a032a0a37087305310)) = box30328_12_gram175_run32 := by decide +kernel

private theorem box30328_12_gram175_run : box30328_12_gram173_right.bind (run row30328Orientation.signs 46 0x8765658387638653657263725372873282a072a032a0a3708730531063b8a8b731b7a0b782b680b6a2b572b5b1a571a5a8758675b275876565726072b052a051b3a0b2a072a0a370a150a1207120a0b772b5b052b210b0a7a0738073) = box30328_12_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x8765658387638653657263725372873282a072a032a0a3708730531063b8a8b731b7a0b782b680b6a2b572b5b1a571a5a8758675b275876565726072b052a051b3a0b2a072a0a370a150a1207120a0b772b5b052b210b0a7a0738073 box30328_12_gram175_run0_eq (box30328_12_gram175_run32_eq)

def box30328_12_gram175 : Tree 12 := .close 46 0x8765658387638653657263725372873282a072a032a0a3708730531063b8a8b731b7a0b782b680b6a2b572b5b1a571a5a8758675b275876565726072b052a051b3a0b2a072a0a370a150a1207120a0b772b5b052b210b0a7a0738073
private theorem box30328_12_gram175_checked : box30328_12_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram175_run (by decide +kernel)

def box30328_12_gram173 : Tree 12 := .split 5 0xa0b571a5a152b0522150 0 7 (101493843031802) box30328_12_gram174 box30328_12_gram175
private theorem box30328_12_gram173_checked : box30328_12_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram173_run box30328_12_gram173_left_eq box30328_12_gram173_right_eq box30328_12_gram174_checked box30328_12_gram175_checked

def box30328_12_gram171 : Tree 12 := .split 5 0x65a7b3a7b0a7b2a5ba75 0 5 (148025120143701) box30328_12_gram172 box30328_12_gram173
private theorem box30328_12_gram171_checked : box30328_12_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram171_run box30328_12_gram171_left_eq box30328_12_gram171_right_eq box30328_12_gram172_checked box30328_12_gram173_checked

def box30328_12_gram167 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram168 box30328_12_gram171
private theorem box30328_12_gram167_checked : box30328_12_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram167_run box30328_12_gram167_left_eq box30328_12_gram167_right_eq box30328_12_gram168_checked box30328_12_gram171_checked

def box30328_12_gram163 : Tree 12 := .split 2 0xa0737230 0 5 (136392300865726) box30328_12_gram164 box30328_12_gram167
private theorem box30328_12_gram163_checked : box30328_12_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram163_run box30328_12_gram163_left_eq box30328_12_gram163_right_eq box30328_12_gram164_checked box30328_12_gram167_checked

def box30328_12_gram155 : Tree 12 := .split 2 0xa1b5ba75 0 7 (89861023753827) box30328_12_gram156 box30328_12_gram163
theorem box30328_12_gram155_checked : box30328_12_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram155_run box30328_12_gram155_left_eq box30328_12_gram155_right_eq box30328_12_gram156_checked box30328_12_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
