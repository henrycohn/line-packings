module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram156_run : box30328_22_gram155_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram155_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram155_left

private def box30328_22_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram155_left 0 0 5 7 (-166255716338878) false).map Grid.toRows)
private def box30328_22_gram156_left : Option (Grid 12) := box30328_22_gram156_leftRows.map Grid.ofRows
private theorem box30328_22_gram156_left_eq : splitChild? row30328Orientation.signs box30328_22_gram155_left 0 0 5 7 (-166255716338878) false = box30328_22_gram156_left := by decide +kernel

private def box30328_22_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram155_left 0 0 5 7 (-166255716338878) true).map Grid.toRows)
private def box30328_22_gram156_right : Option (Grid 12) := box30328_22_gram156_rightRows.map Grid.ofRows
private theorem box30328_22_gram156_right_eq : splitChild? row30328Orientation.signs box30328_22_gram155_left 0 0 5 7 (-166255716338878) true = box30328_22_gram156_right := by decide +kernel

private def box30328_22_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram156_left.bind (run row30328Orientation.signs 10 0xa07272a071a5a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_22_gram157_run0 : Option (Grid 12) := box30328_22_gram157_run0Rows.map Grid.ofRows
private theorem box30328_22_gram157_run0_eq : (box30328_22_gram156_left.bind (run row30328Orientation.signs 10 0xa07272a071a5a072a05172b5a1b5b2a572a5ba75)) = box30328_22_gram157_run0 := by decide +kernel

private theorem box30328_22_gram157_run : box30328_22_gram156_left.bind (run row30328Orientation.signs 10 0xa07272a071a5a072a05172b5a1b5b2a572a5ba75) = box30328_22_gram157_run0 :=
  box30328_22_gram157_run0_eq

private def box30328_22_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram157_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram157_left : Option (Grid 12) := box30328_22_gram157_leftRows.map Grid.ofRows
private theorem box30328_22_gram157_left_eq : splitChild? row30328Orientation.signs box30328_22_gram157_run0 0 0 0 5 (139583736444561) false = box30328_22_gram157_left := by decide +kernel

private def box30328_22_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram157_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram157_right : Option (Grid 12) := box30328_22_gram157_rightRows.map Grid.ofRows
private theorem box30328_22_gram157_right_eq : splitChild? row30328Orientation.signs box30328_22_gram157_run0 0 0 0 5 (139583736444561) true = box30328_22_gram157_right := by decide +kernel

private def box30328_22_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram157_left.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120712072b5b2a571a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_22_gram158_run0 : Option (Grid 12) := box30328_22_gram158_run0Rows.map Grid.ofRows
private theorem box30328_22_gram158_run0_eq : (box30328_22_gram157_left.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120712072b5b2a571a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_22_gram158_run0 := by decide +kernel

private def box30328_22_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram158_run0.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120))).map Grid.toRows)
private def box30328_22_gram158_run32 : Option (Grid 12) := box30328_22_gram158_run32Rows.map Grid.ofRows
private theorem box30328_22_gram158_run32_eq : (box30328_22_gram158_run0.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120)) = box30328_22_gram158_run32 := by decide +kernel

private def box30328_22_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram158_run32.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b0))).map Grid.toRows)
private def box30328_22_gram158_run64 : Option (Grid 12) := box30328_22_gram158_run64Rows.map Grid.ofRows
private theorem box30328_22_gram158_run64_eq : (box30328_22_gram158_run32.bind (run row30328Orientation.signs 32 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b0)) = box30328_22_gram158_run64 := by decide +kernel

private def box30328_22_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram158_run64.bind (run row30328Orientation.signs 11 0x9276907697a2927676b097a090b69076a07290726072))).map Grid.toRows)
private def box30328_22_gram158_run96 : Option (Grid 12) := box30328_22_gram158_run96Rows.map Grid.ofRows
private theorem box30328_22_gram158_run96_eq : (box30328_22_gram158_run64.bind (run row30328Orientation.signs 11 0x9276907697a2927676b097a090b69076a07290726072)) = box30328_22_gram158_run96 := by decide +kernel

private theorem box30328_22_gram158_run : box30328_22_gram157_left.bind (run row30328Orientation.signs 107 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120712072b5b2a571a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_22_gram158_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120712072b5b2a571a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_22_gram158_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120 box30328_22_gram158_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b0 box30328_22_gram158_run64_eq (box30328_22_gram158_run96_eq)))

private def box30328_22_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram158_run96 0 0 0 7 (52975809796128) false).map Grid.toRows)
private def box30328_22_gram158_left : Option (Grid 12) := box30328_22_gram158_leftRows.map Grid.ofRows
private theorem box30328_22_gram158_left_eq : splitChild? row30328Orientation.signs box30328_22_gram158_run96 0 0 0 7 (52975809796128) false = box30328_22_gram158_left := by decide +kernel

private def box30328_22_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram158_run96 0 0 0 7 (52975809796128) true).map Grid.toRows)
private def box30328_22_gram158_right : Option (Grid 12) := box30328_22_gram158_rightRows.map Grid.ofRows
private theorem box30328_22_gram158_right_eq : splitChild? row30328Orientation.signs box30328_22_gram158_run96 0 0 0 7 (52975809796128) true = box30328_22_gram158_right := by decide +kernel

private def box30328_22_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram158_left.bind (run row30328Orientation.signs 7 0xa075a0727052507171b075a072a0))).map Grid.toRows)
private def box30328_22_gram159_run0 : Option (Grid 12) := box30328_22_gram159_run0Rows.map Grid.ofRows
private theorem box30328_22_gram159_run0_eq : (box30328_22_gram158_left.bind (run row30328Orientation.signs 7 0xa075a0727052507171b075a072a0)) = box30328_22_gram159_run0 := by decide +kernel

private theorem box30328_22_gram159_run : box30328_22_gram158_left.bind (run row30328Orientation.signs 7 0xa075a0727052507171b075a072a0) = box30328_22_gram159_run0 :=
  box30328_22_gram159_run0_eq

def box30328_22_gram159 : Tree 12 := .close 7 0xa075a0727052507171b075a072a0
private theorem box30328_22_gram159_checked : box30328_22_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram159_run (by decide +kernel)

private def box30328_22_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram158_right.bind (run row30328Orientation.signs 32 0x9184985393a2a3729172934197a095a081305310321043b880b692769076865397a2b071907197a0b3706370a2703170b410531053b731b795a79276907686b572b571a597a290a26372917276b071b097a075a0b3a093a0a370a2703270b170))).map Grid.toRows)
private def box30328_22_gram160_run0 : Option (Grid 12) := box30328_22_gram160_run0Rows.map Grid.ofRows
private theorem box30328_22_gram160_run0_eq : (box30328_22_gram158_right.bind (run row30328Orientation.signs 32 0x9184985393a2a3729172934197a095a081305310321043b880b692769076865397a2b071907197a0b3706370a2703170b410531053b731b795a79276907686b572b571a597a290a26372917276b071b097a075a0b3a093a0a370a2703270b170)) = box30328_22_gram160_run0 := by decide +kernel

private def box30328_22_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram160_run0.bind (run row30328Orientation.signs 16 0x9184985393a2a3729172934197a095a081305310321043b880b6927690768653))).map Grid.toRows)
private def box30328_22_gram160_run32 : Option (Grid 12) := box30328_22_gram160_run32Rows.map Grid.ofRows
private theorem box30328_22_gram160_run32_eq : (box30328_22_gram160_run0.bind (run row30328Orientation.signs 16 0x9184985393a2a3729172934197a095a081305310321043b880b6927690768653)) = box30328_22_gram160_run32 := by decide +kernel

private theorem box30328_22_gram160_run : box30328_22_gram158_right.bind (run row30328Orientation.signs 48 0x9184985393a2a3729172934197a095a081305310321043b880b692769076865397a2b071907197a0b3706370a2703170b410531053b731b795a79276907686b572b571a597a290a26372917276b071b097a075a0b3a093a0a370a2703270b170) = box30328_22_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x9184985393a2a3729172934197a095a081305310321043b880b692769076865397a2b071907197a0b3706370a2703170b410531053b731b795a79276907686b572b571a597a290a26372917276b071b097a075a0b3a093a0a370a2703270b170 box30328_22_gram160_run0_eq (box30328_22_gram160_run32_eq)

def box30328_22_gram160 : Tree 12 := .close 48 0x9184985393a2a3729172934197a095a081305310321043b880b692769076865397a2b071907197a0b3706370a2703170b410531053b731b795a79276907686b572b571a597a290a26372917276b071b097a075a0b3a093a0a370a2703270b170
private theorem box30328_22_gram160_checked : box30328_22_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram160_run (by decide +kernel)

def box30328_22_gram158 : Tree 12 := .split 107 0x9276907697a2927676b097a090b69076a072907260726052b07176b065b0b9a097a092a672b571a590a270a2a672a07260726052b071a6b076b065b075a072a0a270b17092a672b571a5a672a0726072b071a6b071b072a0a27075ba72b571a5a0726072b271b07171b075a072a0ba70a270b170ba5071a5b0a5a072a051a1b071b072a0ba7072b5b0a5b052b271a05172a0ba70a120712072b5b2a571a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 0 7 (52975809796128) box30328_22_gram159 box30328_22_gram160
private theorem box30328_22_gram158_checked : box30328_22_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram158_run box30328_22_gram158_left_eq box30328_22_gram158_right_eq box30328_22_gram159_checked box30328_22_gram160_checked

private def box30328_22_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram157_right.bind (run row30328Orientation.signs 5 0x6120b052a05140512150))).map Grid.toRows)
private def box30328_22_gram161_run0 : Option (Grid 12) := box30328_22_gram161_run0Rows.map Grid.ofRows
private theorem box30328_22_gram161_run0_eq : (box30328_22_gram157_right.bind (run row30328Orientation.signs 5 0x6120b052a05140512150)) = box30328_22_gram161_run0 := by decide +kernel

private theorem box30328_22_gram161_run : box30328_22_gram157_right.bind (run row30328Orientation.signs 5 0x6120b052a05140512150) = box30328_22_gram161_run0 :=
  box30328_22_gram161_run0_eq

private def box30328_22_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram161_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
private def box30328_22_gram161_left : Option (Grid 12) := box30328_22_gram161_leftRows.map Grid.ofRows
private theorem box30328_22_gram161_left_eq : splitChild? row30328Orientation.signs box30328_22_gram161_run0 0 0 0 7 (48313523612990) false = box30328_22_gram161_left := by decide +kernel

private def box30328_22_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram161_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
private def box30328_22_gram161_right : Option (Grid 12) := box30328_22_gram161_rightRows.map Grid.ofRows
private theorem box30328_22_gram161_right_eq : splitChild? row30328Orientation.signs box30328_22_gram161_run0 0 0 0 7 (48313523612990) true = box30328_22_gram161_right := by decide +kernel

private def box30328_22_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram161_left.bind (run row30328Orientation.signs 32 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071a051a6b076b0a1b0b2a072a0ba70a27092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_22_gram162_run0 : Option (Grid 12) := box30328_22_gram162_run0Rows.map Grid.ofRows
private theorem box30328_22_gram162_run0_eq : (box30328_22_gram161_left.bind (run row30328Orientation.signs 32 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071a051a6b076b0a1b0b2a072a0ba70a27092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120)) = box30328_22_gram162_run0 := by decide +kernel

private def box30328_22_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram162_run0.bind (run row30328Orientation.signs 22 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071))).map Grid.toRows)
private def box30328_22_gram162_run32 : Option (Grid 12) := box30328_22_gram162_run32Rows.map Grid.ofRows
private theorem box30328_22_gram162_run32_eq : (box30328_22_gram162_run0.bind (run row30328Orientation.signs 22 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071)) = box30328_22_gram162_run32 := by decide +kernel

private theorem box30328_22_gram162_run : box30328_22_gram161_left.bind (run row30328Orientation.signs 54 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071a051a6b076b0a1b0b2a072a0ba70a27092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120) = box30328_22_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071a051a6b076b0a1b0b2a072a0ba70a27092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120 box30328_22_gram162_run0_eq (box30328_22_gram162_run32_eq)

def box30328_22_gram162 : Tree 12 := .close 54 0x9762927176b091b071b0b9a097a072a0b1702170ba5090a790a69276907697a2b0a290a2a672a0726072b071a051a6b076b0a1b0b2a072a0ba70a27092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120
private theorem box30328_22_gram162_checked : box30328_22_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram162_run (by decide +kernel)

private theorem box30328_22_gram163_run : box30328_22_gram161_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram161_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram161_right

private def box30328_22_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram161_right 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram163_left : Option (Grid 12) := box30328_22_gram163_leftRows.map Grid.ofRows
private theorem box30328_22_gram163_left_eq : splitChild? row30328Orientation.signs box30328_22_gram161_right 0 0 5 7 (-187146056203559) false = box30328_22_gram163_left := by decide +kernel

private def box30328_22_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram161_right 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram163_right : Option (Grid 12) := box30328_22_gram163_rightRows.map Grid.ofRows
private theorem box30328_22_gram163_right_eq : splitChild? row30328Orientation.signs box30328_22_gram161_right 0 0 5 7 (-187146056203559) true = box30328_22_gram163_right := by decide +kernel

private def box30328_22_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram163_left.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram164_run0 : Option (Grid 12) := box30328_22_gram164_run0Rows.map Grid.ofRows
private theorem box30328_22_gram164_run0_eq : (box30328_22_gram163_left.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_22_gram164_run0 := by decide +kernel

private def box30328_22_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram164_run0.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270))).map Grid.toRows)
private def box30328_22_gram164_run32 : Option (Grid 12) := box30328_22_gram164_run32Rows.map Grid.ofRows
private theorem box30328_22_gram164_run32_eq : (box30328_22_gram164_run0.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270)) = box30328_22_gram164_run32 := by decide +kernel

private def box30328_22_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram164_run32.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051))).map Grid.toRows)
private def box30328_22_gram164_run64 : Option (Grid 12) := box30328_22_gram164_run64Rows.map Grid.ofRows
private theorem box30328_22_gram164_run64_eq : (box30328_22_gram164_run32.bind (run row30328Orientation.signs 32 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051)) = box30328_22_gram164_run64 := by decide +kernel

private def box30328_22_gram164_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram164_run64.bind (run row30328Orientation.signs 7 0x53b7b31092a66172a07290726072))).map Grid.toRows)
private def box30328_22_gram164_run96 : Option (Grid 12) := box30328_22_gram164_run96Rows.map Grid.ofRows
private theorem box30328_22_gram164_run96_eq : (box30328_22_gram164_run64.bind (run row30328Orientation.signs 7 0x53b7b31092a66172a07290726072)) = box30328_22_gram164_run96 := by decide +kernel

private theorem box30328_22_gram164_run : box30328_22_gram163_left.bind (run row30328Orientation.signs 103 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_22_gram164_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_22_gram164_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270 box30328_22_gram164_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051 box30328_22_gram164_run64_eq (box30328_22_gram164_run96_eq)))

private def box30328_22_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram164_run96 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram164_left : Option (Grid 12) := box30328_22_gram164_leftRows.map Grid.ofRows
private theorem box30328_22_gram164_left_eq : splitChild? row30328Orientation.signs box30328_22_gram164_run96 0 0 0 5 (150992513048507) false = box30328_22_gram164_left := by decide +kernel

private def box30328_22_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram164_run96 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram164_right : Option (Grid 12) := box30328_22_gram164_rightRows.map Grid.ofRows
private theorem box30328_22_gram164_right_eq : splitChild? row30328Orientation.signs box30328_22_gram164_run96 0 0 0 5 (150992513048507) true = box30328_22_gram164_right := by decide +kernel

private def box30328_22_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram164_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a032a0873082b680b692769076a0b5b0a580738653a37263726072605287b076b065b097a0b2a072a032a0ba70a27063b880b6865390a26372b052605286b1a05165b05310))).map Grid.toRows)
private def box30328_22_gram165_run0 : Option (Grid 12) := box30328_22_gram165_run0Rows.map Grid.ofRows
private theorem box30328_22_gram165_run0_eq : (box30328_22_gram164_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a032a0873082b680b692769076a0b5b0a580738653a37263726072605287b076b065b097a0b2a072a032a0ba70a27063b880b6865390a26372b052605286b1a05165b05310)) = box30328_22_gram165_run0 := by decide +kernel

private def box30328_22_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram165_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873297a032a08730))).map Grid.toRows)
private def box30328_22_gram165_run32 : Option (Grid 12) := box30328_22_gram165_run32Rows.map Grid.ofRows
private theorem box30328_22_gram165_run32_eq : (box30328_22_gram165_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873297a032a08730)) = box30328_22_gram165_run32 := by decide +kernel

private theorem box30328_22_gram165_run : box30328_22_gram164_left.bind (run row30328Orientation.signs 40 0x9184987291728172873297a032a0873082b680b692769076a0b5b0a580738653a37263726072605287b076b065b097a0b2a072a032a0ba70a27063b880b6865390a26372b052605286b1a05165b05310) = box30328_22_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x9184987291728172873297a032a0873082b680b692769076a0b5b0a580738653a37263726072605287b076b065b097a0b2a072a032a0ba70a27063b880b6865390a26372b052605286b1a05165b05310 box30328_22_gram165_run0_eq (box30328_22_gram165_run32_eq)

def box30328_22_gram165 : Tree 12 := .close 40 0x9184987291728172873297a032a0873082b680b692769076a0b5b0a580738653a37263726072605287b076b065b097a0b2a072a032a0ba70a27063b880b6865390a26372b052605286b1a05165b05310
private theorem box30328_22_gram165_checked : box30328_22_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram165_run (by decide +kernel)

private def box30328_22_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram164_right.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072b052a05176b065b0a1b097a0b2a072a032a0ba70b370a27092a6a0b5b0a590a2a3729072b05286b1a051a6b0a1b097a0b2a072a032a0ba70a270ba5021505310))).map Grid.toRows)
private def box30328_22_gram166_run0 : Option (Grid 12) := box30328_22_gram166_run0Rows.map Grid.ofRows
private theorem box30328_22_gram166_run0_eq : (box30328_22_gram164_right.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072b052a05176b065b0a1b097a0b2a072a032a0ba70b370a27092a6a0b5b0a590a2a3729072b05286b1a051a6b0a1b097a0b2a072a032a0ba70a270ba5021505310)) = box30328_22_gram166_run0 := by decide +kernel

private def box30328_22_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram166_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072))).map Grid.toRows)
private def box30328_22_gram166_run32 : Option (Grid 12) := box30328_22_gram166_run32Rows.map Grid.ofRows
private theorem box30328_22_gram166_run32_eq : (box30328_22_gram166_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072)) = box30328_22_gram166_run32 := by decide +kernel

private def box30328_22_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram166_run32.bind (run row30328Orientation.signs 11 0x9184987291728172873297a072a032a082b692769076))).map Grid.toRows)
private def box30328_22_gram166_run64 : Option (Grid 12) := box30328_22_gram166_run64Rows.map Grid.ofRows
private theorem box30328_22_gram166_run64_eq : (box30328_22_gram166_run32.bind (run row30328Orientation.signs 11 0x9184987291728172873297a072a032a082b692769076)) = box30328_22_gram166_run64 := by decide +kernel

private theorem box30328_22_gram166_run : box30328_22_gram164_right.bind (run row30328Orientation.signs 75 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072b052a05176b065b0a1b097a0b2a072a032a0ba70b370a27092a6a0b5b0a590a2a3729072b05286b1a051a6b0a1b097a0b2a072a032a0ba70a270ba5021505310) = box30328_22_gram166_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072b052a05176b065b0a1b097a0b2a072a032a0ba70b370a27092a6a0b5b0a590a2a3729072b05286b1a051a6b0a1b097a0b2a072a032a0ba70a270ba5021505310 box30328_22_gram166_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072 box30328_22_gram166_run32_eq (box30328_22_gram166_run64_eq))

def box30328_22_gram166 : Tree 12 := .close 75 0x9184987291728172873297a072a032a082b692769076a0b586538253a372a2b1a05187b076b065b0a1b071b097a0b2a072a032a0ba706370a270b17063b853b782b680b69076a0b5b0a5865390a2a372637290726072b052a05176b065b0a1b097a0b2a072a032a0ba70b370a27092a6a0b5b0a590a2a3729072b05286b1a051a6b0a1b097a0b2a072a032a0ba70a270ba5021505310
private theorem box30328_22_gram166_checked : box30328_22_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram166_run (by decide +kernel)

def box30328_22_gram164 : Tree 12 := .split 103 0x53b7b31092a66172a07290726072b052b071a051a6b076b097a0b2a0317031b79072607297a072a0ba70b31031b792a69072a1b071b097a0b1703170b31031b790a2a672a372a072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a270b1703170ba5092a6a672a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram165 box30328_22_gram166
private theorem box30328_22_gram164_checked : box30328_22_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram164_run box30328_22_gram164_left_eq box30328_22_gram164_right_eq box30328_22_gram165_checked box30328_22_gram166_checked

private def box30328_22_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram163_right.bind (run row30328Orientation.signs 32 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0b17021707210b0a792a672b571a5a672a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram167_run0 : Option (Grid 12) := box30328_22_gram167_run0Rows.map Grid.ofRows
private theorem box30328_22_gram167_run0_eq : (box30328_22_gram163_right.bind (run row30328Orientation.signs 32 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0b17021707210b0a792a672b571a5a672a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75)) = box30328_22_gram167_run0 := by decide +kernel

private def box30328_22_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram167_run0.bind (run row30328Orientation.signs 32 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b5))).map Grid.toRows)
private def box30328_22_gram167_run32 : Option (Grid 12) := box30328_22_gram167_run32Rows.map Grid.ofRows
private theorem box30328_22_gram167_run32_eq : (box30328_22_gram167_run0.bind (run row30328Orientation.signs 32 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b5)) = box30328_22_gram167_run32 := by decide +kernel

private def box30328_22_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram167_run32.bind (run row30328Orientation.signs 18 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a9))).map Grid.toRows)
private def box30328_22_gram167_run64 : Option (Grid 12) := box30328_22_gram167_run64Rows.map Grid.ofRows
private theorem box30328_22_gram167_run64_eq : (box30328_22_gram167_run32.bind (run row30328Orientation.signs 18 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a9)) = box30328_22_gram167_run64 := by decide +kernel

private theorem box30328_22_gram167_run : box30328_22_gram163_right.bind (run row30328Orientation.signs 82 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0b17021707210b0a792a672b571a5a672a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75) = box30328_22_gram167_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0b17021707210b0a792a672b571a5a672a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75 box30328_22_gram167_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b5 box30328_22_gram167_run32_eq (box30328_22_gram167_run64_eq))

def box30328_22_gram167 : Tree 12 := .close 82 0x7462743242a1a461a6b0a1b074a032a0ba70a460645054104310421064a942a961a940a931b792a690a6907697a2b3a290a2a6726572a37291726172a0726072b052a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a370a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0b17021707210b0a792a672b571a5a672a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75
private theorem box30328_22_gram167_checked : box30328_22_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram167_run (by decide +kernel)

def box30328_22_gram163 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram164 box30328_22_gram167
private theorem box30328_22_gram163_checked : box30328_22_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram163_run box30328_22_gram163_left_eq box30328_22_gram163_right_eq box30328_22_gram164_checked box30328_22_gram167_checked

def box30328_22_gram161 : Tree 12 := .split 5 0x6120b052a05140512150 0 7 (48313523612990) box30328_22_gram162 box30328_22_gram163
private theorem box30328_22_gram161_checked : box30328_22_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram161_run box30328_22_gram161_left_eq box30328_22_gram161_right_eq box30328_22_gram162_checked box30328_22_gram163_checked

def box30328_22_gram157 : Tree 12 := .split 10 0xa07272a071a5a072a05172b5a1b5b2a572a5ba75 0 5 (139583736444561) box30328_22_gram158 box30328_22_gram161
private theorem box30328_22_gram157_checked : box30328_22_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram156_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram157_run box30328_22_gram157_left_eq box30328_22_gram157_right_eq box30328_22_gram158_checked box30328_22_gram161_checked

private def box30328_22_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram168_run0 : Option (Grid 12) := box30328_22_gram168_run0Rows.map Grid.ofRows
private theorem box30328_22_gram168_run0_eq : (box30328_22_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_22_gram168_run0 := by decide +kernel

private theorem box30328_22_gram168_run : box30328_22_gram156_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_22_gram168_run0 :=
  box30328_22_gram168_run0_eq

private def box30328_22_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram168_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram168_left : Option (Grid 12) := box30328_22_gram168_leftRows.map Grid.ofRows
private theorem box30328_22_gram168_left_eq : splitChild? row30328Orientation.signs box30328_22_gram168_run0 0 0 0 5 (139583736444561) false = box30328_22_gram168_left := by decide +kernel

private def box30328_22_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram168_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram168_right : Option (Grid 12) := box30328_22_gram168_rightRows.map Grid.ofRows
private theorem box30328_22_gram168_right_eq : splitChild? row30328Orientation.signs box30328_22_gram168_run0 0 0 0 5 (139583736444561) true = box30328_22_gram168_right := by decide +kernel

private def box30328_22_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram168_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_22_gram169_run0 : Option (Grid 12) := box30328_22_gram169_run0Rows.map Grid.ofRows
private theorem box30328_22_gram169_run0_eq : (box30328_22_gram168_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_22_gram169_run0 := by decide +kernel

private theorem box30328_22_gram169_run : box30328_22_gram168_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_22_gram169_run0 :=
  box30328_22_gram169_run0_eq

private def box30328_22_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram169_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
private def box30328_22_gram169_left : Option (Grid 12) := box30328_22_gram169_leftRows.map Grid.ofRows
private theorem box30328_22_gram169_left_eq : splitChild? row30328Orientation.signs box30328_22_gram169_run0 0 0 0 7 (48313523612990) false = box30328_22_gram169_left := by decide +kernel

private def box30328_22_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram169_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
private def box30328_22_gram169_right : Option (Grid 12) := box30328_22_gram169_rightRows.map Grid.ofRows
private theorem box30328_22_gram169_right_eq : splitChild? row30328Orientation.signs box30328_22_gram169_run0 0 0 0 7 (48313523612990) true = box30328_22_gram169_right := by decide +kernel

private def box30328_22_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram169_left.bind (run row30328Orientation.signs 6 0x70a5a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_22_gram170_run0 : Option (Grid 12) := box30328_22_gram170_run0Rows.map Grid.ofRows
private theorem box30328_22_gram170_run0_eq : (box30328_22_gram169_left.bind (run row30328Orientation.signs 6 0x70a5a051a120a0b7b0a7a072)) = box30328_22_gram170_run0 := by decide +kernel

private theorem box30328_22_gram170_run : box30328_22_gram169_left.bind (run row30328Orientation.signs 6 0x70a5a051a120a0b7b0a7a072) = box30328_22_gram170_run0 :=
  box30328_22_gram170_run0_eq

def box30328_22_gram170 : Tree 12 := .close 6 0x70a5a051a120a0b7b0a7a072
private theorem box30328_22_gram170_checked : box30328_22_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram170_run (by decide +kernel)

private theorem box30328_22_gram171_run : box30328_22_gram169_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram169_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram169_right

private def box30328_22_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram169_right 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram171_left : Option (Grid 12) := box30328_22_gram171_leftRows.map Grid.ofRows
private theorem box30328_22_gram171_left_eq : splitChild? row30328Orientation.signs box30328_22_gram169_right 0 0 5 7 (-145365376474197) false = box30328_22_gram171_left := by decide +kernel

private def box30328_22_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram169_right 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram171_right : Option (Grid 12) := box30328_22_gram171_rightRows.map Grid.ofRows
private theorem box30328_22_gram171_right_eq : splitChild? row30328Orientation.signs box30328_22_gram169_right 0 0 5 7 (-145365376474197) true = box30328_22_gram171_right := by decide +kernel

private def box30328_22_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram171_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram172_run0 : Option (Grid 12) := box30328_22_gram172_run0Rows.map Grid.ofRows
private theorem box30328_22_gram172_run0_eq : (box30328_22_gram171_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_22_gram172_run0 := by decide +kernel

private theorem box30328_22_gram172_run : box30328_22_gram171_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_22_gram172_run0 :=
  box30328_22_gram172_run0_eq

def box30328_22_gram172 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_22_gram172_checked : box30328_22_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram172_run (by decide +kernel)

private def box30328_22_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram171_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram173_run0 : Option (Grid 12) := box30328_22_gram173_run0Rows.map Grid.ofRows
private theorem box30328_22_gram173_run0_eq : (box30328_22_gram171_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75)) = box30328_22_gram173_run0 := by decide +kernel

private theorem box30328_22_gram173_run : box30328_22_gram171_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75) = box30328_22_gram173_run0 :=
  box30328_22_gram173_run0_eq

def box30328_22_gram173 : Tree 12 := .close 7 0x20512170725072b5b2a571a5ba75
private theorem box30328_22_gram173_checked : box30328_22_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram173_run (by decide +kernel)

def box30328_22_gram171 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram172 box30328_22_gram173
private theorem box30328_22_gram171_checked : box30328_22_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram171_run box30328_22_gram171_left_eq box30328_22_gram171_right_eq box30328_22_gram172_checked box30328_22_gram173_checked

def box30328_22_gram169 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (48313523612990) box30328_22_gram170 box30328_22_gram171
private theorem box30328_22_gram169_checked : box30328_22_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram169_run box30328_22_gram169_left_eq box30328_22_gram169_right_eq box30328_22_gram170_checked box30328_22_gram171_checked

private def box30328_22_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram168_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_22_gram174_run0 : Option (Grid 12) := box30328_22_gram174_run0Rows.map Grid.ofRows
private theorem box30328_22_gram174_run0_eq : (box30328_22_gram168_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_22_gram174_run0 := by decide +kernel

private theorem box30328_22_gram174_run : box30328_22_gram168_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_22_gram174_run0 :=
  box30328_22_gram174_run0_eq

private def box30328_22_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram174_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
private def box30328_22_gram174_left : Option (Grid 12) := box30328_22_gram174_leftRows.map Grid.ofRows
private theorem box30328_22_gram174_left_eq : splitChild? row30328Orientation.signs box30328_22_gram174_run0 0 0 0 7 (48313523612990) false = box30328_22_gram174_left := by decide +kernel

private def box30328_22_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram174_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
private def box30328_22_gram174_right : Option (Grid 12) := box30328_22_gram174_rightRows.map Grid.ofRows
private theorem box30328_22_gram174_right_eq : splitChild? row30328Orientation.signs box30328_22_gram174_run0 0 0 0 7 (48313523612990) true = box30328_22_gram174_right := by decide +kernel

private def box30328_22_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram174_left.bind (run row30328Orientation.signs 24 0x715075207120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_22_gram175_run0 : Option (Grid 12) := box30328_22_gram175_run0Rows.map Grid.ofRows
private theorem box30328_22_gram175_run0_eq : (box30328_22_gram174_left.bind (run row30328Orientation.signs 24 0x715075207120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0)) = box30328_22_gram175_run0 := by decide +kernel

private theorem box30328_22_gram175_run : box30328_22_gram174_left.bind (run row30328Orientation.signs 24 0x715075207120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0) = box30328_22_gram175_run0 :=
  box30328_22_gram175_run0_eq

def box30328_22_gram175 : Tree 12 := .close 24 0x715075207120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0
private theorem box30328_22_gram175_checked : box30328_22_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram175_run (by decide +kernel)

private theorem box30328_22_gram176_run : box30328_22_gram174_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram174_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram174_right

private def box30328_22_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram174_right 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram176_left : Option (Grid 12) := box30328_22_gram176_leftRows.map Grid.ofRows
private theorem box30328_22_gram176_left_eq : splitChild? row30328Orientation.signs box30328_22_gram174_right 0 0 5 7 (-145365376474197) false = box30328_22_gram176_left := by decide +kernel

private def box30328_22_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram174_right 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram176_right : Option (Grid 12) := box30328_22_gram176_rightRows.map Grid.ofRows
private theorem box30328_22_gram176_right_eq : splitChild? row30328Orientation.signs box30328_22_gram174_right 0 0 5 7 (-145365376474197) true = box30328_22_gram176_right := by decide +kernel

private def box30328_22_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram176_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram177_run0 : Option (Grid 12) := box30328_22_gram177_run0Rows.map Grid.ofRows
private theorem box30328_22_gram177_run0_eq : (box30328_22_gram176_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_22_gram177_run0 := by decide +kernel

private theorem box30328_22_gram177_run : box30328_22_gram176_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_22_gram177_run0 :=
  box30328_22_gram177_run0_eq

def box30328_22_gram177 : Tree 12 := .close 16 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_22_gram177_checked : box30328_22_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram177_run (by decide +kernel)

private def box30328_22_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram176_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a1b7a0b7b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram178_run0 : Option (Grid 12) := box30328_22_gram178_run0Rows.map Grid.ofRows
private theorem box30328_22_gram178_run0_eq : (box30328_22_gram176_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a1b7a0b7b052712072b5b2a571a5ba75)) = box30328_22_gram178_run0 := by decide +kernel

private theorem box30328_22_gram178_run : box30328_22_gram176_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a1b7a0b7b052712072b5b2a571a5ba75) = box30328_22_gram178_run0 :=
  box30328_22_gram178_run0_eq

def box30328_22_gram178 : Tree 12 := .close 11 0x70a5a075a051a1b7a0b7b052712072b5b2a571a5ba75
private theorem box30328_22_gram178_checked : box30328_22_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram178_run (by decide +kernel)

def box30328_22_gram176 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram177 box30328_22_gram178
private theorem box30328_22_gram176_checked : box30328_22_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram176_run box30328_22_gram176_left_eq box30328_22_gram176_right_eq box30328_22_gram177_checked box30328_22_gram178_checked

def box30328_22_gram174 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (48313523612990) box30328_22_gram175 box30328_22_gram176
private theorem box30328_22_gram174_checked : box30328_22_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram174_run box30328_22_gram174_left_eq box30328_22_gram174_right_eq box30328_22_gram175_checked box30328_22_gram176_checked

def box30328_22_gram168 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (139583736444561) box30328_22_gram169 box30328_22_gram174
private theorem box30328_22_gram168_checked : box30328_22_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram168_run box30328_22_gram168_left_eq box30328_22_gram168_right_eq box30328_22_gram169_checked box30328_22_gram174_checked

def box30328_22_gram156 : Tree 12 := .split 0 0x0 5 7 (-166255716338878) box30328_22_gram157 box30328_22_gram168
theorem box30328_22_gram156_checked : box30328_22_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram156_run box30328_22_gram156_left_eq box30328_22_gram156_right_eq box30328_22_gram157_checked box30328_22_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
