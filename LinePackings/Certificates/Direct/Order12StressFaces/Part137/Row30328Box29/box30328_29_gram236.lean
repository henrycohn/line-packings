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
private def box30328_29_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram235_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_29_gram236_run0 : Option (Grid 12) := box30328_29_gram236_run0Rows.map Grid.ofRows
private theorem box30328_29_gram236_run0_eq : (box30328_29_gram235_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_29_gram236_run0 := by decide +kernel

private theorem box30328_29_gram236_run : box30328_29_gram235_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_29_gram236_run0 :=
  box30328_29_gram236_run0_eq

private def box30328_29_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram236_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram236_left : Option (Grid 12) := box30328_29_gram236_leftRows.map Grid.ofRows
private theorem box30328_29_gram236_left_eq : splitChild? row30328Orientation.signs box30328_29_gram236_run0 0 0 0 7 (51827411798673) false = box30328_29_gram236_left := by decide +kernel

private def box30328_29_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram236_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram236_right : Option (Grid 12) := box30328_29_gram236_rightRows.map Grid.ofRows
private theorem box30328_29_gram236_right_eq : splitChild? row30328Orientation.signs box30328_29_gram236_run0 0 0 0 7 (51827411798673) true = box30328_29_gram236_right := by decide +kernel

private def box30328_29_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram236_left.bind (run row30328Orientation.signs 27 0x217072507150215075ba50a772b571a570a5a07275a072a0ba7072b5a072b052b271a051a120721072b571a5a172a072b27171207210))).map Grid.toRows)
private def box30328_29_gram237_run0 : Option (Grid 12) := box30328_29_gram237_run0Rows.map Grid.ofRows
private theorem box30328_29_gram237_run0_eq : (box30328_29_gram236_left.bind (run row30328Orientation.signs 27 0x217072507150215075ba50a772b571a570a5a07275a072a0ba7072b5a072b052b271a051a120721072b571a5a172a072b27171207210)) = box30328_29_gram237_run0 := by decide +kernel

private theorem box30328_29_gram237_run : box30328_29_gram236_left.bind (run row30328Orientation.signs 27 0x217072507150215075ba50a772b571a570a5a07275a072a0ba7072b5a072b052b271a051a120721072b571a5a172a072b27171207210) = box30328_29_gram237_run0 :=
  box30328_29_gram237_run0_eq

def box30328_29_gram237 : Tree 12 := .close 27 0x217072507150215075ba50a772b571a570a5a07275a072a0ba7072b5a072b052b271a051a120721072b571a5a172a072b27171207210
private theorem box30328_29_gram237_checked : box30328_29_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram237_run (by decide +kernel)

private theorem box30328_29_gram238_run : box30328_29_gram236_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram236_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram236_right

private def box30328_29_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram236_right 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram238_left : Option (Grid 12) := box30328_29_gram238_leftRows.map Grid.ofRows
private theorem box30328_29_gram238_left_eq : splitChild? row30328Orientation.signs box30328_29_gram236_right 0 0 5 7 (-189358586733260) false = box30328_29_gram238_left := by decide +kernel

private def box30328_29_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram236_right 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram238_right : Option (Grid 12) := box30328_29_gram238_rightRows.map Grid.ofRows
private theorem box30328_29_gram238_right_eq : splitChild? row30328Orientation.signs box30328_29_gram236_right 0 0 5 7 (-189358586733260) true = box30328_29_gram238_right := by decide +kernel

private def box30328_29_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram238_left.bind (run row30328Orientation.signs 15 0x72b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram239_run0 : Option (Grid 12) := box30328_29_gram239_run0Rows.map Grid.ofRows
private theorem box30328_29_gram239_run0_eq : (box30328_29_gram238_left.bind (run row30328Orientation.signs 15 0x72b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_29_gram239_run0 := by decide +kernel

private theorem box30328_29_gram239_run : box30328_29_gram238_left.bind (run row30328Orientation.signs 15 0x72b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_29_gram239_run0 :=
  box30328_29_gram239_run0_eq

private def box30328_29_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram239_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram239_left : Option (Grid 12) := box30328_29_gram239_leftRows.map Grid.ofRows
private theorem box30328_29_gram239_left_eq : splitChild? row30328Orientation.signs box30328_29_gram239_run0 0 0 0 5 (130578416770589) false = box30328_29_gram239_left := by decide +kernel

private def box30328_29_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram239_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram239_right : Option (Grid 12) := box30328_29_gram239_rightRows.map Grid.ofRows
private theorem box30328_29_gram239_right_eq : splitChild? row30328Orientation.signs box30328_29_gram239_run0 0 0 0 5 (130578416770589) true = box30328_29_gram239_right := by decide +kernel

private def box30328_29_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram239_left.bind (run row30328Orientation.signs 21 0xb3a0a372321031b7b3a0b410b210a8b5a672a372a072b071ba703270b17071207210b0524251a0512150))).map Grid.toRows)
private def box30328_29_gram240_run0 : Option (Grid 12) := box30328_29_gram240_run0Rows.map Grid.ofRows
private theorem box30328_29_gram240_run0_eq : (box30328_29_gram239_left.bind (run row30328Orientation.signs 21 0xb3a0a372321031b7b3a0b410b210a8b5a672a372a072b071ba703270b17071207210b0524251a0512150)) = box30328_29_gram240_run0 := by decide +kernel

private theorem box30328_29_gram240_run : box30328_29_gram239_left.bind (run row30328Orientation.signs 21 0xb3a0a372321031b7b3a0b410b210a8b5a672a372a072b071ba703270b17071207210b0524251a0512150) = box30328_29_gram240_run0 :=
  box30328_29_gram240_run0_eq

private def box30328_29_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram240_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram240_left : Option (Grid 12) := box30328_29_gram240_leftRows.map Grid.ofRows
private theorem box30328_29_gram240_left_eq : splitChild? row30328Orientation.signs box30328_29_gram240_run0 0 0 0 7 (63077555366089) false = box30328_29_gram240_left := by decide +kernel

private def box30328_29_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram240_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram240_right : Option (Grid 12) := box30328_29_gram240_rightRows.map Grid.ofRows
private theorem box30328_29_gram240_right_eq : splitChild? row30328Orientation.signs box30328_29_gram240_run0 0 0 0 7 (63077555366089) true = box30328_29_gram240_right := by decide +kernel

private def box30328_29_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram240_left.bind (run row30328Orientation.signs 4 0x50a770a5a075a072))).map Grid.toRows)
private def box30328_29_gram241_run0 : Option (Grid 12) := box30328_29_gram241_run0Rows.map Grid.ofRows
private theorem box30328_29_gram241_run0_eq : (box30328_29_gram240_left.bind (run row30328Orientation.signs 4 0x50a770a5a075a072)) = box30328_29_gram241_run0 := by decide +kernel

private theorem box30328_29_gram241_run : box30328_29_gram240_left.bind (run row30328Orientation.signs 4 0x50a770a5a075a072) = box30328_29_gram241_run0 :=
  box30328_29_gram241_run0_eq

def box30328_29_gram241 : Tree 12 := .close 4 0x50a770a5a075a072
private theorem box30328_29_gram241_checked : box30328_29_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram240_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram241_run (by decide +kernel)

private def box30328_29_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram240_right.bind (run row30328Orientation.signs 22 0x92a674838732a6b076b065b082b686536072605276b063b88653a372637265b0321043b853b76072b3703170))).map Grid.toRows)
private def box30328_29_gram242_run0 : Option (Grid 12) := box30328_29_gram242_run0Rows.map Grid.ofRows
private theorem box30328_29_gram242_run0_eq : (box30328_29_gram240_right.bind (run row30328Orientation.signs 22 0x92a674838732a6b076b065b082b686536072605276b063b88653a372637265b0321043b853b76072b3703170)) = box30328_29_gram242_run0 := by decide +kernel

private theorem box30328_29_gram242_run : box30328_29_gram240_right.bind (run row30328Orientation.signs 22 0x92a674838732a6b076b065b082b686536072605276b063b88653a372637265b0321043b853b76072b3703170) = box30328_29_gram242_run0 :=
  box30328_29_gram242_run0_eq

private def box30328_29_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram242_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram242_left : Option (Grid 12) := box30328_29_gram242_leftRows.map Grid.ofRows
private theorem box30328_29_gram242_left_eq : splitChild? row30328Orientation.signs box30328_29_gram242_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram242_left := by decide +kernel

private def box30328_29_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram242_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram242_right : Option (Grid 12) := box30328_29_gram242_rightRows.map Grid.ofRows
private theorem box30328_29_gram242_right_eq : splitChild? row30328Orientation.signs box30328_29_gram242_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram242_right := by decide +kernel

private def box30328_29_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram242_left.bind (run row30328Orientation.signs 32 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0b370a120321064a963b882b680b692a6a8538653825390a2a6726572a37263726172a0726072a4324271b0714231a270b17031707120721063b853b772b571a5))).map Grid.toRows)
private def box30328_29_gram243_run0 : Option (Grid 12) := box30328_29_gram243_run0Rows.map Grid.ofRows
private theorem box30328_29_gram243_run0_eq : (box30328_29_gram242_left.bind (run row30328Orientation.signs 32 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0b370a120321064a963b882b680b692a6a8538653825390a2a6726572a37263726172a0726072a4324271b0714231a270b17031707120721063b853b772b571a5)) = box30328_29_gram243_run0 := by decide +kernel

private def box30328_29_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram243_run0.bind (run row30328Orientation.signs 32 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0))).map Grid.toRows)
private def box30328_29_gram243_run32 : Option (Grid 12) := box30328_29_gram243_run32Rows.map Grid.ofRows
private theorem box30328_29_gram243_run32_eq : (box30328_29_gram243_run0.bind (run row30328Orientation.signs 32 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0)) = box30328_29_gram243_run32 := by decide +kernel

private def box30328_29_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram243_run32.bind (run row30328Orientation.signs 13 0x904393a243a29072a342934290b19271b9619761936143614261))).map Grid.toRows)
private def box30328_29_gram243_run64 : Option (Grid 12) := box30328_29_gram243_run64Rows.map Grid.ofRows
private theorem box30328_29_gram243_run64_eq : (box30328_29_gram243_run32.bind (run row30328Orientation.signs 13 0x904393a243a29072a342934290b19271b9619761936143614261)) = box30328_29_gram243_run64 := by decide +kernel

private theorem box30328_29_gram243_run : box30328_29_gram242_left.bind (run row30328Orientation.signs 77 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0b370a120321064a963b882b680b692a6a8538653825390a2a6726572a37263726172a0726072a4324271b0714231a270b17031707120721063b853b772b571a5) = box30328_29_gram243_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0b370a120321064a963b882b680b692a6a8538653825390a2a6726572a37263726172a0726072a4324271b0714231a270b17031707120721063b853b772b571a5 box30328_29_gram243_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0 box30328_29_gram243_run32_eq (box30328_29_gram243_run64_eq))

def box30328_29_gram243 : Tree 12 := .close 77 0x904393a243a29072a342934290b19271b96197619361436142614061934164314031b9a097a064a961a963b892a6a49691848653a4829872a372637291726172907260726052a83287328132643187b0a6b076b065b097a093a0b370a120321064a963b882b680b692a6a8538653825390a2a6726572a37263726172a0726072a4324271b0714231a270b17031707120721063b853b772b571a5
private theorem box30328_29_gram243_checked : box30328_29_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram243_run (by decide +kernel)

private def box30328_29_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram242_right.bind (run row30328Orientation.signs 3 0xb0a5b075a075))).map Grid.toRows)
private def box30328_29_gram244_run0 : Option (Grid 12) := box30328_29_gram244_run0Rows.map Grid.ofRows
private theorem box30328_29_gram244_run0_eq : (box30328_29_gram242_right.bind (run row30328Orientation.signs 3 0xb0a5b075a075)) = box30328_29_gram244_run0 := by decide +kernel

private theorem box30328_29_gram244_run : box30328_29_gram242_right.bind (run row30328Orientation.signs 3 0xb0a5b075a075) = box30328_29_gram244_run0 :=
  box30328_29_gram244_run0_eq

def box30328_29_gram244 : Tree 12 := .close 3 0xb0a5b075a075
private theorem box30328_29_gram244_checked : box30328_29_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram244_run (by decide +kernel)

def box30328_29_gram242 : Tree 12 := .split 22 0x92a674838732a6b076b065b082b686536072605276b063b88653a372637265b0321043b853b76072b3703170 5 7 (-199344004237883) box30328_29_gram243 box30328_29_gram244
private theorem box30328_29_gram242_checked : box30328_29_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram242_run box30328_29_gram242_left_eq box30328_29_gram242_right_eq box30328_29_gram243_checked box30328_29_gram244_checked

def box30328_29_gram240 : Tree 12 := .split 21 0xb3a0a372321031b7b3a0b410b210a8b5a672a372a072b071ba703270b17071207210b0524251a0512150 0 7 (63077555366089) box30328_29_gram241 box30328_29_gram242
private theorem box30328_29_gram240_checked : box30328_29_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram240_run box30328_29_gram240_left_eq box30328_29_gram240_right_eq box30328_29_gram241_checked box30328_29_gram242_checked

private def box30328_29_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram239_right.bind (run row30328Orientation.signs 26 0x637232a0a37232a0a37232a0a37232a0a37232a0a372b07172a032a071b0a672a0726072b07172a0ba70a370a270b052a0512150))).map Grid.toRows)
private def box30328_29_gram245_run0 : Option (Grid 12) := box30328_29_gram245_run0Rows.map Grid.ofRows
private theorem box30328_29_gram245_run0_eq : (box30328_29_gram239_right.bind (run row30328Orientation.signs 26 0x637232a0a37232a0a37232a0a37232a0a37232a0a372b07172a032a071b0a672a0726072b07172a0ba70a370a270b052a0512150)) = box30328_29_gram245_run0 := by decide +kernel

private theorem box30328_29_gram245_run : box30328_29_gram239_right.bind (run row30328Orientation.signs 26 0x637232a0a37232a0a37232a0a37232a0a37232a0a372b07172a032a071b0a672a0726072b07172a0ba70a370a270b052a0512150) = box30328_29_gram245_run0 :=
  box30328_29_gram245_run0_eq

private def box30328_29_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram245_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram245_left : Option (Grid 12) := box30328_29_gram245_leftRows.map Grid.ofRows
private theorem box30328_29_gram245_left_eq : splitChild? row30328Orientation.signs box30328_29_gram245_run0 0 0 0 7 (63077555366089) false = box30328_29_gram245_left := by decide +kernel

private def box30328_29_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram245_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram245_right : Option (Grid 12) := box30328_29_gram245_rightRows.map Grid.ofRows
private theorem box30328_29_gram245_right_eq : splitChild? row30328Orientation.signs box30328_29_gram245_run0 0 0 0 7 (63077555366089) true = box30328_29_gram245_right := by decide +kernel

private def box30328_29_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram245_left.bind (run row30328Orientation.signs 32 0x634163703170431064a940a943b831b790a690a2a672617260726052a451a6b076b065b0a1b071b072a0b37092a6a672a0726072b071a6b071b0b3a072a0ba70a370a270b170))).map Grid.toRows)
private def box30328_29_gram246_run0 : Option (Grid 12) := box30328_29_gram246_run0Rows.map Grid.ofRows
private theorem box30328_29_gram246_run0_eq : (box30328_29_gram245_left.bind (run row30328Orientation.signs 32 0x634163703170431064a940a943b831b790a690a2a672617260726052a451a6b076b065b0a1b071b072a0b37092a6a672a0726072b071a6b071b0b3a072a0ba70a370a270b170)) = box30328_29_gram246_run0 := by decide +kernel

private def box30328_29_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram246_run0.bind (run row30328Orientation.signs 3 0x634163703170))).map Grid.toRows)
private def box30328_29_gram246_run32 : Option (Grid 12) := box30328_29_gram246_run32Rows.map Grid.ofRows
private theorem box30328_29_gram246_run32_eq : (box30328_29_gram246_run0.bind (run row30328Orientation.signs 3 0x634163703170)) = box30328_29_gram246_run32 := by decide +kernel

private theorem box30328_29_gram246_run : box30328_29_gram245_left.bind (run row30328Orientation.signs 35 0x634163703170431064a940a943b831b790a690a2a672617260726052a451a6b076b065b0a1b071b072a0b37092a6a672a0726072b071a6b071b0b3a072a0ba70a370a270b170) = box30328_29_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x634163703170431064a940a943b831b790a690a2a672617260726052a451a6b076b065b0a1b071b072a0b37092a6a672a0726072b071a6b071b0b3a072a0ba70a370a270b170 box30328_29_gram246_run0_eq (box30328_29_gram246_run32_eq)

def box30328_29_gram246 : Tree 12 := .close 35 0x634163703170431064a940a943b831b790a690a2a672617260726052a451a6b076b065b0a1b071b072a0b37092a6a672a0726072b071a6b071b0b3a072a0ba70a370a270b170
private theorem box30328_29_gram246_checked : box30328_29_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram246_run (by decide +kernel)

private def box30328_29_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram245_right.bind (run row30328Orientation.signs 19 0x63b892a6865363b8865363705310321053b76052a6b065b0b370317031b7607276b0b3a0a370))).map Grid.toRows)
private def box30328_29_gram247_run0 : Option (Grid 12) := box30328_29_gram247_run0Rows.map Grid.ofRows
private theorem box30328_29_gram247_run0_eq : (box30328_29_gram245_right.bind (run row30328Orientation.signs 19 0x63b892a6865363b8865363705310321053b76052a6b065b0b370317031b7607276b0b3a0a370)) = box30328_29_gram247_run0 := by decide +kernel

private theorem box30328_29_gram247_run : box30328_29_gram245_right.bind (run row30328Orientation.signs 19 0x63b892a6865363b8865363705310321053b76052a6b065b0b370317031b7607276b0b3a0a370) = box30328_29_gram247_run0 :=
  box30328_29_gram247_run0_eq

private def box30328_29_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram247_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram247_left : Option (Grid 12) := box30328_29_gram247_leftRows.map Grid.ofRows
private theorem box30328_29_gram247_left_eq : splitChild? row30328Orientation.signs box30328_29_gram247_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram247_left := by decide +kernel

private def box30328_29_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram247_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram247_right : Option (Grid 12) := box30328_29_gram247_rightRows.map Grid.ofRows
private theorem box30328_29_gram247_right_eq : splitChild? row30328Orientation.signs box30328_29_gram247_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram247_right := by decide +kernel

private def box30328_29_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram247_left.bind (run row30328Orientation.signs 32 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a686538253a6726572637260726052b071a6b076b065b071b072a0b3705310321063b882b68653a0726072b07171b0b2a072a0a270b170317053b772b571a5ba75))).map Grid.toRows)
private def box30328_29_gram248_run0 : Option (Grid 12) := box30328_29_gram248_run0Rows.map Grid.ofRows
private theorem box30328_29_gram248_run0_eq : (box30328_29_gram247_left.bind (run row30328Orientation.signs 32 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a686538253a6726572637260726052b071a6b076b065b071b072a0b3705310321063b882b68653a0726072b07171b0b2a072a0a270b170317053b772b571a5ba75)) = box30328_29_gram248_run0 := by decide +kernel

private def box30328_29_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram248_run0.bind (run row30328Orientation.signs 32 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a6))).map Grid.toRows)
private def box30328_29_gram248_run32 : Option (Grid 12) := box30328_29_gram248_run32Rows.map Grid.ofRows
private theorem box30328_29_gram248_run32_eq : (box30328_29_gram248_run0.bind (run row30328Orientation.signs 32 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a6)) = box30328_29_gram248_run32 := by decide +kernel

private theorem box30328_29_gram248_run : box30328_29_gram247_left.bind (run row30328Orientation.signs 64 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a686538253a6726572637260726052b071a6b076b065b071b072a0b3705310321063b882b68653a0726072b07171b0b2a072a0a270b170317053b772b571a5ba75) = box30328_29_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a686538253a6726572637260726052b071a6b076b065b071b072a0b3705310321063b882b68653a0726072b07171b0b2a072a0a270b170317053b772b571a5ba75 box30328_29_gram248_run0_eq (box30328_29_gram248_run32_eq)

def box30328_29_gram248 : Tree 12 := .close 64 0x76a9976161a99184987291726172873287b0a6b076b097a072a0813082b692a68653825390a26372a072607280526052a6b076b065b0a1b063b853b782b692a686538253a6726572637260726052b071a6b076b065b071b072a0b3705310321063b882b68653a0726072b07171b0b2a072a0a270b170317053b772b571a5ba75
private theorem box30328_29_gram248_checked : box30328_29_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram248_run (by decide +kernel)

private def box30328_29_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram247_right.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a08130321082b680b692a6b275865390a2a67265726372a07260726052b071a6b076b065b071b072a0a270b170317053b7a0b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_29_gram249_run0 : Option (Grid 12) := box30328_29_gram249_run0Rows.map Grid.ofRows
private theorem box30328_29_gram249_run0_eq : (box30328_29_gram247_right.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a08130321082b680b692a6b275865390a2a67265726372a07260726052b071a6b076b065b071b072a0a270b170317053b7a0b7b0a772b571a5ba75)) = box30328_29_gram249_run0 := by decide +kernel

private def box30328_29_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram249_run0.bind (run row30328Orientation.signs 5 0x918498729172873287b0))).map Grid.toRows)
private def box30328_29_gram249_run32 : Option (Grid 12) := box30328_29_gram249_run32Rows.map Grid.ofRows
private theorem box30328_29_gram249_run32_eq : (box30328_29_gram249_run0.bind (run row30328Orientation.signs 5 0x918498729172873287b0)) = box30328_29_gram249_run32 := by decide +kernel

private theorem box30328_29_gram249_run : box30328_29_gram247_right.bind (run row30328Orientation.signs 37 0x918498729172873287b071b097a072a08130321082b680b692a6b275865390a2a67265726372a07260726052b071a6b076b065b071b072a0a270b170317053b7a0b7b0a772b571a5ba75) = box30328_29_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x918498729172873287b071b097a072a08130321082b680b692a6b275865390a2a67265726372a07260726052b071a6b076b065b071b072a0a270b170317053b7a0b7b0a772b571a5ba75 box30328_29_gram249_run0_eq (box30328_29_gram249_run32_eq)

def box30328_29_gram249 : Tree 12 := .close 37 0x918498729172873287b071b097a072a08130321082b680b692a6b275865390a2a67265726372a07260726052b071a6b076b065b071b072a0a270b170317053b7a0b7b0a772b571a5ba75
private theorem box30328_29_gram249_checked : box30328_29_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram249_run (by decide +kernel)

def box30328_29_gram247 : Tree 12 := .split 19 0x63b892a6865363b8865363705310321053b76052a6b065b0b370317031b7607276b0b3a0a370 5 7 (-199344004237883) box30328_29_gram248 box30328_29_gram249
private theorem box30328_29_gram247_checked : box30328_29_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram247_run box30328_29_gram247_left_eq box30328_29_gram247_right_eq box30328_29_gram248_checked box30328_29_gram249_checked

def box30328_29_gram245 : Tree 12 := .split 26 0x637232a0a37232a0a37232a0a37232a0a37232a0a372b07172a032a071b0a672a0726072b07172a0ba70a370a270b052a0512150 0 7 (63077555366089) box30328_29_gram246 box30328_29_gram247
private theorem box30328_29_gram245_checked : box30328_29_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram245_run box30328_29_gram245_left_eq box30328_29_gram245_right_eq box30328_29_gram246_checked box30328_29_gram247_checked

def box30328_29_gram239 : Tree 12 := .split 15 0x72b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (130578416770589) box30328_29_gram240 box30328_29_gram245
private theorem box30328_29_gram239_checked : box30328_29_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram239_run box30328_29_gram239_left_eq box30328_29_gram239_right_eq box30328_29_gram240_checked box30328_29_gram245_checked

private def box30328_29_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram238_right.bind (run row30328Orientation.signs 21 0x21707250715050b772b570b5b052b271b071b17071a5a172b052b27171207210b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram250_run0 : Option (Grid 12) := box30328_29_gram250_run0Rows.map Grid.ofRows
private theorem box30328_29_gram250_run0_eq : (box30328_29_gram238_right.bind (run row30328Orientation.signs 21 0x21707250715050b772b570b5b052b271b071b17071a5a172b052b27171207210b0a772b5b2a571a5ba75)) = box30328_29_gram250_run0 := by decide +kernel

private theorem box30328_29_gram250_run : box30328_29_gram238_right.bind (run row30328Orientation.signs 21 0x21707250715050b772b570b5b052b271b071b17071a5a172b052b27171207210b0a772b5b2a571a5ba75) = box30328_29_gram250_run0 :=
  box30328_29_gram250_run0_eq

def box30328_29_gram250 : Tree 12 := .close 21 0x21707250715050b772b570b5b052b271b071b17071a5a172b052b27171207210b0a772b5b2a571a5ba75
private theorem box30328_29_gram250_checked : box30328_29_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram250_run (by decide +kernel)

def box30328_29_gram238 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram239 box30328_29_gram250
private theorem box30328_29_gram238_checked : box30328_29_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram238_run box30328_29_gram238_left_eq box30328_29_gram238_right_eq box30328_29_gram239_checked box30328_29_gram250_checked

def box30328_29_gram236 : Tree 12 := .split 2 0xa0512150 0 7 (51827411798673) box30328_29_gram237 box30328_29_gram238
theorem box30328_29_gram236_checked : box30328_29_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram236_run box30328_29_gram236_left_eq box30328_29_gram236_right_eq box30328_29_gram237_checked box30328_29_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
