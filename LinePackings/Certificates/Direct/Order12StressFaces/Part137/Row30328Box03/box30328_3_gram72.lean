module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_3_gram72_run : box30328_3_gram71_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram71_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram71_left

private def box30328_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_left 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram72_left : Option (Grid 12) := box30328_3_gram72_leftRows.map Grid.ofRows
private theorem box30328_3_gram72_left_eq : splitChild? row30328Orientation.signs box30328_3_gram71_left 0 0 5 7 (-158661617238822) false = box30328_3_gram72_left := by decide +kernel

private def box30328_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_left 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram72_right : Option (Grid 12) := box30328_3_gram72_rightRows.map Grid.ofRows
private theorem box30328_3_gram72_right_eq : splitChild? row30328Orientation.signs box30328_3_gram71_left 0 0 5 7 (-158661617238822) true = box30328_3_gram72_right := by decide +kernel

private def box30328_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram72_left.bind (run row30328Orientation.signs 32 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5b0a590a2b052b271a05172a0ba70a6702170a12092a671a5a672a0726072b052a05172b5a1b5b2a572a0ba706120b0a5a072b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram73_run0 : Option (Grid 12) := box30328_3_gram73_run0Rows.map Grid.ofRows
private theorem box30328_3_gram73_run0_eq : (box30328_3_gram72_left.bind (run row30328Orientation.signs 32 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5b0a590a2b052b271a05172a0ba70a6702170a12092a671a5a672a0726072b052a05172b5a1b5b2a572a0ba706120b0a5a072b052a051712072b5a1b5b2a5ba75)) = box30328_3_gram73_run0 := by decide +kernel

private def box30328_3_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram73_run0.bind (run row30328Orientation.signs 29 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5))).map Grid.toRows)
private def box30328_3_gram73_run32 : Option (Grid 12) := box30328_3_gram73_run32Rows.map Grid.ofRows
private theorem box30328_3_gram73_run32_eq : (box30328_3_gram73_run0.bind (run row30328Orientation.signs 29 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5)) = box30328_3_gram73_run32 := by decide +kernel

private theorem box30328_3_gram73_run : box30328_3_gram72_left.bind (run row30328Orientation.signs 61 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5b0a590a2b052b271a05172a0ba70a6702170a12092a671a5a672a0726072b052a05172b5a1b5b2a572a0ba706120b0a5a072b052a051712072b5a1b5b2a5ba75) = box30328_3_gram73_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5b0a590a2b052b271a05172a0ba70a6702170a12092a671a5a672a0726072b052a05172b5a1b5b2a572a0ba706120b0a5a072b052a051712072b5a1b5b2a5ba75 box30328_3_gram73_run0_eq (box30328_3_gram73_run32_eq)

def box30328_3_gram73 : Tree 12 := .close 61 0x976176b071b097a061a990a79176907697a2b0a290a2a672a17291726172a0726072b07171b061b097a072a0ba70a2702170712092a672b571a5b0a590a2b052b271a05172a0ba70a6702170a12092a671a5a672a0726072b052a05172b5a1b5b2a572a0ba706120b0a5a072b052a051712072b5a1b5b2a5ba75
private theorem box30328_3_gram73_checked : box30328_3_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram73_run (by decide +kernel)

private def box30328_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram72_right.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_3_gram74_run0 : Option (Grid 12) := box30328_3_gram74_run0Rows.map Grid.ofRows
private theorem box30328_3_gram74_run0_eq : (box30328_3_gram72_right.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a072a05172b5a1b5b2a572a5ba75)) = box30328_3_gram74_run0 := by decide +kernel

private theorem box30328_3_gram74_run : box30328_3_gram72_right.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a072a05172b5a1b5b2a572a5ba75) = box30328_3_gram74_run0 :=
  box30328_3_gram74_run0_eq

private def box30328_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram74_run0 0 0 0 5 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram74_left : Option (Grid 12) := box30328_3_gram74_leftRows.map Grid.ofRows
private theorem box30328_3_gram74_left_eq : splitChild? row30328Orientation.signs box30328_3_gram74_run0 0 0 0 5 (133535555458154) false = box30328_3_gram74_left := by decide +kernel

private def box30328_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram74_run0 0 0 0 5 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram74_right : Option (Grid 12) := box30328_3_gram74_rightRows.map Grid.ofRows
private theorem box30328_3_gram74_right_eq : splitChild? row30328Orientation.signs box30328_3_gram74_run0 0 0 0 5 (133535555458154) true = box30328_3_gram74_right := by decide +kernel

private def box30328_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram74_left.bind (run row30328Orientation.signs 8 0x50b770b5b075b052b210b0a7b052a051))).map Grid.toRows)
private def box30328_3_gram75_run0 : Option (Grid 12) := box30328_3_gram75_run0Rows.map Grid.ofRows
private theorem box30328_3_gram75_run0_eq : (box30328_3_gram74_left.bind (run row30328Orientation.signs 8 0x50b770b5b075b052b210b0a7b052a051)) = box30328_3_gram75_run0 := by decide +kernel

private theorem box30328_3_gram75_run : box30328_3_gram74_left.bind (run row30328Orientation.signs 8 0x50b770b5b075b052b210b0a7b052a051) = box30328_3_gram75_run0 :=
  box30328_3_gram75_run0_eq

def box30328_3_gram75 : Tree 12 := .close 8 0x50b770b5b075b052b210b0a7b052a051
private theorem box30328_3_gram75_checked : box30328_3_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram75_run (by decide +kernel)

private def box30328_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram74_right.bind (run row30328Orientation.signs 21 0x2170725071507520721072b571a5a120b210a0b7b0a7a072a05172a0712072b5a152b052b251a0512150))).map Grid.toRows)
private def box30328_3_gram76_run0 : Option (Grid 12) := box30328_3_gram76_run0Rows.map Grid.ofRows
private theorem box30328_3_gram76_run0_eq : (box30328_3_gram74_right.bind (run row30328Orientation.signs 21 0x2170725071507520721072b571a5a120b210a0b7b0a7a072a05172a0712072b5a152b052b251a0512150)) = box30328_3_gram76_run0 := by decide +kernel

private theorem box30328_3_gram76_run : box30328_3_gram74_right.bind (run row30328Orientation.signs 21 0x2170725071507520721072b571a5a120b210a0b7b0a7a072a05172a0712072b5a152b052b251a0512150) = box30328_3_gram76_run0 :=
  box30328_3_gram76_run0_eq

def box30328_3_gram76 : Tree 12 := .close 21 0x2170725071507520721072b571a5a120b210a0b7b0a7a072a05172a0712072b5a152b052b251a0512150
private theorem box30328_3_gram76_checked : box30328_3_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram76_run (by decide +kernel)

def box30328_3_gram74 : Tree 12 := .split 13 0xa07272a0a07272a0a07272a0a072a05172b5a1b5b2a572a5ba75 0 5 (133535555458154) box30328_3_gram75 box30328_3_gram76
private theorem box30328_3_gram74_checked : box30328_3_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram74_run box30328_3_gram74_left_eq box30328_3_gram74_right_eq box30328_3_gram75_checked box30328_3_gram76_checked

def box30328_3_gram72 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram73 box30328_3_gram74
theorem box30328_3_gram72_checked : box30328_3_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram72_run box30328_3_gram72_left_eq box30328_3_gram72_right_eq box30328_3_gram73_checked box30328_3_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
