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
private theorem box30328_22_gram332_run : box30328_22_gram331_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram331_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram331_left

private def box30328_22_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_left 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram332_left : Option (Grid 12) := box30328_22_gram332_leftRows.map Grid.ofRows
private theorem box30328_22_gram332_left_eq : splitChild? row30328Orientation.signs box30328_22_gram331_left 0 0 5 7 (-145365376474197) false = box30328_22_gram332_left := by decide +kernel

private def box30328_22_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_left 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram332_right : Option (Grid 12) := box30328_22_gram332_rightRows.map Grid.ofRows
private theorem box30328_22_gram332_right_eq : splitChild? row30328Orientation.signs box30328_22_gram331_left 0 0 5 7 (-145365376474197) true = box30328_22_gram332_right := by decide +kernel

private def box30328_22_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram332_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram333_run0 : Option (Grid 12) := box30328_22_gram333_run0Rows.map Grid.ofRows
private theorem box30328_22_gram333_run0_eq : (box30328_22_gram332_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75)) = box30328_22_gram333_run0 := by decide +kernel

private theorem box30328_22_gram333_run : box30328_22_gram332_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75) = box30328_22_gram333_run0 :=
  box30328_22_gram333_run0_eq

private def box30328_22_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram333_run0 0 0 0 5 (196627619464293) false).map Grid.toRows)
private def box30328_22_gram333_left : Option (Grid 12) := box30328_22_gram333_leftRows.map Grid.ofRows
private theorem box30328_22_gram333_left_eq : splitChild? row30328Orientation.signs box30328_22_gram333_run0 0 0 0 5 (196627619464293) false = box30328_22_gram333_left := by decide +kernel

private def box30328_22_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram333_run0 0 0 0 5 (196627619464293) true).map Grid.toRows)
private def box30328_22_gram333_right : Option (Grid 12) := box30328_22_gram333_rightRows.map Grid.ofRows
private theorem box30328_22_gram333_right_eq : splitChild? row30328Orientation.signs box30328_22_gram333_run0 0 0 0 5 (196627619464293) true = box30328_22_gram333_right := by decide +kernel

private def box30328_22_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram333_left.bind (run row30328Orientation.signs 28 0xba50ba10a0b7b052b271b071a051ba21502171b0b1702170721072b571a5a175a172b052b271b0717120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_22_gram334_run0 : Option (Grid 12) := box30328_22_gram334_run0Rows.map Grid.ofRows
private theorem box30328_22_gram334_run0_eq : (box30328_22_gram333_left.bind (run row30328Orientation.signs 28 0xba50ba10a0b7b052b271b071a051ba21502171b0b1702170721072b571a5a175a172b052b271b0717120721072b571a5b0a5a152b2512150)) = box30328_22_gram334_run0 := by decide +kernel

private theorem box30328_22_gram334_run : box30328_22_gram333_left.bind (run row30328Orientation.signs 28 0xba50ba10a0b7b052b271b071a051ba21502171b0b1702170721072b571a5a175a172b052b271b0717120721072b571a5b0a5a152b2512150) = box30328_22_gram334_run0 :=
  box30328_22_gram334_run0_eq

def box30328_22_gram334 : Tree 12 := .close 28 0xba50ba10a0b7b052b271b071a051ba21502171b0b1702170721072b571a5a175a172b052b271b0717120721072b571a5b0a5a152b2512150
private theorem box30328_22_gram334_checked : box30328_22_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram333_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram334_run (by decide +kernel)

private def box30328_22_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram333_right.bind (run row30328Orientation.signs 32 0x726172a061a9a17291726172a051a1b071b072a0a67097a692a6a2b5a672a0726072b052b271b071a051ba21a1b021707120721072b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_22_gram335_run0 : Option (Grid 12) := box30328_22_gram335_run0Rows.map Grid.ofRows
private theorem box30328_22_gram335_run0_eq : (box30328_22_gram333_right.bind (run row30328Orientation.signs 32 0x726172a061a9a17291726172a051a1b071b072a0a67097a692a6a2b5a672a0726072b052b271b071a051ba21a1b021707120721072b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_22_gram335_run0 := by decide +kernel

private def box30328_22_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram335_run0.bind (run row30328Orientation.signs 11 0x726172a061a9a17291726172a051a1b071b072a0a670))).map Grid.toRows)
private def box30328_22_gram335_run32 : Option (Grid 12) := box30328_22_gram335_run32Rows.map Grid.ofRows
private theorem box30328_22_gram335_run32_eq : (box30328_22_gram335_run0.bind (run row30328Orientation.signs 11 0x726172a061a9a17291726172a051a1b071b072a0a670)) = box30328_22_gram335_run32 := by decide +kernel

private theorem box30328_22_gram335_run : box30328_22_gram333_right.bind (run row30328Orientation.signs 43 0x726172a061a9a17291726172a051a1b071b072a0a67097a692a6a2b5a672a0726072b052b271b071a051ba21a1b021707120721072b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_22_gram335_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x726172a061a9a17291726172a051a1b071b072a0a67097a692a6a2b5a672a0726072b052b271b071a051ba21a1b021707120721072b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_22_gram335_run0_eq (box30328_22_gram335_run32_eq)

def box30328_22_gram335 : Tree 12 := .close 43 0x726172a061a9a17291726172a051a1b071b072a0a67097a692a6a2b5a672a0726072b052b271b071a051ba21a1b021707120721072b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_22_gram335_checked : box30328_22_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram333_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram335_run (by decide +kernel)

def box30328_22_gram333 : Tree 12 := .split 4 0x712072b5b2a5ba75 0 5 (196627619464293) box30328_22_gram334 box30328_22_gram335
private theorem box30328_22_gram333_checked : box30328_22_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram332_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram333_run box30328_22_gram333_left_eq box30328_22_gram333_right_eq box30328_22_gram334_checked box30328_22_gram335_checked

private def box30328_22_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram332_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75))).map Grid.toRows)
private def box30328_22_gram336_run0 : Option (Grid 12) := box30328_22_gram336_run0Rows.map Grid.ofRows
private theorem box30328_22_gram336_run0_eq : (box30328_22_gram332_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75)) = box30328_22_gram336_run0 := by decide +kernel

private theorem box30328_22_gram336_run : box30328_22_gram332_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75) = box30328_22_gram336_run0 :=
  box30328_22_gram336_run0_eq

private def box30328_22_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram336_run0 0 0 0 5 (196627619464293) false).map Grid.toRows)
private def box30328_22_gram336_left : Option (Grid 12) := box30328_22_gram336_leftRows.map Grid.ofRows
private theorem box30328_22_gram336_left_eq : splitChild? row30328Orientation.signs box30328_22_gram336_run0 0 0 0 5 (196627619464293) false = box30328_22_gram336_left := by decide +kernel

private def box30328_22_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram336_run0 0 0 0 5 (196627619464293) true).map Grid.toRows)
private def box30328_22_gram336_right : Option (Grid 12) := box30328_22_gram336_rightRows.map Grid.ofRows
private theorem box30328_22_gram336_right_eq : splitChild? row30328Orientation.signs box30328_22_gram336_run0 0 0 0 5 (196627619464293) true = box30328_22_gram336_right := by decide +kernel

private def box30328_22_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram336_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_22_gram337_run0 : Option (Grid 12) := box30328_22_gram337_run0Rows.map Grid.ofRows
private theorem box30328_22_gram337_run0_eq : (box30328_22_gram336_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_22_gram337_run0 := by decide +kernel

private theorem box30328_22_gram337_run : box30328_22_gram336_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_22_gram337_run0 :=
  box30328_22_gram337_run0_eq

def box30328_22_gram337 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_22_gram337_checked : box30328_22_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram337_run (by decide +kernel)

private def box30328_22_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram336_right.bind (run row30328Orientation.signs 14 0x50212170725072b571a5a175b2717251712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_22_gram338_run0 : Option (Grid 12) := box30328_22_gram338_run0Rows.map Grid.ofRows
private theorem box30328_22_gram338_run0_eq : (box30328_22_gram336_right.bind (run row30328Orientation.signs 14 0x50212170725072b571a5a175b2717251712072b571a5a152b2512150)) = box30328_22_gram338_run0 := by decide +kernel

private theorem box30328_22_gram338_run : box30328_22_gram336_right.bind (run row30328Orientation.signs 14 0x50212170725072b571a5a175b2717251712072b571a5a152b2512150) = box30328_22_gram338_run0 :=
  box30328_22_gram338_run0_eq

def box30328_22_gram338 : Tree 12 := .close 14 0x50212170725072b571a5a175b2717251712072b571a5a152b2512150
private theorem box30328_22_gram338_checked : box30328_22_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram336_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram338_run (by decide +kernel)

def box30328_22_gram336 : Tree 12 := .split 6 0x712072b5b2a6a6b771a5ba75 0 5 (196627619464293) box30328_22_gram337 box30328_22_gram338
private theorem box30328_22_gram336_checked : box30328_22_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram332_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram336_run box30328_22_gram336_left_eq box30328_22_gram336_right_eq box30328_22_gram337_checked box30328_22_gram338_checked

def box30328_22_gram332 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram333 box30328_22_gram336
theorem box30328_22_gram332_checked : box30328_22_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram332_run box30328_22_gram332_left_eq box30328_22_gram332_right_eq box30328_22_gram333_checked box30328_22_gram336_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
