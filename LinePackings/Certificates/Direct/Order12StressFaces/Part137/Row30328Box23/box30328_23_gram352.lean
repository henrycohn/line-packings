module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram352_run : box30328_23_gram351_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram351_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram351_left

private def box30328_23_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_left 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram352_left : Option (Grid 12) := box30328_23_gram352_leftRows.map Grid.ofRows
private theorem box30328_23_gram352_left_eq : splitChild? row30328Orientation.signs box30328_23_gram351_left 0 0 5 7 (-145926923221783) false = box30328_23_gram352_left := by decide +kernel

private def box30328_23_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_left 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram352_right : Option (Grid 12) := box30328_23_gram352_rightRows.map Grid.ofRows
private theorem box30328_23_gram352_right_eq : splitChild? row30328Orientation.signs box30328_23_gram351_left 0 0 5 7 (-145926923221783) true = box30328_23_gram352_right := by decide +kernel

private def box30328_23_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram352_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram353_run0 : Option (Grid 12) := box30328_23_gram353_run0Rows.map Grid.ofRows
private theorem box30328_23_gram353_run0_eq : (box30328_23_gram352_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_23_gram353_run0 := by decide +kernel

private theorem box30328_23_gram353_run : box30328_23_gram352_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_23_gram353_run0 :=
  box30328_23_gram353_run0_eq

private def box30328_23_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram353_run0 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram353_left : Option (Grid 12) := box30328_23_gram353_leftRows.map Grid.ofRows
private theorem box30328_23_gram353_left_eq : splitChild? row30328Orientation.signs box30328_23_gram353_run0 0 0 0 5 (196834908364254) false = box30328_23_gram353_left := by decide +kernel

private def box30328_23_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram353_run0 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram353_right : Option (Grid 12) := box30328_23_gram353_rightRows.map Grid.ofRows
private theorem box30328_23_gram353_right_eq : splitChild? row30328Orientation.signs box30328_23_gram353_run0 0 0 0 5 (196834908364254) true = box30328_23_gram353_right := by decide +kernel

private def box30328_23_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram353_left.bind (run row30328Orientation.signs 23 0xa271a1b071b0a072b052b271b07171b0b1702170721072b571a5a172b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_23_gram354_run0 : Option (Grid 12) := box30328_23_gram354_run0Rows.map Grid.ofRows
private theorem box30328_23_gram354_run0_eq : (box30328_23_gram353_left.bind (run row30328Orientation.signs 23 0xa271a1b071b0a072b052b271b07171b0b1702170721072b571a5a172b052b2717120721072b571a5a152b2512150)) = box30328_23_gram354_run0 := by decide +kernel

private theorem box30328_23_gram354_run : box30328_23_gram353_left.bind (run row30328Orientation.signs 23 0xa271a1b071b0a072b052b271b07171b0b1702170721072b571a5a172b052b2717120721072b571a5a152b2512150) = box30328_23_gram354_run0 :=
  box30328_23_gram354_run0_eq

def box30328_23_gram354 : Tree 12 := .close 23 0xa271a1b071b0a072b052b271b07171b0b1702170721072b571a5a172b052b2717120721072b571a5a152b2512150
private theorem box30328_23_gram354_checked : box30328_23_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram353_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram354_run (by decide +kernel)

private def box30328_23_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram353_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5a1527152b052b2512150))).map Grid.toRows)
private def box30328_23_gram355_run0 : Option (Grid 12) := box30328_23_gram355_run0Rows.map Grid.ofRows
private theorem box30328_23_gram355_run0_eq : (box30328_23_gram353_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5a1527152b052b2512150)) = box30328_23_gram355_run0 := by decide +kernel

private def box30328_23_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram355_run0.bind (run row30328Orientation.signs 18 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0))).map Grid.toRows)
private def box30328_23_gram355_run32 : Option (Grid 12) := box30328_23_gram355_run32Rows.map Grid.ofRows
private theorem box30328_23_gram355_run32_eq : (box30328_23_gram355_run0.bind (run row30328Orientation.signs 18 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0)) = box30328_23_gram355_run32 := by decide +kernel

private theorem box30328_23_gram355_run : box30328_23_gram353_right.bind (run row30328Orientation.signs 50 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5a1527152b052b2512150) = box30328_23_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5a1527152b052b2512150 box30328_23_gram355_run0_eq (box30328_23_gram355_run32_eq)

def box30328_23_gram355 : Tree 12 := .close 50 0x61a9a672a1729172617271b097a072a0a67090a26072b052b271a051a1b071b061b072a0a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5a1527152b052b2512150
private theorem box30328_23_gram355_checked : box30328_23_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram355_run (by decide +kernel)

def box30328_23_gram353 : Tree 12 := .split 3 0x72b5b2a5ba75 0 5 (196834908364254) box30328_23_gram354 box30328_23_gram355
private theorem box30328_23_gram353_checked : box30328_23_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram353_run box30328_23_gram353_left_eq box30328_23_gram353_right_eq box30328_23_gram354_checked box30328_23_gram355_checked

private def box30328_23_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram352_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75))).map Grid.toRows)
private def box30328_23_gram356_run0 : Option (Grid 12) := box30328_23_gram356_run0Rows.map Grid.ofRows
private theorem box30328_23_gram356_run0_eq : (box30328_23_gram352_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75)) = box30328_23_gram356_run0 := by decide +kernel

private theorem box30328_23_gram356_run : box30328_23_gram352_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75) = box30328_23_gram356_run0 :=
  box30328_23_gram356_run0_eq

private def box30328_23_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram356_run0 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram356_left : Option (Grid 12) := box30328_23_gram356_leftRows.map Grid.ofRows
private theorem box30328_23_gram356_left_eq : splitChild? row30328Orientation.signs box30328_23_gram356_run0 0 0 0 5 (196834908364254) false = box30328_23_gram356_left := by decide +kernel

private def box30328_23_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram356_run0 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram356_right : Option (Grid 12) := box30328_23_gram356_rightRows.map Grid.ofRows
private theorem box30328_23_gram356_right_eq : splitChild? row30328Orientation.signs box30328_23_gram356_run0 0 0 0 5 (196834908364254) true = box30328_23_gram356_right := by decide +kernel

private def box30328_23_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram356_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_23_gram357_run0 : Option (Grid 12) := box30328_23_gram357_run0Rows.map Grid.ofRows
private theorem box30328_23_gram357_run0_eq : (box30328_23_gram356_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_23_gram357_run0 := by decide +kernel

private theorem box30328_23_gram357_run : box30328_23_gram356_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_23_gram357_run0 :=
  box30328_23_gram357_run0_eq

def box30328_23_gram357 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_23_gram357_checked : box30328_23_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram356_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram357_run (by decide +kernel)

private def box30328_23_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram356_right.bind (run row30328Orientation.signs 15 0x502121707250715072b571a5a175b2717251712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_23_gram358_run0 : Option (Grid 12) := box30328_23_gram358_run0Rows.map Grid.ofRows
private theorem box30328_23_gram358_run0_eq : (box30328_23_gram356_right.bind (run row30328Orientation.signs 15 0x502121707250715072b571a5a175b2717251712072b571a5a152b2512150)) = box30328_23_gram358_run0 := by decide +kernel

private theorem box30328_23_gram358_run : box30328_23_gram356_right.bind (run row30328Orientation.signs 15 0x502121707250715072b571a5a175b2717251712072b571a5a152b2512150) = box30328_23_gram358_run0 :=
  box30328_23_gram358_run0_eq

def box30328_23_gram358 : Tree 12 := .close 15 0x502121707250715072b571a5a175b2717251712072b571a5a152b2512150
private theorem box30328_23_gram358_checked : box30328_23_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram356_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram358_run (by decide +kernel)

def box30328_23_gram356 : Tree 12 := .split 6 0x712072b5b2a6a6b771a5ba75 0 5 (196834908364254) box30328_23_gram357 box30328_23_gram358
private theorem box30328_23_gram356_checked : box30328_23_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram356_run box30328_23_gram356_left_eq box30328_23_gram356_right_eq box30328_23_gram357_checked box30328_23_gram358_checked

def box30328_23_gram352 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram353 box30328_23_gram356
theorem box30328_23_gram352_checked : box30328_23_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram351_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram352_run box30328_23_gram352_left_eq box30328_23_gram352_right_eq box30328_23_gram353_checked box30328_23_gram356_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
