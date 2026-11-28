module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_21_gram308_run : box30328_21_gram307_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram307_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram307_left

private def box30328_21_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_left 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram308_left : Option (Grid 12) := box30328_21_gram308_leftRows.map Grid.ofRows
private theorem box30328_21_gram308_left_eq : splitChild? row30328Orientation.signs box30328_21_gram307_left 0 0 5 7 (-144809477712410) false = box30328_21_gram308_left := by decide +kernel

private def box30328_21_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_left 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram308_right : Option (Grid 12) := box30328_21_gram308_rightRows.map Grid.ofRows
private theorem box30328_21_gram308_right_eq : splitChild? row30328Orientation.signs box30328_21_gram307_left 0 0 5 7 (-144809477712410) true = box30328_21_gram308_right := by decide +kernel

private def box30328_21_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram308_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram309_run0 : Option (Grid 12) := box30328_21_gram309_run0Rows.map Grid.ofRows
private theorem box30328_21_gram309_run0_eq : (box30328_21_gram308_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75)) = box30328_21_gram309_run0 := by decide +kernel

private theorem box30328_21_gram309_run : box30328_21_gram308_left.bind (run row30328Orientation.signs 4 0x712072b5b2a5ba75) = box30328_21_gram309_run0 :=
  box30328_21_gram309_run0_eq

private def box30328_21_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram309_run0 0 0 0 5 (196420360869623) false).map Grid.toRows)
private def box30328_21_gram309_left : Option (Grid 12) := box30328_21_gram309_leftRows.map Grid.ofRows
private theorem box30328_21_gram309_left_eq : splitChild? row30328Orientation.signs box30328_21_gram309_run0 0 0 0 5 (196420360869623) false = box30328_21_gram309_left := by decide +kernel

private def box30328_21_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram309_run0 0 0 0 5 (196420360869623) true).map Grid.toRows)
private def box30328_21_gram309_right : Option (Grid 12) := box30328_21_gram309_rightRows.map Grid.ofRows
private theorem box30328_21_gram309_right_eq : splitChild? row30328Orientation.signs box30328_21_gram309_run0 0 0 0 5 (196420360869623) true = box30328_21_gram309_right := by decide +kernel

private def box30328_21_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram309_left.bind (run row30328Orientation.signs 20 0x10a5a07272b1502171b0b17021707210a2b572b571a5b275a172b052b2717120721071a5a1522150))).map Grid.toRows)
private def box30328_21_gram310_run0 : Option (Grid 12) := box30328_21_gram310_run0Rows.map Grid.ofRows
private theorem box30328_21_gram310_run0_eq : (box30328_21_gram309_left.bind (run row30328Orientation.signs 20 0x10a5a07272b1502171b0b17021707210a2b572b571a5b275a172b052b2717120721071a5a1522150)) = box30328_21_gram310_run0 := by decide +kernel

private theorem box30328_21_gram310_run : box30328_21_gram309_left.bind (run row30328Orientation.signs 20 0x10a5a07272b1502171b0b17021707210a2b572b571a5b275a172b052b2717120721071a5a1522150) = box30328_21_gram310_run0 :=
  box30328_21_gram310_run0_eq

def box30328_21_gram310 : Tree 12 := .close 20 0x10a5a07272b1502171b0b17021707210a2b572b571a5b275a172b052b2717120721071a5a1522150
private theorem box30328_21_gram310_checked : box30328_21_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram310_run (by decide +kernel)

private def box30328_21_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram309_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_21_gram311_run0 : Option (Grid 12) := box30328_21_gram311_run0Rows.map Grid.ofRows
private theorem box30328_21_gram311_run0_eq : (box30328_21_gram309_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150)) = box30328_21_gram311_run0 := by decide +kernel

private def box30328_21_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram311_run0.bind (run row30328Orientation.signs 6 0x61a9a672a1729172617271b0))).map Grid.toRows)
private def box30328_21_gram311_run32 : Option (Grid 12) := box30328_21_gram311_run32Rows.map Grid.ofRows
private theorem box30328_21_gram311_run32_eq : (box30328_21_gram311_run0.bind (run row30328Orientation.signs 6 0x61a9a672a1729172617271b0)) = box30328_21_gram311_run32 := by decide +kernel

private theorem box30328_21_gram311_run : box30328_21_gram309_right.bind (run row30328Orientation.signs 38 0x61a9a672a1729172617271b072a0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150) = box30328_21_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x61a9a672a1729172617271b072a0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150 box30328_21_gram311_run0_eq (box30328_21_gram311_run32_eq)

def box30328_21_gram311 : Tree 12 := .close 38 0x61a9a672a1729172617271b072a0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150
private theorem box30328_21_gram311_checked : box30328_21_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram311_run (by decide +kernel)

def box30328_21_gram309 : Tree 12 := .split 4 0x712072b5b2a5ba75 0 5 (196420360869623) box30328_21_gram310 box30328_21_gram311
private theorem box30328_21_gram309_checked : box30328_21_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram309_run box30328_21_gram309_left_eq box30328_21_gram309_right_eq box30328_21_gram310_checked box30328_21_gram311_checked

private def box30328_21_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram308_right.bind (run row30328Orientation.signs 7 0x72a672b571a5a152b251a6b7ba75))).map Grid.toRows)
private def box30328_21_gram312_run0 : Option (Grid 12) := box30328_21_gram312_run0Rows.map Grid.ofRows
private theorem box30328_21_gram312_run0_eq : (box30328_21_gram308_right.bind (run row30328Orientation.signs 7 0x72a672b571a5a152b251a6b7ba75)) = box30328_21_gram312_run0 := by decide +kernel

private theorem box30328_21_gram312_run : box30328_21_gram308_right.bind (run row30328Orientation.signs 7 0x72a672b571a5a152b251a6b7ba75) = box30328_21_gram312_run0 :=
  box30328_21_gram312_run0_eq

private def box30328_21_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram312_run0 0 0 0 5 (196420360869623) false).map Grid.toRows)
private def box30328_21_gram312_left : Option (Grid 12) := box30328_21_gram312_leftRows.map Grid.ofRows
private theorem box30328_21_gram312_left_eq : splitChild? row30328Orientation.signs box30328_21_gram312_run0 0 0 0 5 (196420360869623) false = box30328_21_gram312_left := by decide +kernel

private def box30328_21_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram312_run0 0 0 0 5 (196420360869623) true).map Grid.toRows)
private def box30328_21_gram312_right : Option (Grid 12) := box30328_21_gram312_rightRows.map Grid.ofRows
private theorem box30328_21_gram312_right_eq : splitChild? row30328Orientation.signs box30328_21_gram312_run0 0 0 0 5 (196420360869623) true = box30328_21_gram312_right := by decide +kernel

private def box30328_21_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram312_left.bind (run row30328Orientation.signs 5 0x21707250715021507120))).map Grid.toRows)
private def box30328_21_gram313_run0 : Option (Grid 12) := box30328_21_gram313_run0Rows.map Grid.ofRows
private theorem box30328_21_gram313_run0_eq : (box30328_21_gram312_left.bind (run row30328Orientation.signs 5 0x21707250715021507120)) = box30328_21_gram313_run0 := by decide +kernel

private theorem box30328_21_gram313_run : box30328_21_gram312_left.bind (run row30328Orientation.signs 5 0x21707250715021507120) = box30328_21_gram313_run0 :=
  box30328_21_gram313_run0_eq

def box30328_21_gram313 : Tree 12 := .close 5 0x21707250715021507120
private theorem box30328_21_gram313_checked : box30328_21_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram312_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram313_run (by decide +kernel)

private def box30328_21_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram312_right.bind (run row30328Orientation.signs 10 0x5021217072507150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_21_gram314_run0 : Option (Grid 12) := box30328_21_gram314_run0Rows.map Grid.ofRows
private theorem box30328_21_gram314_run0_eq : (box30328_21_gram312_right.bind (run row30328Orientation.signs 10 0x5021217072507150712072b571a5a152b2512150)) = box30328_21_gram314_run0 := by decide +kernel

private theorem box30328_21_gram314_run : box30328_21_gram312_right.bind (run row30328Orientation.signs 10 0x5021217072507150712072b571a5a152b2512150) = box30328_21_gram314_run0 :=
  box30328_21_gram314_run0_eq

def box30328_21_gram314 : Tree 12 := .close 10 0x5021217072507150712072b571a5a152b2512150
private theorem box30328_21_gram314_checked : box30328_21_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram312_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram314_run (by decide +kernel)

def box30328_21_gram312 : Tree 12 := .split 7 0x72a672b571a5a152b251a6b7ba75 0 5 (196420360869623) box30328_21_gram313 box30328_21_gram314
private theorem box30328_21_gram312_checked : box30328_21_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram308_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram312_run box30328_21_gram312_left_eq box30328_21_gram312_right_eq box30328_21_gram313_checked box30328_21_gram314_checked

def box30328_21_gram308 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram309 box30328_21_gram312
theorem box30328_21_gram308_checked : box30328_21_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram308_run box30328_21_gram308_left_eq box30328_21_gram308_right_eq box30328_21_gram309_checked box30328_21_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
