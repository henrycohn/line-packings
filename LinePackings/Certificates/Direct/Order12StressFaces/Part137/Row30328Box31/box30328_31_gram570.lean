module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram570_run : box30328_31_gram538_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram538_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram538_right

private def box30328_31_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram538_right 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram570_left : Option (Grid 12) := box30328_31_gram570_leftRows.map Grid.ofRows
private theorem box30328_31_gram570_left_eq : splitChild? row30328Orientation.signs box30328_31_gram538_right 0 0 0 7 (52835198318171) false = box30328_31_gram570_left := by decide +kernel

private def box30328_31_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram538_right 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram570_right : Option (Grid 12) := box30328_31_gram570_rightRows.map Grid.ofRows
private theorem box30328_31_gram570_right_eq : splitChild? row30328Orientation.signs box30328_31_gram538_right 0 0 0 7 (52835198318171) true = box30328_31_gram570_right := by decide +kernel

private theorem box30328_31_gram571_run : box30328_31_gram570_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram570_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram570_left

private def box30328_31_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram570_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram571_left : Option (Grid 12) := box30328_31_gram571_leftRows.map Grid.ofRows
private theorem box30328_31_gram571_left_eq : splitChild? row30328Orientation.signs box30328_31_gram570_left 0 0 5 7 (-190008291879914) false = box30328_31_gram571_left := by decide +kernel

private def box30328_31_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram570_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram571_right : Option (Grid 12) := box30328_31_gram571_rightRows.map Grid.ofRows
private theorem box30328_31_gram571_right_eq : splitChild? row30328Orientation.signs box30328_31_gram570_left 0 0 5 7 (-190008291879914) true = box30328_31_gram571_right := by decide +kernel

private def box30328_31_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram571_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram572_run0 : Option (Grid 12) := box30328_31_gram572_run0Rows.map Grid.ofRows
private theorem box30328_31_gram572_run0_eq : (box30328_31_gram571_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram572_run0 := by decide +kernel

private theorem box30328_31_gram572_run : box30328_31_gram571_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram572_run0 :=
  box30328_31_gram572_run0_eq

def box30328_31_gram572 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram572_checked : box30328_31_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram571_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram572_run (by decide +kernel)

private def box30328_31_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram571_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram573_run0 : Option (Grid 12) := box30328_31_gram573_run0Rows.map Grid.ofRows
private theorem box30328_31_gram573_run0_eq : (box30328_31_gram571_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram573_run0 := by decide +kernel

private theorem box30328_31_gram573_run : box30328_31_gram571_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram573_run0 :=
  box30328_31_gram573_run0_eq

private def box30328_31_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram573_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram573_left : Option (Grid 12) := box30328_31_gram573_leftRows.map Grid.ofRows
private theorem box30328_31_gram573_left_eq : splitChild? row30328Orientation.signs box30328_31_gram573_run0 0 0 0 5 (198494310554348) false = box30328_31_gram573_left := by decide +kernel

private def box30328_31_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram573_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram573_right : Option (Grid 12) := box30328_31_gram573_rightRows.map Grid.ofRows
private theorem box30328_31_gram573_right_eq : splitChild? row30328Orientation.signs box30328_31_gram573_run0 0 0 0 5 (198494310554348) true = box30328_31_gram573_right := by decide +kernel

private def box30328_31_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram573_left.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b271b071a051a1b071b072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a1727152b2a1725171502150))).map Grid.toRows)
private def box30328_31_gram574_run0 : Option (Grid 12) := box30328_31_gram574_run0Rows.map Grid.ofRows
private theorem box30328_31_gram574_run0_eq : (box30328_31_gram573_left.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b271b071a051a1b071b072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a1727152b2a1725171502150)) = box30328_31_gram574_run0 := by decide +kernel

private def box30328_31_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram574_run0.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072))).map Grid.toRows)
private def box30328_31_gram574_run32 : Option (Grid 12) := box30328_31_gram574_run32Rows.map Grid.ofRows
private theorem box30328_31_gram574_run32_eq : (box30328_31_gram574_run0.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072)) = box30328_31_gram574_run32 := by decide +kernel

private def box30328_31_gram574_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram574_run32.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052))).map Grid.toRows)
private def box30328_31_gram574_run64 : Option (Grid 12) := box30328_31_gram574_run64Rows.map Grid.ofRows
private theorem box30328_31_gram574_run64_eq : (box30328_31_gram574_run32.bind (run row30328Orientation.signs 32 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052)) = box30328_31_gram574_run64 := by decide +kernel

private def box30328_31_gram574_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram574_run64.bind (run row30328Orientation.signs 11 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a0))).map Grid.toRows)
private def box30328_31_gram574_run96 : Option (Grid 12) := box30328_31_gram574_run96Rows.map Grid.ofRows
private theorem box30328_31_gram574_run96_eq : (box30328_31_gram574_run64.bind (run row30328Orientation.signs 11 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a0)) = box30328_31_gram574_run96 := by decide +kernel

private theorem box30328_31_gram574_run : box30328_31_gram573_left.bind (run row30328Orientation.signs 107 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b271b071a051a1b071b072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a1727152b2a1725171502150) = box30328_31_gram574_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b271b071a051a1b071b072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a1727152b2a1725171502150 box30328_31_gram574_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072 box30328_31_gram574_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052 box30328_31_gram574_run64_eq (box30328_31_gram574_run96_eq)))

private def box30328_31_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram574_run96 0 0 0 7 (41630651223080) false).map Grid.toRows)
private def box30328_31_gram574_left : Option (Grid 12) := box30328_31_gram574_leftRows.map Grid.ofRows
private theorem box30328_31_gram574_left_eq : splitChild? row30328Orientation.signs box30328_31_gram574_run96 0 0 0 7 (41630651223080) false = box30328_31_gram574_left := by decide +kernel

private def box30328_31_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram574_run96 0 0 0 7 (41630651223080) true).map Grid.toRows)
private def box30328_31_gram574_right : Option (Grid 12) := box30328_31_gram574_rightRows.map Grid.ofRows
private theorem box30328_31_gram574_right_eq : splitChild? row30328Orientation.signs box30328_31_gram574_run96 0 0 0 7 (41630651223080) true = box30328_31_gram574_right := by decide +kernel

private def box30328_31_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram574_left.bind (run row30328Orientation.signs 22 0xa0969071a6b071b097a090a29172a0726072b052b271b071a05176b0a1b071b097a072a0ba70a270b1702170))).map Grid.toRows)
private def box30328_31_gram575_run0 : Option (Grid 12) := box30328_31_gram575_run0Rows.map Grid.ofRows
private theorem box30328_31_gram575_run0_eq : (box30328_31_gram574_left.bind (run row30328Orientation.signs 22 0xa0969071a6b071b097a090a29172a0726072b052b271b071a05176b0a1b071b097a072a0ba70a270b1702170)) = box30328_31_gram575_run0 := by decide +kernel

private theorem box30328_31_gram575_run : box30328_31_gram574_left.bind (run row30328Orientation.signs 22 0xa0969071a6b071b097a090a29172a0726072b052b271b071a05176b0a1b071b097a072a0ba70a270b1702170) = box30328_31_gram575_run0 :=
  box30328_31_gram575_run0_eq

def box30328_31_gram575 : Tree 12 := .close 22 0xa0969071a6b071b097a090a29172a0726072b052b271b071a05176b0a1b071b097a072a0ba70a270b1702170
private theorem box30328_31_gram575_checked : box30328_31_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram574_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram575_run (by decide +kernel)

private theorem box30328_31_gram576_run : box30328_31_gram574_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram574_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram574_right

private def box30328_31_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram574_right 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram576_left : Option (Grid 12) := box30328_31_gram576_leftRows.map Grid.ofRows
private theorem box30328_31_gram576_left_eq : splitChild? row30328Orientation.signs box30328_31_gram574_right 0 0 5 7 (-180163008995152) false = box30328_31_gram576_left := by decide +kernel

private def box30328_31_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram574_right 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram576_right : Option (Grid 12) := box30328_31_gram576_rightRows.map Grid.ofRows
private theorem box30328_31_gram576_right_eq : splitChild? row30328Orientation.signs box30328_31_gram574_right 0 0 5 7 (-180163008995152) true = box30328_31_gram576_right := by decide +kernel

private def box30328_31_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram576_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram577_run0 : Option (Grid 12) := box30328_31_gram577_run0Rows.map Grid.ofRows
private theorem box30328_31_gram577_run0_eq : (box30328_31_gram576_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram577_run0 := by decide +kernel

private theorem box30328_31_gram577_run : box30328_31_gram576_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram577_run0 :=
  box30328_31_gram577_run0_eq

def box30328_31_gram577 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram577_checked : box30328_31_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram576_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram577_run (by decide +kernel)

private def box30328_31_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram576_right.bind (run row30328Orientation.signs 32 0xa621a1b0a61021ba61a9a2b5b0a2a67291726172a0726072a051ba21a6b076b0a1b097a0b2a072a0a0726072b052b271b071a051ba21a1b0217021baa2b572b571a5ba75))).map Grid.toRows)
private def box30328_31_gram578_run0 : Option (Grid 12) := box30328_31_gram578_run0Rows.map Grid.ofRows
private theorem box30328_31_gram578_run0_eq : (box30328_31_gram576_right.bind (run row30328Orientation.signs 32 0xa621a1b0a61021ba61a9a2b5b0a2a67291726172a0726072a051ba21a6b076b0a1b097a0b2a072a0a0726072b052b271b071a051ba21a1b0217021baa2b572b571a5ba75)) = box30328_31_gram578_run0 := by decide +kernel

private def box30328_31_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram578_run0.bind (run row30328Orientation.signs 2 0xa621a1b0))).map Grid.toRows)
private def box30328_31_gram578_run32 : Option (Grid 12) := box30328_31_gram578_run32Rows.map Grid.ofRows
private theorem box30328_31_gram578_run32_eq : (box30328_31_gram578_run0.bind (run row30328Orientation.signs 2 0xa621a1b0)) = box30328_31_gram578_run32 := by decide +kernel

private theorem box30328_31_gram578_run : box30328_31_gram576_right.bind (run row30328Orientation.signs 34 0xa621a1b0a61021ba61a9a2b5b0a2a67291726172a0726072a051ba21a6b076b0a1b097a0b2a072a0a0726072b052b271b071a051ba21a1b0217021baa2b572b571a5ba75) = box30328_31_gram578_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xa621a1b0a61021ba61a9a2b5b0a2a67291726172a0726072a051ba21a6b076b0a1b097a0b2a072a0a0726072b052b271b071a051ba21a1b0217021baa2b572b571a5ba75 box30328_31_gram578_run0_eq (box30328_31_gram578_run32_eq)

def box30328_31_gram578 : Tree 12 := .close 34 0xa621a1b0a61021ba61a9a2b5b0a2a67291726172a0726072a051ba21a6b076b0a1b097a0b2a072a0a0726072b052b271b071a051ba21a1b0217021baa2b572b571a5ba75
private theorem box30328_31_gram578_checked : box30328_31_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram576_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram578_run (by decide +kernel)

def box30328_31_gram576 : Tree 12 := .split 0 0x0 5 7 (-180163008995152) box30328_31_gram577 box30328_31_gram578
private theorem box30328_31_gram576_checked : box30328_31_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram574_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram576_run box30328_31_gram576_left_eq box30328_31_gram576_right_eq box30328_31_gram577_checked box30328_31_gram578_checked

def box30328_31_gram574 : Tree 12 := .split 107 0x92a690a2a672a072b052b071a051a6b0a1b071b0b2a072a092a6a2b5b1a5a0726072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b271b071a051a1b071b072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a1727152b2a1725171502150 0 7 (41630651223080) box30328_31_gram575 box30328_31_gram576
private theorem box30328_31_gram574_checked : box30328_31_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram573_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram574_run box30328_31_gram574_left_eq box30328_31_gram574_right_eq box30328_31_gram575_checked box30328_31_gram576_checked

private def box30328_31_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram573_right.bind (run row30328Orientation.signs 5 0x71a5a172725071502150))).map Grid.toRows)
private def box30328_31_gram579_run0 : Option (Grid 12) := box30328_31_gram579_run0Rows.map Grid.ofRows
private theorem box30328_31_gram579_run0_eq : (box30328_31_gram573_right.bind (run row30328Orientation.signs 5 0x71a5a172725071502150)) = box30328_31_gram579_run0 := by decide +kernel

private theorem box30328_31_gram579_run : box30328_31_gram573_right.bind (run row30328Orientation.signs 5 0x71a5a172725071502150) = box30328_31_gram579_run0 :=
  box30328_31_gram579_run0_eq

private def box30328_31_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram579_run0 0 0 0 7 (41630651223080) false).map Grid.toRows)
private def box30328_31_gram579_left : Option (Grid 12) := box30328_31_gram579_leftRows.map Grid.ofRows
private theorem box30328_31_gram579_left_eq : splitChild? row30328Orientation.signs box30328_31_gram579_run0 0 0 0 7 (41630651223080) false = box30328_31_gram579_left := by decide +kernel

private def box30328_31_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram579_run0 0 0 0 7 (41630651223080) true).map Grid.toRows)
private def box30328_31_gram579_right : Option (Grid 12) := box30328_31_gram579_rightRows.map Grid.ofRows
private theorem box30328_31_gram579_right_eq : splitChild? row30328Orientation.signs box30328_31_gram579_run0 0 0 0 7 (41630651223080) true = box30328_31_gram579_right := by decide +kernel

private def box30328_31_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram579_left.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b052b071a051ba21a1b071b0b2a0b071a051ba2171b0a172a072b052b271))).map Grid.toRows)
private def box30328_31_gram580_run0 : Option (Grid 12) := box30328_31_gram580_run0Rows.map Grid.ofRows
private theorem box30328_31_gram580_run0_eq : (box30328_31_gram579_left.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b052b071a051ba21a1b071b0b2a0b071a051ba2171b0a172a072b052b271)) = box30328_31_gram580_run0 := by decide +kernel

private def box30328_31_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram580_run0.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051))).map Grid.toRows)
private def box30328_31_gram580_run32 : Option (Grid 12) := box30328_31_gram580_run32Rows.map Grid.ofRows
private theorem box30328_31_gram580_run32_eq : (box30328_31_gram580_run0.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051)) = box30328_31_gram580_run32 := by decide +kernel

private def box30328_31_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram580_run32.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_31_gram580_run64 : Option (Grid 12) := box30328_31_gram580_run64Rows.map Grid.ofRows
private theorem box30328_31_gram580_run64_eq : (box30328_31_gram580_run32.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0)) = box30328_31_gram580_run64 := by decide +kernel

private def box30328_31_gram580_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram580_run64.bind (run row30328Orientation.signs 13 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_31_gram580_run96 : Option (Grid 12) := box30328_31_gram580_run96Rows.map Grid.ofRows
private theorem box30328_31_gram580_run96_eq : (box30328_31_gram580_run64.bind (run row30328Orientation.signs 13 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a0)) = box30328_31_gram580_run96 := by decide +kernel

private theorem box30328_31_gram580_run : box30328_31_gram579_left.bind (run row30328Orientation.signs 109 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b052b071a051ba21a1b071b0b2a0b071a051ba2171b0a172a072b052b271) = box30328_31_gram580_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b052b071a051ba21a1b071b0b2a0b071a051ba2171b0a172a072b052b271 box30328_31_gram580_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051 box30328_31_gram580_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0 box30328_31_gram580_run64_eq (box30328_31_gram580_run96_eq)))

private def box30328_31_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram580_run96 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram580_left : Option (Grid 12) := box30328_31_gram580_leftRows.map Grid.ofRows
private theorem box30328_31_gram580_left_eq : splitChild? row30328Orientation.signs box30328_31_gram580_run96 0 0 5 7 (-180163008995152) false = box30328_31_gram580_left := by decide +kernel

private def box30328_31_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram580_run96 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram580_right : Option (Grid 12) := box30328_31_gram580_rightRows.map Grid.ofRows
private theorem box30328_31_gram580_right_eq : splitChild? row30328Orientation.signs box30328_31_gram580_run96 0 0 5 7 (-180163008995152) true = box30328_31_gram580_right := by decide +kernel

private def box30328_31_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram580_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram581_run0 : Option (Grid 12) := box30328_31_gram581_run0Rows.map Grid.ofRows
private theorem box30328_31_gram581_run0_eq : (box30328_31_gram580_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram581_run0 := by decide +kernel

private theorem box30328_31_gram581_run : box30328_31_gram580_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram581_run0 :=
  box30328_31_gram581_run0_eq

def box30328_31_gram581 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram581_checked : box30328_31_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram580_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram581_run (by decide +kernel)

private def box30328_31_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram580_right.bind (run row30328Orientation.signs 30 0x61a9a1b7b1a271a2a672a172917261727152a2b172b1b2717251ba2197a02170712021ba72b5b1a571a5ba75a17590a2a072a051ba21a1b071b072a0))).map Grid.toRows)
private def box30328_31_gram582_run0 : Option (Grid 12) := box30328_31_gram582_run0Rows.map Grid.ofRows
private theorem box30328_31_gram582_run0_eq : (box30328_31_gram580_right.bind (run row30328Orientation.signs 30 0x61a9a1b7b1a271a2a672a172917261727152a2b172b1b2717251ba2197a02170712021ba72b5b1a571a5ba75a17590a2a072a051ba21a1b071b072a0)) = box30328_31_gram582_run0 := by decide +kernel

private theorem box30328_31_gram582_run : box30328_31_gram580_right.bind (run row30328Orientation.signs 30 0x61a9a1b7b1a271a2a672a172917261727152a2b172b1b2717251ba2197a02170712021ba72b5b1a571a5ba75a17590a2a072a051ba21a1b071b072a0) = box30328_31_gram582_run0 :=
  box30328_31_gram582_run0_eq

def box30328_31_gram582 : Tree 12 := .close 30 0x61a9a1b7b1a271a2a672a172917261727152a2b172b1b2717251ba2197a02170712021ba72b5b1a571a5ba75a17590a2a072a051ba21a1b071b072a0
private theorem box30328_31_gram582_checked : box30328_31_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram580_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram582_run (by decide +kernel)

def box30328_31_gram580 : Tree 12 := .split 109 0x21ba92a6a2b5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b052b071a051ba21a1b071b0b2a0b071a051ba2171b0a172a072b052b271 5 7 (-180163008995152) box30328_31_gram581 box30328_31_gram582
private theorem box30328_31_gram580_checked : box30328_31_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram579_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram580_run box30328_31_gram580_left_eq box30328_31_gram580_right_eq box30328_31_gram581_checked box30328_31_gram582_checked

private def box30328_31_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram579_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram583_run0 : Option (Grid 12) := box30328_31_gram583_run0Rows.map Grid.ofRows
private theorem box30328_31_gram583_run0_eq : (box30328_31_gram579_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram583_run0 := by decide +kernel

private theorem box30328_31_gram583_run : box30328_31_gram579_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram583_run0 :=
  box30328_31_gram583_run0_eq

def box30328_31_gram583 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram583_checked : box30328_31_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram579_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram583_run (by decide +kernel)

def box30328_31_gram579 : Tree 12 := .split 5 0x71a5a172725071502150 0 7 (41630651223080) box30328_31_gram580 box30328_31_gram583
private theorem box30328_31_gram579_checked : box30328_31_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram573_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram579_run box30328_31_gram579_left_eq box30328_31_gram579_right_eq box30328_31_gram580_checked box30328_31_gram583_checked

def box30328_31_gram573 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (198494310554348) box30328_31_gram574 box30328_31_gram579
private theorem box30328_31_gram573_checked : box30328_31_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram571_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram573_run box30328_31_gram573_left_eq box30328_31_gram573_right_eq box30328_31_gram574_checked box30328_31_gram579_checked

def box30328_31_gram571 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram572 box30328_31_gram573
private theorem box30328_31_gram571_checked : box30328_31_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram570_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram571_run box30328_31_gram571_left_eq box30328_31_gram571_right_eq box30328_31_gram572_checked box30328_31_gram573_checked

private theorem box30328_31_gram584_run : box30328_31_gram570_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram570_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram570_right

private def box30328_31_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram570_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram584_left : Option (Grid 12) := box30328_31_gram584_leftRows.map Grid.ofRows
private theorem box30328_31_gram584_left_eq : splitChild? row30328Orientation.signs box30328_31_gram570_right 0 0 5 7 (-190008291879914) false = box30328_31_gram584_left := by decide +kernel

private def box30328_31_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram570_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram584_right : Option (Grid 12) := box30328_31_gram584_rightRows.map Grid.ofRows
private theorem box30328_31_gram584_right_eq : splitChild? row30328Orientation.signs box30328_31_gram570_right 0 0 5 7 (-190008291879914) true = box30328_31_gram584_right := by decide +kernel

private def box30328_31_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram584_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram585_run0 : Option (Grid 12) := box30328_31_gram585_run0Rows.map Grid.ofRows
private theorem box30328_31_gram585_run0_eq : (box30328_31_gram584_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram585_run0 := by decide +kernel

private theorem box30328_31_gram585_run : box30328_31_gram584_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram585_run0 :=
  box30328_31_gram585_run0_eq

def box30328_31_gram585 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram585_checked : box30328_31_gram585.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram584_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram585_run (by decide +kernel)

private def box30328_31_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram584_right.bind (run row30328Orientation.signs 7 0x72b571a5a1b0b2a0ba75b075a075))).map Grid.toRows)
private def box30328_31_gram586_run0 : Option (Grid 12) := box30328_31_gram586_run0Rows.map Grid.ofRows
private theorem box30328_31_gram586_run0_eq : (box30328_31_gram584_right.bind (run row30328Orientation.signs 7 0x72b571a5a1b0b2a0ba75b075a075)) = box30328_31_gram586_run0 := by decide +kernel

private theorem box30328_31_gram586_run : box30328_31_gram584_right.bind (run row30328Orientation.signs 7 0x72b571a5a1b0b2a0ba75b075a075) = box30328_31_gram586_run0 :=
  box30328_31_gram586_run0_eq

private def box30328_31_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram586_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram586_left : Option (Grid 12) := box30328_31_gram586_leftRows.map Grid.ofRows
private theorem box30328_31_gram586_left_eq : splitChild? row30328Orientation.signs box30328_31_gram586_run0 0 0 0 5 (198494310554348) false = box30328_31_gram586_left := by decide +kernel

private def box30328_31_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram586_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram586_right : Option (Grid 12) := box30328_31_gram586_rightRows.map Grid.ofRows
private theorem box30328_31_gram586_right_eq : splitChild? row30328Orientation.signs box30328_31_gram586_run0 0 0 0 5 (198494310554348) true = box30328_31_gram586_right := by decide +kernel

private def box30328_31_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram586_left.bind (run row30328Orientation.signs 16 0x82a0a8b782b6b271a051ba2186708073a8538753a17260725370725071502150))).map Grid.toRows)
private def box30328_31_gram587_run0 : Option (Grid 12) := box30328_31_gram587_run0Rows.map Grid.ofRows
private theorem box30328_31_gram587_run0_eq : (box30328_31_gram586_left.bind (run row30328Orientation.signs 16 0x82a0a8b782b6b271a051ba2186708073a8538753a17260725370725071502150)) = box30328_31_gram587_run0 := by decide +kernel

private theorem box30328_31_gram587_run : box30328_31_gram586_left.bind (run row30328Orientation.signs 16 0x82a0a8b782b6b271a051ba2186708073a8538753a17260725370725071502150) = box30328_31_gram587_run0 :=
  box30328_31_gram587_run0_eq

private def box30328_31_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram587_run0 0 0 0 7 (64039745413261) false).map Grid.toRows)
private def box30328_31_gram587_left : Option (Grid 12) := box30328_31_gram587_leftRows.map Grid.ofRows
private theorem box30328_31_gram587_left_eq : splitChild? row30328Orientation.signs box30328_31_gram587_run0 0 0 0 7 (64039745413261) false = box30328_31_gram587_left := by decide +kernel

private def box30328_31_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram587_run0 0 0 0 7 (64039745413261) true).map Grid.toRows)
private def box30328_31_gram587_right : Option (Grid 12) := box30328_31_gram587_rightRows.map Grid.ofRows
private theorem box30328_31_gram587_right_eq : splitChild? row30328Orientation.signs box30328_31_gram587_run0 0 0 0 7 (64039745413261) true = box30328_31_gram587_right := by decide +kernel

private def box30328_31_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram587_left.bind (run row30328Orientation.signs 28 0x8052a051405182b68673a172b05254b1b27163b8a2b58673b3706370b1a5b0a5875382536372a1726072b352b052b2715370327072507150))).map Grid.toRows)
private def box30328_31_gram588_run0 : Option (Grid 12) := box30328_31_gram588_run0Rows.map Grid.ofRows
private theorem box30328_31_gram588_run0_eq : (box30328_31_gram587_left.bind (run row30328Orientation.signs 28 0x8052a051405182b68673a172b05254b1b27163b8a2b58673b3706370b1a5b0a5875382536372a1726072b352b052b2715370327072507150)) = box30328_31_gram588_run0 := by decide +kernel

private theorem box30328_31_gram588_run : box30328_31_gram587_left.bind (run row30328Orientation.signs 28 0x8052a051405182b68673a172b05254b1b27163b8a2b58673b3706370b1a5b0a5875382536372a1726072b352b052b2715370327072507150) = box30328_31_gram588_run0 :=
  box30328_31_gram588_run0_eq

private def box30328_31_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram588_run0 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram588_left : Option (Grid 12) := box30328_31_gram588_leftRows.map Grid.ofRows
private theorem box30328_31_gram588_left_eq : splitChild? row30328Orientation.signs box30328_31_gram588_run0 0 0 5 7 (-180163008995152) false = box30328_31_gram588_left := by decide +kernel

private def box30328_31_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram588_run0 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram588_right : Option (Grid 12) := box30328_31_gram588_rightRows.map Grid.ofRows
private theorem box30328_31_gram588_right_eq : splitChild? row30328Orientation.signs box30328_31_gram588_run0 0 0 5 7 (-180163008995152) true = box30328_31_gram588_right := by decide +kernel

private def box30328_31_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram588_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram589_run0 : Option (Grid 12) := box30328_31_gram589_run0Rows.map Grid.ofRows
private theorem box30328_31_gram589_run0_eq : (box30328_31_gram588_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram589_run0 := by decide +kernel

private theorem box30328_31_gram589_run : box30328_31_gram588_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram589_run0 :=
  box30328_31_gram589_run0_eq

def box30328_31_gram589 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram589_checked : box30328_31_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram588_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram589_run (by decide +kernel)

private def box30328_31_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram588_right.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253b0a2a672a37260728052a051a6b0a1b0b2a0b3703270873063b881b782b6a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a1758673807387538253b35253704210))).map Grid.toRows)
private def box30328_31_gram590_run0 : Option (Grid 12) := box30328_31_gram590_run0Rows.map Grid.ofRows
private theorem box30328_31_gram590_run0_eq : (box30328_31_gram588_right.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253b0a2a672a37260728052a051a6b0a1b0b2a0b3703270873063b881b782b6a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a1758673807387538253b35253704210)) = box30328_31_gram590_run0 := by decide +kernel

private def box30328_31_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram590_run0.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253))).map Grid.toRows)
private def box30328_31_gram590_run32 : Option (Grid 12) := box30328_31_gram590_run32Rows.map Grid.ofRows
private theorem box30328_31_gram590_run32_eq : (box30328_31_gram590_run0.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253)) = box30328_31_gram590_run32 := by decide +kernel

private def box30328_31_gram590_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram590_run32.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b6))).map Grid.toRows)
private def box30328_31_gram590_run64 : Option (Grid 12) := box30328_31_gram590_run64Rows.map Grid.ofRows
private theorem box30328_31_gram590_run64_eq : (box30328_31_gram590_run32.bind (run row30328Orientation.signs 32 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b6)) = box30328_31_gram590_run64 := by decide +kernel

private def box30328_31_gram590_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram590_run64.bind (run row30328Orientation.signs 6 0x619491849172617298a064a0))).map Grid.toRows)
private def box30328_31_gram590_run96 : Option (Grid 12) := box30328_31_gram590_run96Rows.map Grid.ofRows
private theorem box30328_31_gram590_run96_eq : (box30328_31_gram590_run64.bind (run row30328Orientation.signs 6 0x619491849172617298a064a0)) = box30328_31_gram590_run96 := by decide +kernel

private theorem box30328_31_gram590_run : box30328_31_gram588_right.bind (run row30328Orientation.signs 102 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253b0a2a672a37260728052a051a6b0a1b0b2a0b3703270873063b881b782b6a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a1758673807387538253b35253704210) = box30328_31_gram590_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253b0a2a672a37260728052a051a6b0a1b0b2a0b3703270873063b881b782b6a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a1758673807387538253b35253704210 box30328_31_gram590_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253 box30328_31_gram590_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b6 box30328_31_gram590_run64_eq (box30328_31_gram590_run96_eq)))

def box30328_31_gram590 : Tree 12 := .close 102 0x619491849172617298a064a0a4807630813064a963b8a8b792a6a0b586738073a853875397a2b0a290a2a482805287328532a05140514231a6b0a1b0b2a0b3105310321063b8a8b7b3a782b692a64296a2b5a0b5b1a5b0a58673b0a254a1a051a6b0a1b0b2a0a480b370a370637031708730312063b8a8b7b3a792a6a2b5a0b5b1a5b0a521758673a8538253b0a2a672a37260728052a051a6b0a1b0b2a0b3703270873063b881b782b6a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a1758673807387538253b35253704210
private theorem box30328_31_gram590_checked : box30328_31_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram588_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram590_run (by decide +kernel)

def box30328_31_gram588 : Tree 12 := .split 28 0x8052a051405182b68673a172b05254b1b27163b8a2b58673b3706370b1a5b0a5875382536372a1726072b352b052b2715370327072507150 5 7 (-180163008995152) box30328_31_gram589 box30328_31_gram590
private theorem box30328_31_gram588_checked : box30328_31_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram587_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram588_run box30328_31_gram588_left_eq box30328_31_gram588_right_eq box30328_31_gram589_checked box30328_31_gram590_checked

private def box30328_31_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram587_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram591_run0 : Option (Grid 12) := box30328_31_gram591_run0Rows.map Grid.ofRows
private theorem box30328_31_gram591_run0_eq : (box30328_31_gram587_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram591_run0 := by decide +kernel

private theorem box30328_31_gram591_run : box30328_31_gram587_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram591_run0 :=
  box30328_31_gram591_run0_eq

def box30328_31_gram591 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram591_checked : box30328_31_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram587_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram591_run (by decide +kernel)

def box30328_31_gram587 : Tree 12 := .split 16 0x82a0a8b782b6b271a051ba2186708073a8538753a17260725370725071502150 0 7 (64039745413261) box30328_31_gram588 box30328_31_gram591
private theorem box30328_31_gram587_checked : box30328_31_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram586_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram587_run box30328_31_gram587_left_eq box30328_31_gram587_right_eq box30328_31_gram588_checked box30328_31_gram591_checked

private def box30328_31_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram586_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram592_run0 : Option (Grid 12) := box30328_31_gram592_run0Rows.map Grid.ofRows
private theorem box30328_31_gram592_run0_eq : (box30328_31_gram586_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram592_run0 := by decide +kernel

private theorem box30328_31_gram592_run : box30328_31_gram586_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram592_run0 :=
  box30328_31_gram592_run0_eq

def box30328_31_gram592 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram592_checked : box30328_31_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram586_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram592_run (by decide +kernel)

def box30328_31_gram586 : Tree 12 := .split 7 0x72b571a5a1b0b2a0ba75b075a075 0 5 (198494310554348) box30328_31_gram587 box30328_31_gram592
private theorem box30328_31_gram586_checked : box30328_31_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram584_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram586_run box30328_31_gram586_left_eq box30328_31_gram586_right_eq box30328_31_gram587_checked box30328_31_gram592_checked

def box30328_31_gram584 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram585 box30328_31_gram586
private theorem box30328_31_gram584_checked : box30328_31_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram570_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram584_run box30328_31_gram584_left_eq box30328_31_gram584_right_eq box30328_31_gram585_checked box30328_31_gram586_checked

def box30328_31_gram570 : Tree 12 := .split 0 0x0 0 7 (52835198318171) box30328_31_gram571 box30328_31_gram584
theorem box30328_31_gram570_checked : box30328_31_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram538_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram570_run box30328_31_gram570_left_eq box30328_31_gram570_right_eq box30328_31_gram571_checked box30328_31_gram584_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
