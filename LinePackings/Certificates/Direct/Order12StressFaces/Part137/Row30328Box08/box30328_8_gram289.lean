module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram245_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_8_gram289_run0 : Option (Grid 12) := box30328_8_gram289_run0Rows.map Grid.ofRows
private theorem box30328_8_gram289_run0_eq : (box30328_8_gram245_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_8_gram289_run0 := by decide +kernel

private theorem box30328_8_gram289_run : box30328_8_gram245_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_8_gram289_run0 :=
  box30328_8_gram289_run0_eq

private def box30328_8_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram289_run0 0 0 0 7 (158563993521760) false).map Grid.toRows)
private def box30328_8_gram289_left : Option (Grid 12) := box30328_8_gram289_leftRows.map Grid.ofRows
private theorem box30328_8_gram289_left_eq : splitChild? row30328Orientation.signs box30328_8_gram289_run0 0 0 0 7 (158563993521760) false = box30328_8_gram289_left := by decide +kernel

private def box30328_8_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram289_run0 0 0 0 7 (158563993521760) true).map Grid.toRows)
private def box30328_8_gram289_right : Option (Grid 12) := box30328_8_gram289_rightRows.map Grid.ofRows
private theorem box30328_8_gram289_right_eq : splitChild? row30328Orientation.signs box30328_8_gram289_run0 0 0 0 7 (158563993521760) true = box30328_8_gram289_right := by decide +kernel

private theorem box30328_8_gram290_run : box30328_8_gram289_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram289_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram289_left

private def box30328_8_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram289_left 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram290_left : Option (Grid 12) := box30328_8_gram290_leftRows.map Grid.ofRows
private theorem box30328_8_gram290_left_eq : splitChild? row30328Orientation.signs box30328_8_gram289_left 0 0 5 7 (-160537160604604) false = box30328_8_gram290_left := by decide +kernel

private def box30328_8_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram289_left 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram290_right : Option (Grid 12) := box30328_8_gram290_rightRows.map Grid.ofRows
private theorem box30328_8_gram290_right_eq : splitChild? row30328Orientation.signs box30328_8_gram289_left 0 0 5 7 (-160537160604604) true = box30328_8_gram290_right := by decide +kernel

private def box30328_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram290_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram291_run0 : Option (Grid 12) := box30328_8_gram291_run0Rows.map Grid.ofRows
private theorem box30328_8_gram291_run0_eq : (box30328_8_gram290_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram291_run0 := by decide +kernel

private theorem box30328_8_gram291_run : box30328_8_gram290_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram291_run0 :=
  box30328_8_gram291_run0_eq

def box30328_8_gram291 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram291_checked : box30328_8_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram290_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram291_run (by decide +kernel)

private def box30328_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram290_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_8_gram292_run0 : Option (Grid 12) := box30328_8_gram292_run0Rows.map Grid.ofRows
private theorem box30328_8_gram292_run0_eq : (box30328_8_gram290_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_8_gram292_run0 := by decide +kernel

private theorem box30328_8_gram292_run : box30328_8_gram290_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_8_gram292_run0 :=
  box30328_8_gram292_run0_eq

private def box30328_8_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram292_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram292_left : Option (Grid 12) := box30328_8_gram292_leftRows.map Grid.ofRows
private theorem box30328_8_gram292_left_eq : splitChild? row30328Orientation.signs box30328_8_gram292_run0 0 0 0 5 (182007169120735) false = box30328_8_gram292_left := by decide +kernel

private def box30328_8_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram292_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram292_right : Option (Grid 12) := box30328_8_gram292_rightRows.map Grid.ofRows
private theorem box30328_8_gram292_right_eq : splitChild? row30328Orientation.signs box30328_8_gram292_run0 0 0 0 5 (182007169120735) true = box30328_8_gram292_right := by decide +kernel

private def box30328_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram292_left.bind (run row30328Orientation.signs 3 0xb052b2512150))).map Grid.toRows)
private def box30328_8_gram293_run0 : Option (Grid 12) := box30328_8_gram293_run0Rows.map Grid.ofRows
private theorem box30328_8_gram293_run0_eq : (box30328_8_gram292_left.bind (run row30328Orientation.signs 3 0xb052b2512150)) = box30328_8_gram293_run0 := by decide +kernel

private theorem box30328_8_gram293_run : box30328_8_gram292_left.bind (run row30328Orientation.signs 3 0xb052b2512150) = box30328_8_gram293_run0 :=
  box30328_8_gram293_run0_eq

private def box30328_8_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram293_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram293_left : Option (Grid 12) := box30328_8_gram293_leftRows.map Grid.ofRows
private theorem box30328_8_gram293_left_eq : splitChild? row30328Orientation.signs box30328_8_gram293_run0 0 0 0 7 (135120817922785) false = box30328_8_gram293_left := by decide +kernel

private def box30328_8_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram293_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram293_right : Option (Grid 12) := box30328_8_gram293_rightRows.map Grid.ofRows
private theorem box30328_8_gram293_right_eq : splitChild? row30328Orientation.signs box30328_8_gram293_run0 0 0 0 7 (135120817922785) true = box30328_8_gram293_right := by decide +kernel

private def box30328_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram293_left.bind (run row30328Orientation.signs 3 0xa372327072a0))).map Grid.toRows)
private def box30328_8_gram294_run0 : Option (Grid 12) := box30328_8_gram294_run0Rows.map Grid.ofRows
private theorem box30328_8_gram294_run0_eq : (box30328_8_gram293_left.bind (run row30328Orientation.signs 3 0xa372327072a0)) = box30328_8_gram294_run0 := by decide +kernel

private theorem box30328_8_gram294_run : box30328_8_gram293_left.bind (run row30328Orientation.signs 3 0xa372327072a0) = box30328_8_gram294_run0 :=
  box30328_8_gram294_run0_eq

private def box30328_8_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram294_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram294_left : Option (Grid 12) := box30328_8_gram294_leftRows.map Grid.ofRows
private theorem box30328_8_gram294_left_eq : splitChild? row30328Orientation.signs box30328_8_gram294_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram294_left := by decide +kernel

private def box30328_8_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram294_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram294_right : Option (Grid 12) := box30328_8_gram294_rightRows.map Grid.ofRows
private theorem box30328_8_gram294_right_eq : splitChild? row30328Orientation.signs box30328_8_gram294_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram294_right := by decide +kernel

private def box30328_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram294_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5a0b58073a3723172b05287b0b2a072a032a0a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram295_run0 : Option (Grid 12) := box30328_8_gram295_run0Rows.map Grid.ofRows
private theorem box30328_8_gram295_run0_eq : (box30328_8_gram294_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5a0b58073a3723172b05287b0b2a072a032a0a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75)) = box30328_8_gram295_run0 := by decide +kernel

private def box30328_8_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram295_run0.bind (run row30328Orientation.signs 26 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5))).map Grid.toRows)
private def box30328_8_gram295_run32 : Option (Grid 12) := box30328_8_gram295_run32Rows.map Grid.ofRows
private theorem box30328_8_gram295_run32_eq : (box30328_8_gram295_run0.bind (run row30328Orientation.signs 26 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5)) = box30328_8_gram295_run32 := by decide +kernel

private theorem box30328_8_gram295_run : box30328_8_gram294_left.bind (run row30328Orientation.signs 58 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5a0b58073a3723172b05287b0b2a072a032a0a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75) = box30328_8_gram295_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5a0b58073a3723172b05287b0b2a072a032a0a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75 box30328_8_gram295_run0_eq (box30328_8_gram295_run32_eq)

private def box30328_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram295_run32 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram295_left : Option (Grid 12) := box30328_8_gram295_leftRows.map Grid.ofRows
private theorem box30328_8_gram295_left_eq : splitChild? row30328Orientation.signs box30328_8_gram295_run32 0 0 0 5 (170285581321247) false = box30328_8_gram295_left := by decide +kernel

private def box30328_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram295_run32 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram295_right : Option (Grid 12) := box30328_8_gram295_rightRows.map Grid.ofRows
private theorem box30328_8_gram295_right_eq : splitChild? row30328Orientation.signs box30328_8_gram295_run32 0 0 0 5 (170285581321247) true = box30328_8_gram295_right := by decide +kernel

private def box30328_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram295_left.bind (run row30328Orientation.signs 32 0x307676856385608586756583708380735382637287628052605287b065b032a08730652063b882b6a2b58673607372638253a3726372b0528052b2a032a063b882b6a2b572b5a0b5a372b05286a0b3a0b2a072a032a0a0b5a8538253b0525310))).map Grid.toRows)
private def box30328_8_gram296_run0 : Option (Grid 12) := box30328_8_gram296_run0Rows.map Grid.ofRows
private theorem box30328_8_gram296_run0_eq : (box30328_8_gram295_left.bind (run row30328Orientation.signs 32 0x307676856385608586756583708380735382637287628052605287b065b032a08730652063b882b6a2b58673607372638253a3726372b0528052b2a032a063b882b6a2b572b5a0b5a372b05286a0b3a0b2a072a032a0a0b5a8538253b0525310)) = box30328_8_gram296_run0 := by decide +kernel

private def box30328_8_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram296_run0.bind (run row30328Orientation.signs 16 0x307676856385608586756583708380735382637287628052605287b065b032a0))).map Grid.toRows)
private def box30328_8_gram296_run32 : Option (Grid 12) := box30328_8_gram296_run32Rows.map Grid.ofRows
private theorem box30328_8_gram296_run32_eq : (box30328_8_gram296_run0.bind (run row30328Orientation.signs 16 0x307676856385608586756583708380735382637287628052605287b065b032a0)) = box30328_8_gram296_run32 := by decide +kernel

private theorem box30328_8_gram296_run : box30328_8_gram295_left.bind (run row30328Orientation.signs 48 0x307676856385608586756583708380735382637287628052605287b065b032a08730652063b882b6a2b58673607372638253a3726372b0528052b2a032a063b882b6a2b572b5a0b5a372b05286a0b3a0b2a072a032a0a0b5a8538253b0525310) = box30328_8_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x307676856385608586756583708380735382637287628052605287b065b032a08730652063b882b6a2b58673607372638253a3726372b0528052b2a032a063b882b6a2b572b5a0b5a372b05286a0b3a0b2a072a032a0a0b5a8538253b0525310 box30328_8_gram296_run0_eq (box30328_8_gram296_run32_eq)

def box30328_8_gram296 : Tree 12 := .close 48 0x307676856385608586756583708380735382637287628052605287b065b032a08730652063b882b6a2b58673607372638253a3726372b0528052b2a032a063b882b6a2b572b5a0b5a372b05286a0b3a0b2a072a032a0a0b5a8538253b0525310
private theorem box30328_8_gram296_checked : box30328_8_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram295_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram296_run (by decide +kernel)

private def box30328_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram295_right.bind (run row30328Orientation.signs 32 0x806565838073607387a2637287626052a832653286b086a032a0652063b882b6a0b5b0a5b07586738073a8538753a25382536572a37263726072b352b27132a05370725071502150))).map Grid.toRows)
private def box30328_8_gram297_run0 : Option (Grid 12) := box30328_8_gram297_run0Rows.map Grid.ofRows
private theorem box30328_8_gram297_run0_eq : (box30328_8_gram295_right.bind (run row30328Orientation.signs 32 0x806565838073607387a2637287626052a832653286b086a032a0652063b882b6a0b5b0a5b07586738073a8538753a25382536572a37263726072b352b27132a05370725071502150)) = box30328_8_gram297_run0 := by decide +kernel

private def box30328_8_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram297_run0.bind (run row30328Orientation.signs 4 0x8065658380736073))).map Grid.toRows)
private def box30328_8_gram297_run32 : Option (Grid 12) := box30328_8_gram297_run32Rows.map Grid.ofRows
private theorem box30328_8_gram297_run32_eq : (box30328_8_gram297_run0.bind (run row30328Orientation.signs 4 0x8065658380736073)) = box30328_8_gram297_run32 := by decide +kernel

private theorem box30328_8_gram297_run : box30328_8_gram295_right.bind (run row30328Orientation.signs 36 0x806565838073607387a2637287626052a832653286b086a032a0652063b882b6a0b5b0a5b07586738073a8538753a25382536572a37263726072b352b27132a05370725071502150) = box30328_8_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x806565838073607387a2637287626052a832653286b086a032a0652063b882b6a0b5b0a5b07586738073a8538753a25382536572a37263726072b352b27132a05370725071502150 box30328_8_gram297_run0_eq (box30328_8_gram297_run32_eq)

def box30328_8_gram297 : Tree 12 := .close 36 0x806565838073607387a2637287626052a832653286b086a032a0652063b882b6a0b5b0a5b07586738073a8538753a25382536572a37263726072b352b27132a05370725071502150
private theorem box30328_8_gram297_checked : box30328_8_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram295_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram297_run (by decide +kernel)

def box30328_8_gram295 : Tree 12 := .split 58 0x63b8a2b5b3a2a37286a0b2a072a032a0a2b5a0b5a8535310a8b78073a672a3726072b05287b0b2a072a032a0317082307130a2b5a0b58073a3723172b05287b0b2a072a032a0a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75 0 5 (170285581321247) box30328_8_gram296 box30328_8_gram297
private theorem box30328_8_gram295_checked : box30328_8_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram294_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram295_run box30328_8_gram295_left_eq box30328_8_gram295_right_eq box30328_8_gram296_checked box30328_8_gram297_checked

private def box30328_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram294_right.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a08670a0b5b0a58073a372b0526052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram298_run0 : Option (Grid 12) := box30328_8_gram298_run0Rows.map Grid.ofRows
private theorem box30328_8_gram298_run0_eq : (box30328_8_gram294_right.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a08670a0b5b0a58073a372b0526052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_8_gram298_run0 := by decide +kernel

private def box30328_8_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram298_run0.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172))).map Grid.toRows)
private def box30328_8_gram298_run32 : Option (Grid 12) := box30328_8_gram298_run32Rows.map Grid.ofRows
private theorem box30328_8_gram298_run32_eq : (box30328_8_gram298_run0.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172)) = box30328_8_gram298_run32 := by decide +kernel

private def box30328_8_gram298_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram298_run32.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5))).map Grid.toRows)
private def box30328_8_gram298_run64 : Option (Grid 12) := box30328_8_gram298_run64Rows.map Grid.ofRows
private theorem box30328_8_gram298_run64_eq : (box30328_8_gram298_run32.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5)) = box30328_8_gram298_run64 := by decide +kernel

private def box30328_8_gram298_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram298_run64.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b073))).map Grid.toRows)
private def box30328_8_gram298_run96 : Option (Grid 12) := box30328_8_gram298_run96Rows.map Grid.ofRows
private theorem box30328_8_gram298_run96_eq : (box30328_8_gram298_run64.bind (run row30328Orientation.signs 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b073)) = box30328_8_gram298_run96 := by decide +kernel

private theorem box30328_8_gram298_run : box30328_8_gram294_right.bind (run row30328Orientation.signs 128 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a08670a0b5b0a58073a372b0526052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_8_gram298_run96 :=
  run_from_eq row30328Orientation.signs 32 96 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a08670a0b5b0a58073a372b0526052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_8_gram298_run0_eq (run_from_eq row30328Orientation.signs 32 64 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172 box30328_8_gram298_run32_eq (run_from_eq row30328Orientation.signs 32 32 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5 box30328_8_gram298_run64_eq (box30328_8_gram298_run96_eq)))

def box30328_8_gram298 : Tree 12 := .close 128 0x82767685728586758275876572638732653232a0873063b8a3b753b782b6a2b5867363728052a051b2a072a032a0b31063b8a3b782b6a2b5b1a5a1758673b07382536372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5a175b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a08670a0b5b0a58073a372b0526052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75
private theorem box30328_8_gram298_checked : box30328_8_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram298_run (by decide +kernel)

def box30328_8_gram294 : Tree 12 := .split 3 0xa372327072a0 5 7 (-138080568547050) box30328_8_gram295 box30328_8_gram298
private theorem box30328_8_gram294_checked : box30328_8_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram293_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram294_run box30328_8_gram294_left_eq box30328_8_gram294_right_eq box30328_8_gram295_checked box30328_8_gram298_checked

private def box30328_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram293_right.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a26572a372a17272a032a071307120a0b5b0a531a2a37272a032a0a370a120b0a7a0b5b0a5b075a07380737230))).map Grid.toRows)
private def box30328_8_gram299_run0 : Option (Grid 12) := box30328_8_gram299_run0Rows.map Grid.ofRows
private theorem box30328_8_gram299_run0_eq : (box30328_8_gram293_right.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a26572a372a17272a032a071307120a0b5b0a531a2a37272a032a0a370a120b0a7a0b5b0a5b075a07380737230)) = box30328_8_gram299_run0 := by decide +kernel

private def box30328_8_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram299_run0.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a051))).map Grid.toRows)
private def box30328_8_gram299_run32 : Option (Grid 12) := box30328_8_gram299_run32Rows.map Grid.ofRows
private theorem box30328_8_gram299_run32_eq : (box30328_8_gram299_run0.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a051)) = box30328_8_gram299_run32 := by decide +kernel

private def box30328_8_gram299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram299_run32.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271))).map Grid.toRows)
private def box30328_8_gram299_run64 : Option (Grid 12) := box30328_8_gram299_run64Rows.map Grid.ofRows
private theorem box30328_8_gram299_run64_eq : (box30328_8_gram299_run32.bind (run row30328Orientation.signs 32 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271)) = box30328_8_gram299_run64 := by decide +kernel

private def box30328_8_gram299_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram299_run64.bind (run row30328Orientation.signs 3 0x7063605263b8))).map Grid.toRows)
private def box30328_8_gram299_run96 : Option (Grid 12) := box30328_8_gram299_run96Rows.map Grid.ofRows
private theorem box30328_8_gram299_run96_eq : (box30328_8_gram299_run64.bind (run row30328Orientation.signs 3 0x7063605263b8)) = box30328_8_gram299_run96 := by decide +kernel

private theorem box30328_8_gram299_run : box30328_8_gram293_right.bind (run row30328Orientation.signs 99 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a26572a372a17272a032a071307120a0b5b0a531a2a37272a032a0a370a120b0a7a0b5b0a5b075a07380737230) = box30328_8_gram299_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a26572a372a17272a032a071307120a0b5b0a531a2a37272a032a0a370a120b0a7a0b5b0a5b075a07380737230 box30328_8_gram299_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a051 box30328_8_gram299_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271 box30328_8_gram299_run64_eq (box30328_8_gram299_run96_eq)))

def box30328_8_gram299 : Tree 12 := .close 99 0x7063605263b8b376658386a065a053a0a850a83063b8b37680526052a05163b882b6b3768253a3726372a17286a065a053a072a032a082308073a853a6726572a3726052b271a05187b065a053a072a032a071a5b0a5a873a372a1726052a05172a032a07130531071a5a1723172a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a26572a372a17272a032a071307120a0b5b0a531a2a37272a032a0a370a120b0a7a0b5b0a5b075a07380737230
private theorem box30328_8_gram299_checked : box30328_8_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram299_run (by decide +kernel)

def box30328_8_gram293 : Tree 12 := .split 3 0xb052b2512150 0 7 (135120817922785) box30328_8_gram294 box30328_8_gram299
private theorem box30328_8_gram293_checked : box30328_8_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram293_run box30328_8_gram293_left_eq box30328_8_gram293_right_eq box30328_8_gram294_checked box30328_8_gram299_checked

private def box30328_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram292_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_8_gram300_run0 : Option (Grid 12) := box30328_8_gram300_run0Rows.map Grid.ofRows
private theorem box30328_8_gram300_run0_eq : (box30328_8_gram292_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_8_gram300_run0 := by decide +kernel

private theorem box30328_8_gram300_run : box30328_8_gram292_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_8_gram300_run0 :=
  box30328_8_gram300_run0_eq

private def box30328_8_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram300_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram300_left : Option (Grid 12) := box30328_8_gram300_leftRows.map Grid.ofRows
private theorem box30328_8_gram300_left_eq : splitChild? row30328Orientation.signs box30328_8_gram300_run0 0 0 0 7 (135120817922785) false = box30328_8_gram300_left := by decide +kernel

private def box30328_8_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram300_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram300_right : Option (Grid 12) := box30328_8_gram300_rightRows.map Grid.ofRows
private theorem box30328_8_gram300_right_eq : splitChild? row30328Orientation.signs box30328_8_gram300_run0 0 0 0 7 (135120817922785) true = box30328_8_gram300_right := by decide +kernel

private def box30328_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram300_left.bind (run row30328Orientation.signs 20 0xa0b571a5b0a5a372a172607232a071303120a37272a032a0a0b5b0a5a3727120b0a772a032707250))).map Grid.toRows)
private def box30328_8_gram301_run0 : Option (Grid 12) := box30328_8_gram301_run0Rows.map Grid.ofRows
private theorem box30328_8_gram301_run0_eq : (box30328_8_gram300_left.bind (run row30328Orientation.signs 20 0xa0b571a5b0a5a372a172607232a071303120a37272a032a0a0b5b0a5a3727120b0a772a032707250)) = box30328_8_gram301_run0 := by decide +kernel

private theorem box30328_8_gram301_run : box30328_8_gram300_left.bind (run row30328Orientation.signs 20 0xa0b571a5b0a5a372a172607232a071303120a37272a032a0a0b5b0a5a3727120b0a772a032707250) = box30328_8_gram301_run0 :=
  box30328_8_gram301_run0_eq

private def box30328_8_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram301_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram301_left : Option (Grid 12) := box30328_8_gram301_leftRows.map Grid.ofRows
private theorem box30328_8_gram301_left_eq : splitChild? row30328Orientation.signs box30328_8_gram301_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram301_left := by decide +kernel

private def box30328_8_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram301_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram301_right : Option (Grid 12) := box30328_8_gram301_rightRows.map Grid.ofRows
private theorem box30328_8_gram301_right_eq : splitChild? row30328Orientation.signs box30328_8_gram301_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram301_right := by decide +kernel

private def box30328_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram301_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram302_run0 : Option (Grid 12) := box30328_8_gram302_run0Rows.map Grid.ofRows
private theorem box30328_8_gram302_run0_eq : (box30328_8_gram301_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram302_run0 := by decide +kernel

private theorem box30328_8_gram302_run : box30328_8_gram301_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram302_run0 :=
  box30328_8_gram302_run0_eq

def box30328_8_gram302 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram302_checked : box30328_8_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram302_run (by decide +kernel)

private def box30328_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram301_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b882b6a2b572b5a0b586738073a853b3a2a372637287b0b2a072a032a0531063b8a8b7b3a7b0a7b376a0b5b0a5ba758675b075a075a3726372317232a06520))).map Grid.toRows)
private def box30328_8_gram303_run0 : Option (Grid 12) := box30328_8_gram303_run0Rows.map Grid.ofRows
private theorem box30328_8_gram303_run0_eq : (box30328_8_gram301_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b882b6a2b572b5a0b586738073a853b3a2a372637287b0b2a072a032a0531063b8a8b7b3a7b0a7b376a0b5b0a5ba758675b075a075a3726372317232a06520)) = box30328_8_gram303_run0 := by decide +kernel

private def box30328_8_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram303_run0.bind (run row30328Orientation.signs 11 0x852082b68673807363728762805282a072a032a08670))).map Grid.toRows)
private def box30328_8_gram303_run32 : Option (Grid 12) := box30328_8_gram303_run32Rows.map Grid.ofRows
private theorem box30328_8_gram303_run32_eq : (box30328_8_gram303_run0.bind (run row30328Orientation.signs 11 0x852082b68673807363728762805282a072a032a08670)) = box30328_8_gram303_run32 := by decide +kernel

private theorem box30328_8_gram303_run : box30328_8_gram301_right.bind (run row30328Orientation.signs 43 0x852082b68673807363728762805282a072a032a0867063b882b6a2b572b5a0b586738073a853b3a2a372637287b0b2a072a032a0531063b8a8b7b3a7b0a7b376a0b5b0a5ba758675b075a075a3726372317232a06520) = box30328_8_gram303_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082b68673807363728762805282a072a032a0867063b882b6a2b572b5a0b586738073a853b3a2a372637287b0b2a072a032a0531063b8a8b7b3a7b0a7b376a0b5b0a5ba758675b075a075a3726372317232a06520 box30328_8_gram303_run0_eq (box30328_8_gram303_run32_eq)

def box30328_8_gram303 : Tree 12 := .close 43 0x852082b68673807363728762805282a072a032a0867063b882b6a2b572b5a0b586738073a853b3a2a372637287b0b2a072a032a0531063b8a8b7b3a7b0a7b376a0b5b0a5ba758675b075a075a3726372317232a06520
private theorem box30328_8_gram303_checked : box30328_8_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram303_run (by decide +kernel)

def box30328_8_gram301 : Tree 12 := .split 20 0xa0b571a5b0a5a372a172607232a071303120a37272a032a0a0b5b0a5a3727120b0a772a032707250 5 7 (-138080568547050) box30328_8_gram302 box30328_8_gram303
private theorem box30328_8_gram301_checked : box30328_8_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram301_run box30328_8_gram301_left_eq box30328_8_gram301_right_eq box30328_8_gram302_checked box30328_8_gram303_checked

private def box30328_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram300_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram304_run0 : Option (Grid 12) := box30328_8_gram304_run0Rows.map Grid.ofRows
private theorem box30328_8_gram304_run0_eq : (box30328_8_gram300_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram304_run0 := by decide +kernel

private theorem box30328_8_gram304_run : box30328_8_gram300_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram304_run0 :=
  box30328_8_gram304_run0_eq

def box30328_8_gram304 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram304_checked : box30328_8_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram300_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram304_run (by decide +kernel)

def box30328_8_gram300 : Tree 12 := .split 1 0x2150 0 7 (135120817922785) box30328_8_gram301 box30328_8_gram304
private theorem box30328_8_gram300_checked : box30328_8_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram292_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram300_run box30328_8_gram300_left_eq box30328_8_gram300_right_eq box30328_8_gram301_checked box30328_8_gram304_checked

def box30328_8_gram292 : Tree 12 := .split 1 0xba75 0 5 (182007169120735) box30328_8_gram293 box30328_8_gram300
private theorem box30328_8_gram292_checked : box30328_8_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram290_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram292_run box30328_8_gram292_left_eq box30328_8_gram292_right_eq box30328_8_gram293_checked box30328_8_gram300_checked

def box30328_8_gram290 : Tree 12 := .split 0 0x0 5 7 (-160537160604604) box30328_8_gram291 box30328_8_gram292
private theorem box30328_8_gram290_checked : box30328_8_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram289_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram290_run box30328_8_gram290_left_eq box30328_8_gram290_right_eq box30328_8_gram291_checked box30328_8_gram292_checked

private def box30328_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram289_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram305_run0 : Option (Grid 12) := box30328_8_gram305_run0Rows.map Grid.ofRows
private theorem box30328_8_gram305_run0_eq : (box30328_8_gram289_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram305_run0 := by decide +kernel

private theorem box30328_8_gram305_run : box30328_8_gram289_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram305_run0 :=
  box30328_8_gram305_run0_eq

def box30328_8_gram305 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram305_checked : box30328_8_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram305_run (by decide +kernel)

def box30328_8_gram289 : Tree 12 := .split 1 0xa052 0 7 (158563993521760) box30328_8_gram290 box30328_8_gram305
theorem box30328_8_gram289_checked : box30328_8_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram289_run box30328_8_gram289_left_eq box30328_8_gram289_right_eq box30328_8_gram290_checked box30328_8_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
