module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram2_left.bind (run row27970Orientation.signs 5 0x97b898b1b78198b3b183))).map Grid.toRows)
private def box27970_12_gram3_run0 : Option (Grid 12) := box27970_12_gram3_run0Rows.map Grid.ofRows
private theorem box27970_12_gram3_run0_eq : (box27970_12_gram2_left.bind (run row27970Orientation.signs 5 0x97b898b1b78198b3b183)) = box27970_12_gram3_run0 := by decide +kernel

private theorem box27970_12_gram3_run : box27970_12_gram2_left.bind (run row27970Orientation.signs 5 0x97b898b1b78198b3b183) = box27970_12_gram3_run0 :=
  box27970_12_gram3_run0_eq

private def box27970_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram3_run0 0 0 3 11 (-185840251373118) false).map Grid.toRows)
private def box27970_12_gram3_left : Option (Grid 12) := box27970_12_gram3_leftRows.map Grid.ofRows
private theorem box27970_12_gram3_left_eq : splitChild? row27970Orientation.signs box27970_12_gram3_run0 0 0 3 11 (-185840251373118) false = box27970_12_gram3_left := by decide +kernel

private def box27970_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram3_run0 0 0 3 11 (-185840251373118) true).map Grid.toRows)
private def box27970_12_gram3_right : Option (Grid 12) := box27970_12_gram3_rightRows.map Grid.ofRows
private theorem box27970_12_gram3_right_eq : splitChild? row27970Orientation.signs box27970_12_gram3_run0 0 0 3 11 (-185840251373118) true = box27970_12_gram3_right := by decide +kernel

private def box27970_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_12_gram4_run0 : Option (Grid 12) := box27970_12_gram4_run0Rows.map Grid.ofRows
private theorem box27970_12_gram4_run0_eq : (box27970_12_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_12_gram4_run0 := by decide +kernel

private theorem box27970_12_gram4_run : box27970_12_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_12_gram4_run0 :=
  box27970_12_gram4_run0_eq

def box27970_12_gram4 : Tree 12 := .close 1 0xb031
private theorem box27970_12_gram4_checked : box27970_12_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram4_run (by decide +kernel)

private def box27970_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram3_right.bind (run row27970Orientation.signs 4 0x8091978198b391b3))).map Grid.toRows)
private def box27970_12_gram5_run0 : Option (Grid 12) := box27970_12_gram5_run0Rows.map Grid.ofRows
private theorem box27970_12_gram5_run0_eq : (box27970_12_gram3_right.bind (run row27970Orientation.signs 4 0x8091978198b391b3)) = box27970_12_gram5_run0 := by decide +kernel

private theorem box27970_12_gram5_run : box27970_12_gram3_right.bind (run row27970Orientation.signs 4 0x8091978198b391b3) = box27970_12_gram5_run0 :=
  box27970_12_gram5_run0_eq

private def box27970_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram5_run0 0 0 1 11 (44255819257077) false).map Grid.toRows)
private def box27970_12_gram5_left : Option (Grid 12) := box27970_12_gram5_leftRows.map Grid.ofRows
private theorem box27970_12_gram5_left_eq : splitChild? row27970Orientation.signs box27970_12_gram5_run0 0 0 1 11 (44255819257077) false = box27970_12_gram5_left := by decide +kernel

private def box27970_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram5_run0 0 0 1 11 (44255819257077) true).map Grid.toRows)
private def box27970_12_gram5_right : Option (Grid 12) := box27970_12_gram5_rightRows.map Grid.ofRows
private theorem box27970_12_gram5_right_eq : splitChild? row27970Orientation.signs box27970_12_gram5_run0 0 0 1 11 (44255819257077) true = box27970_12_gram5_right := by decide +kernel

private def box27970_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram5_left.bind (run row27970Orientation.signs 26 0x63b996a561b465b364b163b996a565b363b996a565b361b363b996a565b363b996a565b363b996a565b363b992b7a39553b1b451))).map Grid.toRows)
private def box27970_12_gram6_run0 : Option (Grid 12) := box27970_12_gram6_run0Rows.map Grid.ofRows
private theorem box27970_12_gram6_run0_eq : (box27970_12_gram5_left.bind (run row27970Orientation.signs 26 0x63b996a561b465b364b163b996a565b363b996a565b361b363b996a565b363b996a565b363b996a565b363b992b7a39553b1b451)) = box27970_12_gram6_run0 := by decide +kernel

private theorem box27970_12_gram6_run : box27970_12_gram5_left.bind (run row27970Orientation.signs 26 0x63b996a561b465b364b163b996a565b363b996a565b361b363b996a565b363b996a565b363b996a565b363b992b7a39553b1b451) = box27970_12_gram6_run0 :=
  box27970_12_gram6_run0_eq

private def box27970_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram6_run0 0 0 3 11 (-174465102095357) false).map Grid.toRows)
private def box27970_12_gram6_left : Option (Grid 12) := box27970_12_gram6_leftRows.map Grid.ofRows
private theorem box27970_12_gram6_left_eq : splitChild? row27970Orientation.signs box27970_12_gram6_run0 0 0 3 11 (-174465102095357) false = box27970_12_gram6_left := by decide +kernel

private def box27970_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram6_run0 0 0 3 11 (-174465102095357) true).map Grid.toRows)
private def box27970_12_gram6_right : Option (Grid 12) := box27970_12_gram6_rightRows.map Grid.ofRows
private theorem box27970_12_gram6_right_eq : splitChild? row27970Orientation.signs box27970_12_gram6_run0 0 0 3 11 (-174465102095357) true = box27970_12_gram6_right := by decide +kernel

private def box27970_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram6_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_12_gram7_run0 : Option (Grid 12) := box27970_12_gram7_run0Rows.map Grid.ofRows
private theorem box27970_12_gram7_run0_eq : (box27970_12_gram6_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_12_gram7_run0 := by decide +kernel

private theorem box27970_12_gram7_run : box27970_12_gram6_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_12_gram7_run0 :=
  box27970_12_gram7_run0_eq

def box27970_12_gram7 : Tree 12 := .close 1 0xb031
private theorem box27970_12_gram7_checked : box27970_12_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram7_run (by decide +kernel)

private def box27970_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram6_right.bind (run row27970Orientation.signs 32 0x312032b992a69253a2b1b261923121902130321021b692a696a561b465b361b39083ba53a2b192818271b2616451803121303210a3b963b952b6a1b621b696a565b361b381939183ba63b26163b996a598b365b391b361b3ba53))).map Grid.toRows)
private def box27970_12_gram8_run0 : Option (Grid 12) := box27970_12_gram8_run0Rows.map Grid.ofRows
private theorem box27970_12_gram8_run0_eq : (box27970_12_gram6_right.bind (run row27970Orientation.signs 32 0x312032b992a69253a2b1b261923121902130321021b692a696a561b465b361b39083ba53a2b192818271b2616451803121303210a3b963b952b6a1b621b696a565b361b381939183ba63b26163b996a598b365b391b361b3ba53)) = box27970_12_gram8_run0 := by decide +kernel

private def box27970_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram8_run0.bind (run row27970Orientation.signs 13 0x312032b992a69253a2b1b261923121902130321021b692a696a5))).map Grid.toRows)
private def box27970_12_gram8_run32 : Option (Grid 12) := box27970_12_gram8_run32Rows.map Grid.ofRows
private theorem box27970_12_gram8_run32_eq : (box27970_12_gram8_run0.bind (run row27970Orientation.signs 13 0x312032b992a69253a2b1b261923121902130321021b692a696a5)) = box27970_12_gram8_run32 := by decide +kernel

private theorem box27970_12_gram8_run : box27970_12_gram6_right.bind (run row27970Orientation.signs 45 0x312032b992a69253a2b1b261923121902130321021b692a696a561b465b361b39083ba53a2b192818271b2616451803121303210a3b963b952b6a1b621b696a565b361b381939183ba63b26163b996a598b365b391b361b3ba53) = box27970_12_gram8_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x312032b992a69253a2b1b261923121902130321021b692a696a561b465b361b39083ba53a2b192818271b2616451803121303210a3b963b952b6a1b621b696a565b361b381939183ba63b26163b996a598b365b391b361b3ba53 box27970_12_gram8_run0_eq (box27970_12_gram8_run32_eq)

def box27970_12_gram8 : Tree 12 := .close 45 0x312032b992a69253a2b1b261923121902130321021b692a696a561b465b361b39083ba53a2b192818271b2616451803121303210a3b963b952b6a1b621b696a565b361b381939183ba63b26163b996a598b365b391b361b3ba53
private theorem box27970_12_gram8_checked : box27970_12_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram8_run (by decide +kernel)

def box27970_12_gram6 : Tree 12 := .split 26 0x63b996a561b465b364b163b996a565b363b996a565b361b363b996a565b363b996a565b363b996a565b363b992b7a39553b1b451 3 11 (-174465102095357) box27970_12_gram7 box27970_12_gram8
private theorem box27970_12_gram6_checked : box27970_12_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram6_run box27970_12_gram6_left_eq box27970_12_gram6_right_eq box27970_12_gram7_checked box27970_12_gram8_checked

private def box27970_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram5_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_12_gram9_run0 : Option (Grid 12) := box27970_12_gram9_run0Rows.map Grid.ofRows
private theorem box27970_12_gram9_run0_eq : (box27970_12_gram5_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_12_gram9_run0 := by decide +kernel

private theorem box27970_12_gram9_run : box27970_12_gram5_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_12_gram9_run0 :=
  box27970_12_gram9_run0_eq

def box27970_12_gram9 : Tree 12 := .close 1 0xb031
private theorem box27970_12_gram9_checked : box27970_12_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram9_run (by decide +kernel)

def box27970_12_gram5 : Tree 12 := .split 4 0x8091978198b391b3 1 11 (44255819257077) box27970_12_gram6 box27970_12_gram9
private theorem box27970_12_gram5_checked : box27970_12_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram5_run box27970_12_gram5_left_eq box27970_12_gram5_right_eq box27970_12_gram6_checked box27970_12_gram9_checked

def box27970_12_gram3 : Tree 12 := .split 5 0x97b898b1b78198b3b183 3 11 (-185840251373118) box27970_12_gram4 box27970_12_gram5
theorem box27970_12_gram3_checked : box27970_12_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram3_run box27970_12_gram3_left_eq box27970_12_gram3_right_eq box27970_12_gram4_checked box27970_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
