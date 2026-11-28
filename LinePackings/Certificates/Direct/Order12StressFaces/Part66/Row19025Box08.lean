module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19025_8_start : Option (Grid 12) := box19025_8_startRows.map Grid.ofRows
private theorem box19025_8_start_eq : (some (angleStart row19025Pattern row19025Cuts (206743370393976, 207112806300908))) = box19025_8_start := by decide +kernel

private def box19025_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210))).map Grid.toRows)
private def box19025_8_gram0_run0 : Option (Grid 12) := box19025_8_gram0_run0Rows.map Grid.ofRows
private theorem box19025_8_gram0_run0_eq : (box19025_8_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210)) = box19025_8_gram0_run0 := by decide +kernel

private theorem box19025_8_gram0_run : box19025_8_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210) = box19025_8_gram0_run0 :=
  box19025_8_gram0_run0_eq

private def box19025_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram0_run0 0 0 3 10 (-107101811532511) false).map Grid.toRows)
private def box19025_8_gram0_left : Option (Grid 12) := box19025_8_gram0_leftRows.map Grid.ofRows
private theorem box19025_8_gram0_left_eq : splitChild? row19025Orientation.signs box19025_8_gram0_run0 0 0 3 10 (-107101811532511) false = box19025_8_gram0_left := by decide +kernel

private def box19025_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram0_run0 0 0 3 10 (-107101811532511) true).map Grid.toRows)
private def box19025_8_gram0_right : Option (Grid 12) := box19025_8_gram0_rightRows.map Grid.ofRows
private theorem box19025_8_gram0_right_eq : splitChild? row19025Orientation.signs box19025_8_gram0_run0 0 0 3 10 (-107101811532511) true = box19025_8_gram0_right := by decide +kernel

private def box19025_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132))).map Grid.toRows)
private def box19025_8_gram1_run0 : Option (Grid 12) := box19025_8_gram1_run0Rows.map Grid.ofRows
private theorem box19025_8_gram1_run0_eq : (box19025_8_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132)) = box19025_8_gram1_run0 := by decide +kernel

private theorem box19025_8_gram1_run : box19025_8_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132) = box19025_8_gram1_run0 :=
  box19025_8_gram1_run0_eq

def box19025_8_gram1 : Tree 12 := .close 9 0x52b3b253b352b2313210b3a721a5ba53a132
private theorem box19025_8_gram1_checked : box19025_8_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_8_gram1_run (by decide +kernel)

private def box19025_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram0_right.bind (run row19025Orientation.signs 18 0x605250218230213032102153a15221303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19025_8_gram2_run0 : Option (Grid 12) := box19025_8_gram2_run0Rows.map Grid.ofRows
private theorem box19025_8_gram2_run0_eq : (box19025_8_gram0_right.bind (run row19025Orientation.signs 18 0x605250218230213032102153a15221303210215321303210215321303210215321303210)) = box19025_8_gram2_run0 := by decide +kernel

private theorem box19025_8_gram2_run : box19025_8_gram0_right.bind (run row19025Orientation.signs 18 0x605250218230213032102153a15221303210215321303210215321303210215321303210) = box19025_8_gram2_run0 :=
  box19025_8_gram2_run0_eq

private def box19025_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram2_run0 0 0 1 10 (128326820408418) false).map Grid.toRows)
private def box19025_8_gram2_left : Option (Grid 12) := box19025_8_gram2_leftRows.map Grid.ofRows
private theorem box19025_8_gram2_left_eq : splitChild? row19025Orientation.signs box19025_8_gram2_run0 0 0 1 10 (128326820408418) false = box19025_8_gram2_left := by decide +kernel

private def box19025_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram2_run0 0 0 1 10 (128326820408418) true).map Grid.toRows)
private def box19025_8_gram2_right : Option (Grid 12) := box19025_8_gram2_rightRows.map Grid.ofRows
private theorem box19025_8_gram2_right_eq : splitChild? row19025Orientation.signs box19025_8_gram2_run0 0 0 1 10 (128326820408418) true = box19025_8_gram2_right := by decide +kernel

private def box19025_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram2_left.bind (run row19025Orientation.signs 29 0x21a5a2b3ba73b352ba32b2a1a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5))).map Grid.toRows)
private def box19025_8_gram3_run0 : Option (Grid 12) := box19025_8_gram3_run0Rows.map Grid.ofRows
private theorem box19025_8_gram3_run0_eq : (box19025_8_gram2_left.bind (run row19025Orientation.signs 29 0x21a5a2b3ba73b352ba32b2a1a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5)) = box19025_8_gram3_run0 := by decide +kernel

private theorem box19025_8_gram3_run : box19025_8_gram2_left.bind (run row19025Orientation.signs 29 0x21a5a2b3ba73b352ba32b2a1a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5) = box19025_8_gram3_run0 :=
  box19025_8_gram3_run0_eq

def box19025_8_gram3 : Tree 12 := .close 29 0x21a5a2b3ba73b352ba32b2a1a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5
private theorem box19025_8_gram3_checked : box19025_8_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_8_gram3_run (by decide +kernel)

private def box19025_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051))).map Grid.toRows)
private def box19025_8_gram4_run0 : Option (Grid 12) := box19025_8_gram4_run0Rows.map Grid.ofRows
private theorem box19025_8_gram4_run0_eq : (box19025_8_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051)) = box19025_8_gram4_run0 := by decide +kernel

private theorem box19025_8_gram4_run : box19025_8_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051) = box19025_8_gram4_run0 :=
  box19025_8_gram4_run0_eq

private def box19025_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram4_run0 0 0 3 10 (-64666422965302) false).map Grid.toRows)
private def box19025_8_gram4_left : Option (Grid 12) := box19025_8_gram4_leftRows.map Grid.ofRows
private theorem box19025_8_gram4_left_eq : splitChild? row19025Orientation.signs box19025_8_gram4_run0 0 0 3 10 (-64666422965302) false = box19025_8_gram4_left := by decide +kernel

private def box19025_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram4_run0 0 0 3 10 (-64666422965302) true).map Grid.toRows)
private def box19025_8_gram4_right : Option (Grid 12) := box19025_8_gram4_rightRows.map Grid.ofRows
private theorem box19025_8_gram4_right_eq : splitChild? row19025Orientation.signs box19025_8_gram4_run0 0 0 3 10 (-64666422965302) true = box19025_8_gram4_right := by decide +kernel

private def box19025_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram4_left.bind (run row19025Orientation.signs 32 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a0732153ba32a13275b170b1b310a2b532b5b1a587b3b2a3a183ba73b352b052b031b1a581a5b2a3a183a873b073b35287b1b231b3a7b1a581a570a3a873a853a132))).map Grid.toRows)
private def box19025_8_gram5_run0 : Option (Grid 12) := box19025_8_gram5_run0Rows.map Grid.ofRows
private theorem box19025_8_gram5_run0_eq : (box19025_8_gram4_left.bind (run row19025Orientation.signs 32 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a0732153ba32a13275b170b1b310a2b532b5b1a587b3b2a3a183ba73b352b052b031b1a581a5b2a3a183a873b073b35287b1b231b3a7b1a581a570a3a873a853a132)) = box19025_8_gram5_run0 := by decide +kernel

private def box19025_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram5_run0.bind (run row19025Orientation.signs 17 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a073))).map Grid.toRows)
private def box19025_8_gram5_run32 : Option (Grid 12) := box19025_8_gram5_run32Rows.map Grid.ofRows
private theorem box19025_8_gram5_run32_eq : (box19025_8_gram5_run0.bind (run row19025Orientation.signs 17 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a073)) = box19025_8_gram5_run32 := by decide +kernel

private theorem box19025_8_gram5_run : box19025_8_gram4_left.bind (run row19025Orientation.signs 49 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a0732153ba32a13275b170b1b310a2b532b5b1a587b3b2a3a183ba73b352b052b031b1a581a5b2a3a183a873b073b35287b1b231b3a7b1a581a570a3a873a853a132) = box19025_8_gram5_run32 :=
  run_from_eq row19025Orientation.signs 32 17 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a0732153ba32a13275b170b1b310a2b532b5b1a587b3b2a3a183ba73b352b052b031b1a581a5b2a3a183a873b073b35287b1b231b3a7b1a581a570a3a873a853a132 box19025_8_gram5_run0_eq (box19025_8_gram5_run32_eq)

def box19025_8_gram5 : Tree 12 := .close 49 0x312032a7a2b5ba3272b172a021303210b3a7a2b572b5b1a5b2a370a37583ba73a0732153ba32a13275b170b1b310a2b532b5b1a587b3b2a3a183ba73b352b052b031b1a581a5b2a3a183a873b073b35287b1b231b3a7b1a581a570a3a873a853a132
private theorem box19025_8_gram5_checked : box19025_8_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_8_gram5_run (by decide +kernel)

private def box19025_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram4_right.bind (run row19025Orientation.signs 3 0x825382a3a873))).map Grid.toRows)
private def box19025_8_gram6_run0 : Option (Grid 12) := box19025_8_gram6_run0Rows.map Grid.ofRows
private theorem box19025_8_gram6_run0_eq : (box19025_8_gram4_right.bind (run row19025Orientation.signs 3 0x825382a3a873)) = box19025_8_gram6_run0 := by decide +kernel

private theorem box19025_8_gram6_run : box19025_8_gram4_right.bind (run row19025Orientation.signs 3 0x825382a3a873) = box19025_8_gram6_run0 :=
  box19025_8_gram6_run0_eq

private def box19025_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram6_run0 0 0 1 10 (167719813354663) false).map Grid.toRows)
private def box19025_8_gram6_left : Option (Grid 12) := box19025_8_gram6_leftRows.map Grid.ofRows
private theorem box19025_8_gram6_left_eq : splitChild? row19025Orientation.signs box19025_8_gram6_run0 0 0 1 10 (167719813354663) false = box19025_8_gram6_left := by decide +kernel

private def box19025_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram6_run0 0 0 1 10 (167719813354663) true).map Grid.toRows)
private def box19025_8_gram6_right : Option (Grid 12) := box19025_8_gram6_rightRows.map Grid.ofRows
private theorem box19025_8_gram6_right_eq : splitChild? row19025Orientation.signs box19025_8_gram6_run0 0 0 1 10 (167719813354663) true = box19025_8_gram6_right := by decide +kernel

private def box19025_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram6_left.bind (run row19025Orientation.signs 1 0xa051))).map Grid.toRows)
private def box19025_8_gram7_run0 : Option (Grid 12) := box19025_8_gram7_run0Rows.map Grid.ofRows
private theorem box19025_8_gram7_run0_eq : (box19025_8_gram6_left.bind (run row19025Orientation.signs 1 0xa051)) = box19025_8_gram7_run0 := by decide +kernel

private theorem box19025_8_gram7_run : box19025_8_gram6_left.bind (run row19025Orientation.signs 1 0xa051) = box19025_8_gram7_run0 :=
  box19025_8_gram7_run0_eq

private def box19025_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram7_run0 0 0 3 10 (-43448728681697) false).map Grid.toRows)
private def box19025_8_gram7_left : Option (Grid 12) := box19025_8_gram7_leftRows.map Grid.ofRows
private theorem box19025_8_gram7_left_eq : splitChild? row19025Orientation.signs box19025_8_gram7_run0 0 0 3 10 (-43448728681697) false = box19025_8_gram7_left := by decide +kernel

private def box19025_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram7_run0 0 0 3 10 (-43448728681697) true).map Grid.toRows)
private def box19025_8_gram7_right : Option (Grid 12) := box19025_8_gram7_rightRows.map Grid.ofRows
private theorem box19025_8_gram7_right_eq : splitChild? row19025Orientation.signs box19025_8_gram7_run0 0 0 3 10 (-43448728681697) true = box19025_8_gram7_right := by decide +kernel

private theorem box19025_8_gram8_run : box19025_8_gram7_left.bind (run row19025Orientation.signs 0 0x0) = box19025_8_gram7_left :=
  run_from_zero row19025Orientation.signs 0 box19025_8_gram7_left

private def box19025_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram7_left 0 0 1 10 (148023316881540) false).map Grid.toRows)
private def box19025_8_gram8_left : Option (Grid 12) := box19025_8_gram8_leftRows.map Grid.ofRows
private theorem box19025_8_gram8_left_eq : splitChild? row19025Orientation.signs box19025_8_gram7_left 0 0 1 10 (148023316881540) false = box19025_8_gram8_left := by decide +kernel

private def box19025_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram7_left 0 0 1 10 (148023316881540) true).map Grid.toRows)
private def box19025_8_gram8_right : Option (Grid 12) := box19025_8_gram8_rightRows.map Grid.ofRows
private theorem box19025_8_gram8_right_eq : splitChild? row19025Orientation.signs box19025_8_gram7_left 0 0 1 10 (148023316881540) true = box19025_8_gram8_right := by decide +kernel

private def box19025_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram8_left.bind (run row19025Orientation.signs 32 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8b3a7a2b5b1a5b2a372a3ba73b352b052b03172a0867021303210b3a787b3b2a370a36052a051ba21502121303210b3a7b0a7b1a521a570a3b352b2a1a051ba21))).map Grid.toRows)
private def box19025_8_gram9_run0 : Option (Grid 12) := box19025_8_gram9_run0Rows.map Grid.ofRows
private theorem box19025_8_gram9_run0_eq : (box19025_8_gram8_left.bind (run row19025Orientation.signs 32 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8b3a7a2b5b1a5b2a372a3ba73b352b052b03172a0867021303210b3a787b3b2a370a36052a051ba21502121303210b3a7b0a7b1a521a570a3b352b2a1a051ba21)) = box19025_8_gram9_run0 := by decide +kernel

private def box19025_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram9_run0.bind (run row19025Orientation.signs 14 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8))).map Grid.toRows)
private def box19025_8_gram9_run32 : Option (Grid 12) := box19025_8_gram9_run32Rows.map Grid.ofRows
private theorem box19025_8_gram9_run32_eq : (box19025_8_gram9_run0.bind (run row19025Orientation.signs 14 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8)) = box19025_8_gram9_run32 := by decide +kernel

private theorem box19025_8_gram9_run : box19025_8_gram8_left.bind (run row19025Orientation.signs 46 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8b3a7a2b5b1a5b2a372a3ba73b352b052b03172a0867021303210b3a787b3b2a370a36052a051ba21502121303210b3a7b0a7b1a521a570a3b352b2a1a051ba21) = box19025_8_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 14 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8b3a7a2b5b1a5b2a372a3ba73b352b052b03172a0867021303210b3a787b3b2a370a36052a051ba21502121303210b3a7b0a7b1a521a570a3b352b2a1a051ba21 box19025_8_gram9_run0_eq (box19025_8_gram9_run32_eq)

def box19025_8_gram9 : Tree 12 := .close 46 0x312032b8b3a782b621a5ba738673b2638253637272b1b310321063b8b3a7a2b5b1a5b2a372a3ba73b352b052b03172a0867021303210b3a787b3b2a370a36052a051ba21502121303210b3a7b0a7b1a521a570a3b352b2a1a051ba21
private theorem box19025_8_gram9_checked : box19025_8_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_8_gram9_run (by decide +kernel)

private def box19025_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram8_right.bind (run row19025Orientation.signs 32 0xb652653263b132a0a28063b8b3a782b686b5a2b561b5b265ba73a873653263b1b31063b887b3b352b052b251b03132a086706170a840b3a761a7b0a7b1a570a3ba71a051a031))).map Grid.toRows)
private def box19025_8_gram10_run0 : Option (Grid 12) := box19025_8_gram10_run0Rows.map Grid.ofRows
private theorem box19025_8_gram10_run0_eq : (box19025_8_gram8_right.bind (run row19025Orientation.signs 32 0xb652653263b132a0a28063b8b3a782b686b5a2b561b5b265ba73a873653263b1b31063b887b3b352b052b251b03132a086706170a840b3a761a7b0a7b1a570a3ba71a051a031)) = box19025_8_gram10_run0 := by decide +kernel

private def box19025_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram10_run0.bind (run row19025Orientation.signs 3 0xb652653263b1))).map Grid.toRows)
private def box19025_8_gram10_run32 : Option (Grid 12) := box19025_8_gram10_run32Rows.map Grid.ofRows
private theorem box19025_8_gram10_run32_eq : (box19025_8_gram10_run0.bind (run row19025Orientation.signs 3 0xb652653263b1)) = box19025_8_gram10_run32 := by decide +kernel

private theorem box19025_8_gram10_run : box19025_8_gram8_right.bind (run row19025Orientation.signs 35 0xb652653263b132a0a28063b8b3a782b686b5a2b561b5b265ba73a873653263b1b31063b887b3b352b052b251b03132a086706170a840b3a761a7b0a7b1a570a3ba71a051a031) = box19025_8_gram10_run32 :=
  run_from_eq row19025Orientation.signs 32 3 0xb652653263b132a0a28063b8b3a782b686b5a2b561b5b265ba73a873653263b1b31063b887b3b352b052b251b03132a086706170a840b3a761a7b0a7b1a570a3ba71a051a031 box19025_8_gram10_run0_eq (box19025_8_gram10_run32_eq)

def box19025_8_gram10 : Tree 12 := .close 35 0xb652653263b132a0a28063b8b3a782b686b5a2b561b5b265ba73a873653263b1b31063b887b3b352b052b251b03132a086706170a840b3a761a7b0a7b1a570a3ba71a051a031
private theorem box19025_8_gram10_checked : box19025_8_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_8_gram10_run (by decide +kernel)

def box19025_8_gram8 : Tree 12 := .split 0 0x0 1 10 (148023316881540) box19025_8_gram9 box19025_8_gram10
private theorem box19025_8_gram8_checked : box19025_8_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_8_gram8_run box19025_8_gram8_left_eq box19025_8_gram8_right_eq box19025_8_gram9_checked box19025_8_gram10_checked

private def box19025_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253))).map Grid.toRows)
private def box19025_8_gram11_run0 : Option (Grid 12) := box19025_8_gram11_run0Rows.map Grid.ofRows
private theorem box19025_8_gram11_run0_eq : (box19025_8_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253)) = box19025_8_gram11_run0 := by decide +kernel

private theorem box19025_8_gram11_run : box19025_8_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253) = box19025_8_gram11_run0 :=
  box19025_8_gram11_run0_eq

private def box19025_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram11_run0 0 0 1 10 (148023316881540) false).map Grid.toRows)
private def box19025_8_gram11_left : Option (Grid 12) := box19025_8_gram11_leftRows.map Grid.ofRows
private theorem box19025_8_gram11_left_eq : splitChild? row19025Orientation.signs box19025_8_gram11_run0 0 0 1 10 (148023316881540) false = box19025_8_gram11_left := by decide +kernel

private def box19025_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_8_gram11_run0 0 0 1 10 (148023316881540) true).map Grid.toRows)
private def box19025_8_gram11_right : Option (Grid 12) := box19025_8_gram11_rightRows.map Grid.ofRows
private theorem box19025_8_gram11_right_eq : splitChild? row19025Orientation.signs box19025_8_gram11_run0 0 0 1 10 (148023316881540) true = box19025_8_gram11_right := by decide +kernel

private def box19025_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram11_left.bind (run row19025Orientation.signs 16 0x10535382853250212130321082b682a321a386a03210a6b721a5b2a1a031ba21))).map Grid.toRows)
private def box19025_8_gram12_run0 : Option (Grid 12) := box19025_8_gram12_run0Rows.map Grid.ofRows
private theorem box19025_8_gram12_run0_eq : (box19025_8_gram11_left.bind (run row19025Orientation.signs 16 0x10535382853250212130321082b682a321a386a03210a6b721a5b2a1a031ba21)) = box19025_8_gram12_run0 := by decide +kernel

private theorem box19025_8_gram12_run : box19025_8_gram11_left.bind (run row19025Orientation.signs 16 0x10535382853250212130321082b682a321a386a03210a6b721a5b2a1a031ba21) = box19025_8_gram12_run0 :=
  box19025_8_gram12_run0_eq

def box19025_8_gram12 : Tree 12 := .close 16 0x10535382853250212130321082b682a321a386a03210a6b721a5b2a1a031ba21
private theorem box19025_8_gram12_checked : box19025_8_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_8_gram12_run (by decide +kernel)

private def box19025_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram11_right.bind (run row19025Orientation.signs 32 0x853232a032a882b686a3a2536372a83272b1b251a051502132a0213063b882b672a3a2532153b35286a032a0a8406052b251a0515021213065a3a2532153637232a0a6b7b3a7b1a5ba71a051))).map Grid.toRows)
private def box19025_8_gram13_run0 : Option (Grid 12) := box19025_8_gram13_run0Rows.map Grid.ofRows
private theorem box19025_8_gram13_run0_eq : (box19025_8_gram11_right.bind (run row19025Orientation.signs 32 0x853232a032a882b686a3a2536372a83272b1b251a051502132a0213063b882b672a3a2532153b35286a032a0a8406052b251a0515021213065a3a2532153637232a0a6b7b3a7b1a5ba71a051)) = box19025_8_gram13_run0 := by decide +kernel

private def box19025_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram13_run0.bind (run row19025Orientation.signs 6 0x853232a032a882b686a3a253))).map Grid.toRows)
private def box19025_8_gram13_run32 : Option (Grid 12) := box19025_8_gram13_run32Rows.map Grid.ofRows
private theorem box19025_8_gram13_run32_eq : (box19025_8_gram13_run0.bind (run row19025Orientation.signs 6 0x853232a032a882b686a3a253)) = box19025_8_gram13_run32 := by decide +kernel

private theorem box19025_8_gram13_run : box19025_8_gram11_right.bind (run row19025Orientation.signs 38 0x853232a032a882b686a3a2536372a83272b1b251a051502132a0213063b882b672a3a2532153b35286a032a0a8406052b251a0515021213065a3a2532153637232a0a6b7b3a7b1a5ba71a051) = box19025_8_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 6 0x853232a032a882b686a3a2536372a83272b1b251a051502132a0213063b882b672a3a2532153b35286a032a0a8406052b251a0515021213065a3a2532153637232a0a6b7b3a7b1a5ba71a051 box19025_8_gram13_run0_eq (box19025_8_gram13_run32_eq)

def box19025_8_gram13 : Tree 12 := .close 38 0x853232a032a882b686a3a2536372a83272b1b251a051502132a0213063b882b672a3a2532153b35286a032a0a8406052b251a0515021213065a3a2532153637232a0a6b7b3a7b1a5ba71a051
private theorem box19025_8_gram13_checked : box19025_8_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_8_gram13_run (by decide +kernel)

def box19025_8_gram11 : Tree 12 := .split 4 0xa85372a3a873a253 1 10 (148023316881540) box19025_8_gram12 box19025_8_gram13
private theorem box19025_8_gram11_checked : box19025_8_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_8_gram11_run box19025_8_gram11_left_eq box19025_8_gram11_right_eq box19025_8_gram12_checked box19025_8_gram13_checked

def box19025_8_gram7 : Tree 12 := .split 1 0xa051 3 10 (-43448728681697) box19025_8_gram8 box19025_8_gram11
private theorem box19025_8_gram7_checked : box19025_8_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_8_gram7_run box19025_8_gram7_left_eq box19025_8_gram7_right_eq box19025_8_gram8_checked box19025_8_gram11_checked

private def box19025_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_8_gram6_right.bind (run row19025Orientation.signs 18 0x805282b6b2658653653263b886a065a363a260a2a6b7b3a763a7b3a5ba71a351a051a031))).map Grid.toRows)
private def box19025_8_gram14_run0 : Option (Grid 12) := box19025_8_gram14_run0Rows.map Grid.ofRows
private theorem box19025_8_gram14_run0_eq : (box19025_8_gram6_right.bind (run row19025Orientation.signs 18 0x805282b6b2658653653263b886a065a363a260a2a6b7b3a763a7b3a5ba71a351a051a031)) = box19025_8_gram14_run0 := by decide +kernel

private theorem box19025_8_gram14_run : box19025_8_gram6_right.bind (run row19025Orientation.signs 18 0x805282b6b2658653653263b886a065a363a260a2a6b7b3a763a7b3a5ba71a351a051a031) = box19025_8_gram14_run0 :=
  box19025_8_gram14_run0_eq

def box19025_8_gram14 : Tree 12 := .close 18 0x805282b6b2658653653263b886a065a363a260a2a6b7b3a763a7b3a5ba71a351a051a031
private theorem box19025_8_gram14_checked : box19025_8_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_8_gram14_run (by decide +kernel)

def box19025_8_gram6 : Tree 12 := .split 3 0x825382a3a873 1 10 (167719813354663) box19025_8_gram7 box19025_8_gram14
private theorem box19025_8_gram6_checked : box19025_8_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_8_gram6_run box19025_8_gram6_left_eq box19025_8_gram6_right_eq box19025_8_gram7_checked box19025_8_gram14_checked

def box19025_8_gram4 : Tree 12 := .split 2 0xba71a051 3 10 (-64666422965302) box19025_8_gram5 box19025_8_gram6
private theorem box19025_8_gram4_checked : box19025_8_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_8_gram4_run box19025_8_gram4_left_eq box19025_8_gram4_right_eq box19025_8_gram5_checked box19025_8_gram6_checked

def box19025_8_gram2 : Tree 12 := .split 18 0x605250218230213032102153a15221303210215321303210215321303210215321303210 1 10 (128326820408418) box19025_8_gram3 box19025_8_gram4
private theorem box19025_8_gram2_checked : box19025_8_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_8_gram2_run box19025_8_gram2_left_eq box19025_8_gram2_right_eq box19025_8_gram3_checked box19025_8_gram4_checked

def box19025_8_gram0 : Tree 12 := .split 10 0x215321303210215321303210a853215321303210 3 10 (-107101811532511) box19025_8_gram1 box19025_8_gram2
private theorem box19025_8_gram0_checked : box19025_8_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_8_start = true :=
  Tree.checkToFrom_split_eq box19025_8_gram0_run box19025_8_gram0_left_eq box19025_8_gram0_right_eq box19025_8_gram1_checked box19025_8_gram2_checked

def box19025_8 : CoherenceTree 12 := .box box19025_8_gram0

theorem box19025_8_checked : box19025_8.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19025_8_gram0)
    box19025_8_start_eq box19025_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
