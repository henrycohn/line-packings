module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18972_6_start : Option (Grid 12) := box18972_6_startRows.map Grid.ofRows
private theorem box18972_6_start_eq : (some (angleStart row18972Pattern row18972Cuts (208959985835573, 209329421742506))) = box18972_6_start := by decide +kernel

private def box18972_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_start.bind (run row18972Orientation.signs 22 0xa39721532130321093a7a39721532130321093a7a397215342512130321072a5a17595635471438021303210))).map Grid.toRows)
private def box18972_6_gram0_run0 : Option (Grid 12) := box18972_6_gram0_run0Rows.map Grid.ofRows
private theorem box18972_6_gram0_run0_eq : (box18972_6_start.bind (run row18972Orientation.signs 22 0xa39721532130321093a7a39721532130321093a7a397215342512130321072a5a17595635471438021303210)) = box18972_6_gram0_run0 := by decide +kernel

private theorem box18972_6_gram0_run : box18972_6_start.bind (run row18972Orientation.signs 22 0xa39721532130321093a7a39721532130321093a7a397215342512130321072a5a17595635471438021303210) = box18972_6_gram0_run0 :=
  box18972_6_gram0_run0_eq

private def box18972_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram0_run0 0 0 1 10 (126368803221208) false).map Grid.toRows)
private def box18972_6_gram0_left : Option (Grid 12) := box18972_6_gram0_leftRows.map Grid.ofRows
private theorem box18972_6_gram0_left_eq : splitChild? row18972Orientation.signs box18972_6_gram0_run0 0 0 1 10 (126368803221208) false = box18972_6_gram0_left := by decide +kernel

private def box18972_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram0_run0 0 0 1 10 (126368803221208) true).map Grid.toRows)
private def box18972_6_gram0_right : Option (Grid 12) := box18972_6_gram0_rightRows.map Grid.ofRows
private theorem box18972_6_gram0_right_eq : splitChild? row18972Orientation.signs box18972_6_gram0_run0 0 0 1 10 (126368803221208) true = box18972_6_gram0_right := by decide +kernel

private def box18972_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram0_left.bind (run row18972Orientation.signs 32 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130321093a7a397a152a3212130321093a7a39764757693a1526532a3212130321093a7a397a1524231a3212130321093a7a152a3212130321021a5a15221303210))).map Grid.toRows)
private def box18972_6_gram1_run0 : Option (Grid 12) := box18972_6_gram1_run0Rows.map Grid.ofRows
private theorem box18972_6_gram1_run0_eq : (box18972_6_gram0_left.bind (run row18972Orientation.signs 32 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130321093a7a397a152a3212130321093a7a39764757693a1526532a3212130321093a7a397a1524231a3212130321093a7a152a3212130321021a5a15221303210)) = box18972_6_gram1_run0 := by decide +kernel

private def box18972_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram1_run0.bind (run row18972Orientation.signs 16 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130))).map Grid.toRows)
private def box18972_6_gram1_run32 : Option (Grid 12) := box18972_6_gram1_run32Rows.map Grid.ofRows
private theorem box18972_6_gram1_run32_eq : (box18972_6_gram1_run0.bind (run row18972Orientation.signs 16 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130)) = box18972_6_gram1_run32 := by decide +kernel

private theorem box18972_6_gram1_run : box18972_6_gram0_left.bind (run row18972Orientation.signs 48 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130321093a7a397a152a3212130321093a7a39764757693a1526532a3212130321093a7a397a1524231a3212130321093a7a152a3212130321021a5a15221303210) = box18972_6_gram1_run32 :=
  run_from_eq row18972Orientation.signs 32 16 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130321093a7a397a152a3212130321093a7a39764757693a1526532a3212130321093a7a397a1524231a3212130321093a7a152a3212130321021a5a15221303210 box18972_6_gram1_run0_eq (box18972_6_gram1_run32_eq)

private def box18972_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram1_run32 0 0 3 10 (-86661148596481) false).map Grid.toRows)
private def box18972_6_gram1_left : Option (Grid 12) := box18972_6_gram1_leftRows.map Grid.ofRows
private theorem box18972_6_gram1_left_eq : splitChild? row18972Orientation.signs box18972_6_gram1_run32 0 0 3 10 (-86661148596481) false = box18972_6_gram1_left := by decide +kernel

private def box18972_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram1_run32 0 0 3 10 (-86661148596481) true).map Grid.toRows)
private def box18972_6_gram1_right : Option (Grid 12) := box18972_6_gram1_rightRows.map Grid.ofRows
private theorem box18972_6_gram1_right_eq : splitChild? row18972Orientation.signs box18972_6_gram1_run32 0 0 3 10 (-86661148596481) true = box18972_6_gram1_right := by decide +kernel

private def box18972_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram1_left.bind (run row18972Orientation.signs 11 0x92434392432193a7a397429692a39263427193a772a3))).map Grid.toRows)
private def box18972_6_gram2_run0 : Option (Grid 12) := box18972_6_gram2_run0Rows.map Grid.ofRows
private theorem box18972_6_gram2_run0_eq : (box18972_6_gram1_left.bind (run row18972Orientation.signs 11 0x92434392432193a7a397429692a39263427193a772a3)) = box18972_6_gram2_run0 := by decide +kernel

private theorem box18972_6_gram2_run : box18972_6_gram1_left.bind (run row18972Orientation.signs 11 0x92434392432193a7a397429692a39263427193a772a3) = box18972_6_gram2_run0 :=
  box18972_6_gram2_run0_eq

def box18972_6_gram2 : Tree 12 := .close 11 0x92434392432193a7a397429692a39263427193a772a3
private theorem box18972_6_gram2_checked : box18972_6_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box18972_6_gram2_run (by decide +kernel)

private def box18972_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram1_right.bind (run row18972Orientation.signs 25 0xba41b4214296b1a592a39263b24343a2b342a4326432a132a4b142b1b341b241a321432193a74296b1a592a3a2639263a132))).map Grid.toRows)
private def box18972_6_gram3_run0 : Option (Grid 12) := box18972_6_gram3_run0Rows.map Grid.ofRows
private theorem box18972_6_gram3_run0_eq : (box18972_6_gram1_right.bind (run row18972Orientation.signs 25 0xba41b4214296b1a592a39263b24343a2b342a4326432a132a4b142b1b341b241a321432193a74296b1a592a3a2639263a132)) = box18972_6_gram3_run0 := by decide +kernel

private theorem box18972_6_gram3_run : box18972_6_gram1_right.bind (run row18972Orientation.signs 25 0xba41b4214296b1a592a39263b24343a2b342a4326432a132a4b142b1b341b241a321432193a74296b1a592a3a2639263a132) = box18972_6_gram3_run0 :=
  box18972_6_gram3_run0_eq

def box18972_6_gram3 : Tree 12 := .close 25 0xba41b4214296b1a592a39263b24343a2b342a4326432a132a4b142b1b341b241a321432193a74296b1a592a3a2639263a132
private theorem box18972_6_gram3_checked : box18972_6_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box18972_6_gram3_run (by decide +kernel)

def box18972_6_gram1 : Tree 12 := .split 48 0x93a7a39793a7a39742b1b2a1a3212130321093a7a397b1a57253a152a3212130321093a7a397a152a3212130321093a7a39764757693a1526532a3212130321093a7a397a1524231a3212130321093a7a152a3212130321021a5a15221303210 3 10 (-86661148596481) box18972_6_gram2 box18972_6_gram3
private theorem box18972_6_gram1_checked : box18972_6_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18972_6_gram1_run box18972_6_gram1_left_eq box18972_6_gram1_right_eq box18972_6_gram2_checked box18972_6_gram3_checked

private def box18972_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram0_right.bind (run row18972Orientation.signs 11 0x50212130321021532130321021532130321021533210))).map Grid.toRows)
private def box18972_6_gram4_run0 : Option (Grid 12) := box18972_6_gram4_run0Rows.map Grid.ofRows
private theorem box18972_6_gram4_run0_eq : (box18972_6_gram0_right.bind (run row18972Orientation.signs 11 0x50212130321021532130321021532130321021533210)) = box18972_6_gram4_run0 := by decide +kernel

private theorem box18972_6_gram4_run : box18972_6_gram0_right.bind (run row18972Orientation.signs 11 0x50212130321021532130321021532130321021533210) = box18972_6_gram4_run0 :=
  box18972_6_gram4_run0_eq

private def box18972_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram4_run0 0 0 3 10 (-75067059364603) false).map Grid.toRows)
private def box18972_6_gram4_left : Option (Grid 12) := box18972_6_gram4_leftRows.map Grid.ofRows
private theorem box18972_6_gram4_left_eq : splitChild? row18972Orientation.signs box18972_6_gram4_run0 0 0 3 10 (-75067059364603) false = box18972_6_gram4_left := by decide +kernel

private def box18972_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram4_run0 0 0 3 10 (-75067059364603) true).map Grid.toRows)
private def box18972_6_gram4_right : Option (Grid 12) := box18972_6_gram4_rightRows.map Grid.ofRows
private theorem box18972_6_gram4_right_eq : splitChild? row18972Orientation.signs box18972_6_gram4_run0 0 0 3 10 (-75067059364603) true = box18972_6_gram4_right := by decide +kernel

private def box18972_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram4_left.bind (run row18972Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18972_6_gram5_run0 : Option (Grid 12) := box18972_6_gram5_run0Rows.map Grid.ofRows
private theorem box18972_6_gram5_run0_eq : (box18972_6_gram4_left.bind (run row18972Orientation.signs 1 0xa031)) = box18972_6_gram5_run0 := by decide +kernel

private theorem box18972_6_gram5_run : box18972_6_gram4_left.bind (run row18972Orientation.signs 1 0xa031) = box18972_6_gram5_run0 :=
  box18972_6_gram5_run0_eq

def box18972_6_gram5 : Tree 12 := .close 1 0xa031
private theorem box18972_6_gram5_checked : box18972_6_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box18972_6_gram5_run (by decide +kernel)

private def box18972_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram4_right.bind (run row18972Orientation.signs 6 0x4231937595a343b193a7b3a5))).map Grid.toRows)
private def box18972_6_gram6_run0 : Option (Grid 12) := box18972_6_gram6_run0Rows.map Grid.ofRows
private theorem box18972_6_gram6_run0_eq : (box18972_6_gram4_right.bind (run row18972Orientation.signs 6 0x4231937595a343b193a7b3a5)) = box18972_6_gram6_run0 := by decide +kernel

private theorem box18972_6_gram6_run : box18972_6_gram4_right.bind (run row18972Orientation.signs 6 0x4231937595a343b193a7b3a5) = box18972_6_gram6_run0 :=
  box18972_6_gram6_run0_eq

private def box18972_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram6_run0 0 0 1 10 (164075424840046) false).map Grid.toRows)
private def box18972_6_gram6_left : Option (Grid 12) := box18972_6_gram6_leftRows.map Grid.ofRows
private theorem box18972_6_gram6_left_eq : splitChild? row18972Orientation.signs box18972_6_gram6_run0 0 0 1 10 (164075424840046) false = box18972_6_gram6_left := by decide +kernel

private def box18972_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram6_run0 0 0 1 10 (164075424840046) true).map Grid.toRows)
private def box18972_6_gram6_right : Option (Grid 12) := box18972_6_gram6_rightRows.map Grid.ofRows
private theorem box18972_6_gram6_right_eq : splitChild? row18972Orientation.signs box18972_6_gram6_run0 0 0 1 10 (164075424840046) true = box18972_6_gram6_right := by decide +kernel

private def box18972_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram6_left.bind (run row18972Orientation.signs 5 0xa4b142b1b251b1a542a1))).map Grid.toRows)
private def box18972_6_gram7_run0 : Option (Grid 12) := box18972_6_gram7_run0Rows.map Grid.ofRows
private theorem box18972_6_gram7_run0_eq : (box18972_6_gram6_left.bind (run row18972Orientation.signs 5 0xa4b142b1b251b1a542a1)) = box18972_6_gram7_run0 := by decide +kernel

private theorem box18972_6_gram7_run : box18972_6_gram6_left.bind (run row18972Orientation.signs 5 0xa4b142b1b251b1a542a1) = box18972_6_gram7_run0 :=
  box18972_6_gram7_run0_eq

private def box18972_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram7_run0 0 0 3 10 (-51922710811657) false).map Grid.toRows)
private def box18972_6_gram7_left : Option (Grid 12) := box18972_6_gram7_leftRows.map Grid.ofRows
private theorem box18972_6_gram7_left_eq : splitChild? row18972Orientation.signs box18972_6_gram7_run0 0 0 3 10 (-51922710811657) false = box18972_6_gram7_left := by decide +kernel

private def box18972_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram7_run0 0 0 3 10 (-51922710811657) true).map Grid.toRows)
private def box18972_6_gram7_right : Option (Grid 12) := box18972_6_gram7_rightRows.map Grid.ofRows
private theorem box18972_6_gram7_right_eq : splitChild? row18972Orientation.signs box18972_6_gram7_run0 0 0 3 10 (-51922710811657) true = box18972_6_gram7_right := by decide +kernel

private def box18972_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram7_left.bind (run row18972Orientation.signs 30 0x42b1b2414231b4212130321043a94296b4a521b492a3a4939263543242b1b2414231a42143212130321021b4b241429692a3926343a9649893a798a3))).map Grid.toRows)
private def box18972_6_gram8_run0 : Option (Grid 12) := box18972_6_gram8_run0Rows.map Grid.ofRows
private theorem box18972_6_gram8_run0_eq : (box18972_6_gram7_left.bind (run row18972Orientation.signs 30 0x42b1b2414231b4212130321043a94296b4a521b492a3a4939263543242b1b2414231a42143212130321021b4b241429692a3926343a9649893a798a3)) = box18972_6_gram8_run0 := by decide +kernel

private theorem box18972_6_gram8_run : box18972_6_gram7_left.bind (run row18972Orientation.signs 30 0x42b1b2414231b4212130321043a94296b4a521b492a3a4939263543242b1b2414231a42143212130321021b4b241429692a3926343a9649893a798a3) = box18972_6_gram8_run0 :=
  box18972_6_gram8_run0_eq

def box18972_6_gram8 : Tree 12 := .close 30 0x42b1b2414231b4212130321043a94296b4a521b492a3a4939263543242b1b2414231a42143212130321021b4b241429692a3926343a9649893a798a3
private theorem box18972_6_gram8_checked : box18972_6_gram8.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box18972_6_gram8_run (by decide +kernel)

private def box18972_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram7_right.bind (run row18972Orientation.signs 13 0x95a3a8936498937598a395a393a7b3a5937587a376a395a365a3))).map Grid.toRows)
private def box18972_6_gram9_run0 : Option (Grid 12) := box18972_6_gram9_run0Rows.map Grid.ofRows
private theorem box18972_6_gram9_run0_eq : (box18972_6_gram7_right.bind (run row18972Orientation.signs 13 0x95a3a8936498937598a395a393a7b3a5937587a376a395a365a3)) = box18972_6_gram9_run0 := by decide +kernel

private theorem box18972_6_gram9_run : box18972_6_gram7_right.bind (run row18972Orientation.signs 13 0x95a3a8936498937598a395a393a7b3a5937587a376a395a365a3) = box18972_6_gram9_run0 :=
  box18972_6_gram9_run0_eq

private def box18972_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram9_run0 0 0 1 10 (145222114030627) false).map Grid.toRows)
private def box18972_6_gram9_left : Option (Grid 12) := box18972_6_gram9_leftRows.map Grid.ofRows
private theorem box18972_6_gram9_left_eq : splitChild? row18972Orientation.signs box18972_6_gram9_run0 0 0 1 10 (145222114030627) false = box18972_6_gram9_left := by decide +kernel

private def box18972_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_6_gram9_run0 0 0 1 10 (145222114030627) true).map Grid.toRows)
private def box18972_6_gram9_right : Option (Grid 12) := box18972_6_gram9_rightRows.map Grid.ofRows
private theorem box18972_6_gram9_right_eq : splitChild? row18972Orientation.signs box18972_6_gram9_run0 0 0 1 10 (145222114030627) true = box18972_6_gram9_right := by decide +kernel

private def box18972_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram9_left.bind (run row18972Orientation.signs 32 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a9429661a521a5649592a372a3a2639263a2537253a6326532a43254a1534143212130321043a94296649591b4617492a392636532a4b154a121303210b1a521a5a4b1))).map Grid.toRows)
private def box18972_6_gram10_run0 : Option (Grid 12) := box18972_6_gram10_run0Rows.map Grid.ofRows
private theorem box18972_6_gram10_run0_eq : (box18972_6_gram9_left.bind (run row18972Orientation.signs 32 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a9429661a521a5649592a372a3a2639263a2537253a6326532a43254a1534143212130321043a94296649591b4617492a392636532a4b154a121303210b1a521a5a4b1)) = box18972_6_gram10_run0 := by decide +kernel

private def box18972_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram10_run0.bind (run row18972Orientation.signs 31 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a94296))).map Grid.toRows)
private def box18972_6_gram10_run32 : Option (Grid 12) := box18972_6_gram10_run32Rows.map Grid.ofRows
private theorem box18972_6_gram10_run32_eq : (box18972_6_gram10_run0.bind (run row18972Orientation.signs 31 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a94296)) = box18972_6_gram10_run32 := by decide +kernel

private theorem box18972_6_gram10_run : box18972_6_gram9_left.bind (run row18972Orientation.signs 63 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a9429661a521a5649592a372a3a2639263a2537253a6326532a43254a1534143212130321043a94296649591b4617492a392636532a4b154a121303210b1a521a5a4b1) = box18972_6_gram10_run32 :=
  run_from_eq row18972Orientation.signs 32 31 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a9429661a521a5649592a372a3a2639263a2537253a6326532a43254a1534143212130321043a94296649591b4617492a392636532a4b154a121303210b1a521a5a4b1 box18972_6_gram10_run0_eq (box18972_6_gram10_run32_eq)

def box18972_6_gram10 : Tree 12 := .close 63 0x743242a132617241632143212130321074a972a62196427661a5916591a4617492a39263a25363a26532a4325341724143212130321076a974a964a9429661a521a5649592a372a3a2639263a2537253a6326532a43254a1534143212130321043a94296649591b4617492a392636532a4b154a121303210b1a521a5a4b1
private theorem box18972_6_gram10_checked : box18972_6_gram10.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box18972_6_gram10_run (by decide +kernel)

private def box18972_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram9_right.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a84074a921a6649561848174506254a1a451a051603140315021213074a943a9549661a5649591b46184817421536532a4b143b154a132a074a9b1a581a5a4b1a051))).map Grid.toRows)
private def box18972_6_gram11_run0 : Option (Grid 12) := box18972_6_gram11_run0Rows.map Grid.ofRows
private theorem box18972_6_gram11_run0_eq : (box18972_6_gram9_right.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a84074a921a6649561848174506254a1a451a051603140315021213074a943a9549661a5649591b46184817421536532a4b143b154a132a074a9b1a581a5a4b1a051)) = box18972_6_gram11_run0 := by decide +kernel

private def box18972_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram11_run0.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a840))).map Grid.toRows)
private def box18972_6_gram11_run32 : Option (Grid 12) := box18972_6_gram11_run32Rows.map Grid.ofRows
private theorem box18972_6_gram11_run32_eq : (box18972_6_gram11_run0.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a840)) = box18972_6_gram11_run32 := by decide +kernel

private def box18972_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram11_run32.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3))).map Grid.toRows)
private def box18972_6_gram11_run64 : Option (Grid 12) := box18972_6_gram11_run64Rows.map Grid.ofRows
private theorem box18972_6_gram11_run64_eq : (box18972_6_gram11_run32.bind (run row18972Orientation.signs 32 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3)) = box18972_6_gram11_run64 := by decide +kernel

private def box18972_6_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram11_run64.bind (run row18972Orientation.signs 14 0x816464838163814363a26472437242a17261a6417641724143212130))).map Grid.toRows)
private def box18972_6_gram11_run96 : Option (Grid 12) := box18972_6_gram11_run96Rows.map Grid.ofRows
private theorem box18972_6_gram11_run96_eq : (box18972_6_gram11_run64.bind (run row18972Orientation.signs 14 0x816464838163814363a26472437242a17261a6417641724143212130)) = box18972_6_gram11_run96 := by decide +kernel

private theorem box18972_6_gram11_run : box18972_6_gram9_right.bind (run row18972Orientation.signs 110 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a84074a921a6649561848174506254a1a451a051603140315021213074a943a9549661a5649591b46184817421536532a4b143b154a132a074a9b1a581a5a4b1a051) = box18972_6_gram11_run96 :=
  run_from_eq row18972Orientation.signs 32 78 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a84074a921a6649561848174506254a1a451a051603140315021213074a943a9549661a5649591b46184817421536532a4b143b154a132a074a9b1a581a5a4b1a051 box18972_6_gram11_run0_eq (run_from_eq row18972Orientation.signs 32 46 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a840 box18972_6_gram11_run32_eq (run_from_eq row18972Orientation.signs 32 14 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3 box18972_6_gram11_run64_eq (box18972_6_gram11_run96_eq)))

def box18972_6_gram11 : Tree 12 := .close 110 0x816464838163814363a26472437242a17261a6417641724143212130321074a92196427661a57695649591656174915495a392a372a3a2639263a25372536532a4515341432132a0213076a974a95496429692b5b2a561a5649592a3a263a6326532a451a051502132a0213021a654966184a26350626532a0516031502132a0213021a681a561a564956184817450626532a0516031502132a0a84074a921a6649561848174506254a1a451a051603140315021213074a943a9549661a5649591b46184817421536532a4b143b154a132a074a9b1a581a5a4b1a051
private theorem box18972_6_gram11_checked : box18972_6_gram11.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box18972_6_gram11_run (by decide +kernel)

def box18972_6_gram9 : Tree 12 := .split 13 0x95a3a8936498937598a395a393a7b3a5937587a376a395a365a3 1 10 (145222114030627) box18972_6_gram10 box18972_6_gram11
private theorem box18972_6_gram9_checked : box18972_6_gram9.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box18972_6_gram9_run box18972_6_gram9_left_eq box18972_6_gram9_right_eq box18972_6_gram10_checked box18972_6_gram11_checked

def box18972_6_gram7 : Tree 12 := .split 5 0xa4b142b1b251b1a542a1 3 10 (-51922710811657) box18972_6_gram8 box18972_6_gram9
private theorem box18972_6_gram7_checked : box18972_6_gram7.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box18972_6_gram7_run box18972_6_gram7_left_eq box18972_6_gram7_right_eq box18972_6_gram8_checked box18972_6_gram9_checked

private def box18972_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_6_gram6_right.bind (run row18972Orientation.signs 21 0xa16561946532321091a721a691a5a175619495a375ba649891a791a5937598a395a371a361a3b7a1a351))).map Grid.toRows)
private def box18972_6_gram12_run0 : Option (Grid 12) := box18972_6_gram12_run0Rows.map Grid.ofRows
private theorem box18972_6_gram12_run0_eq : (box18972_6_gram6_right.bind (run row18972Orientation.signs 21 0xa16561946532321091a721a691a5a175619495a375ba649891a791a5937598a395a371a361a3b7a1a351)) = box18972_6_gram12_run0 := by decide +kernel

private theorem box18972_6_gram12_run : box18972_6_gram6_right.bind (run row18972Orientation.signs 21 0xa16561946532321091a721a691a5a175619495a375ba649891a791a5937598a395a371a361a3b7a1a351) = box18972_6_gram12_run0 :=
  box18972_6_gram12_run0_eq

def box18972_6_gram12 : Tree 12 := .close 21 0xa16561946532321091a721a691a5a175619495a375ba649891a791a5937598a395a371a361a3b7a1a351
private theorem box18972_6_gram12_checked : box18972_6_gram12.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box18972_6_gram12_run (by decide +kernel)

def box18972_6_gram6 : Tree 12 := .split 6 0x4231937595a343b193a7b3a5 1 10 (164075424840046) box18972_6_gram7 box18972_6_gram12
private theorem box18972_6_gram6_checked : box18972_6_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box18972_6_gram6_run box18972_6_gram6_left_eq box18972_6_gram6_right_eq box18972_6_gram7_checked box18972_6_gram12_checked

def box18972_6_gram4 : Tree 12 := .split 11 0x50212130321021532130321021532130321021533210 3 10 (-75067059364603) box18972_6_gram5 box18972_6_gram6
private theorem box18972_6_gram4_checked : box18972_6_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_6_gram4_run box18972_6_gram4_left_eq box18972_6_gram4_right_eq box18972_6_gram5_checked box18972_6_gram6_checked

def box18972_6_gram0 : Tree 12 := .split 22 0xa39721532130321093a7a39721532130321093a7a397215342512130321072a5a17595635471438021303210 1 10 (126368803221208) box18972_6_gram1 box18972_6_gram4
private theorem box18972_6_gram0_checked : box18972_6_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_6_start = true :=
  Tree.checkToFrom_split_eq box18972_6_gram0_run box18972_6_gram0_left_eq box18972_6_gram0_right_eq box18972_6_gram1_checked box18972_6_gram4_checked

def box18972_6 : CoherenceTree 12 := .box box18972_6_gram0

theorem box18972_6_checked : box18972_6.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18972_6_gram0)
    box18972_6_start_eq box18972_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
