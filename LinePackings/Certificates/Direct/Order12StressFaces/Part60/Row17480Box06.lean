module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17480_6_start : Option (Grid 12) := box17480_6_startRows.map Grid.ofRows
private theorem box17480_6_start_eq : (some (angleStart row17480Pattern row17480Cuts (208590549928640, 208959985835573))) = box17480_6_start := by decide +kernel

private def box17480_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_start.bind (run row17480Orientation.signs 11 0x328084b5a5b4b574b5a74375427571b44253a3827382))).map Grid.toRows)
private def box17480_6_gram0_run0 : Option (Grid 12) := box17480_6_gram0_run0Rows.map Grid.ofRows
private theorem box17480_6_gram0_run0_eq : (box17480_6_start.bind (run row17480Orientation.signs 11 0x328084b5a5b4b574b5a74375427571b44253a3827382)) = box17480_6_gram0_run0 := by decide +kernel

private theorem box17480_6_gram0_run : box17480_6_start.bind (run row17480Orientation.signs 11 0x328084b5a5b4b574b5a74375427571b44253a3827382) = box17480_6_gram0_run0 :=
  box17480_6_gram0_run0_eq

private def box17480_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram0_run0 0 0 2 4 (106125083359445) false).map Grid.toRows)
private def box17480_6_gram0_left : Option (Grid 12) := box17480_6_gram0_leftRows.map Grid.ofRows
private theorem box17480_6_gram0_left_eq : splitChild? row17480Orientation.signs box17480_6_gram0_run0 0 0 2 4 (106125083359445) false = box17480_6_gram0_left := by decide +kernel

private def box17480_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram0_run0 0 0 2 4 (106125083359445) true).map Grid.toRows)
private def box17480_6_gram0_right : Option (Grid 12) := box17480_6_gram0_rightRows.map Grid.ofRows
private theorem box17480_6_gram0_right_eq : splitChild? row17480Orientation.signs box17480_6_gram0_run0 0 0 2 4 (106125083359445) true = box17480_6_gram0_right := by decide +kernel

private def box17480_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram0_left.bind (run row17480Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17480_6_gram1_run0 : Option (Grid 12) := box17480_6_gram1_run0Rows.map Grid.ofRows
private theorem box17480_6_gram1_run0_eq : (box17480_6_gram0_left.bind (run row17480Orientation.signs 1 0x4031)) = box17480_6_gram1_run0 := by decide +kernel

private theorem box17480_6_gram1_run : box17480_6_gram0_left.bind (run row17480Orientation.signs 1 0x4031) = box17480_6_gram1_run0 :=
  box17480_6_gram1_run0_eq

private def box17480_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram1_run0 0 0 2 4 (75236930751592) false).map Grid.toRows)
private def box17480_6_gram1_left : Option (Grid 12) := box17480_6_gram1_leftRows.map Grid.ofRows
private theorem box17480_6_gram1_left_eq : splitChild? row17480Orientation.signs box17480_6_gram1_run0 0 0 2 4 (75236930751592) false = box17480_6_gram1_left := by decide +kernel

private def box17480_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram1_run0 0 0 2 4 (75236930751592) true).map Grid.toRows)
private def box17480_6_gram1_right : Option (Grid 12) := box17480_6_gram1_rightRows.map Grid.ofRows
private theorem box17480_6_gram1_right_eq : splitChild? row17480Orientation.signs box17480_6_gram1_run0 0 0 2 4 (75236930751592) true = box17480_6_gram1_right := by decide +kernel

private def box17480_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram1_left.bind (run row17480Orientation.signs 10 0x42baa2b7b2a7a28787b4a2b4b274b25484528742))).map Grid.toRows)
private def box17480_6_gram2_run0 : Option (Grid 12) := box17480_6_gram2_run0Rows.map Grid.ofRows
private theorem box17480_6_gram2_run0_eq : (box17480_6_gram1_left.bind (run row17480Orientation.signs 10 0x42baa2b7b2a7a28787b4a2b4b274b25484528742)) = box17480_6_gram2_run0 := by decide +kernel

private theorem box17480_6_gram2_run : box17480_6_gram1_left.bind (run row17480Orientation.signs 10 0x42baa2b7b2a7a28787b4a2b4b274b25484528742) = box17480_6_gram2_run0 :=
  box17480_6_gram2_run0_eq

def box17480_6_gram2 : Tree 12 := .close 10 0x42baa2b7b2a7a28787b4a2b4b274b25484528742
private theorem box17480_6_gram2_checked : box17480_6_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_6_gram2_run (by decide +kernel)

private def box17480_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram1_right.bind (run row17480Orientation.signs 32 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4b274b25491b270426042403132402130431084b584a5b685a5b4b5744072756240313240431092b6407676b4b6747064b2547642b685b5747652645286427542))).map Grid.toRows)
private def box17480_6_gram3_run0 : Option (Grid 12) := box17480_6_gram3_run0Rows.map Grid.ofRows
private theorem box17480_6_gram3_run0_eq : (box17480_6_gram1_right.bind (run row17480Orientation.signs 32 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4b274b25491b270426042403132402130431084b584a5b685a5b4b5744072756240313240431092b6407676b4b6747064b2547642b685b5747652645286427542)) = box17480_6_gram3_run0 := by decide +kernel

private def box17480_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram3_run0.bind (run row17480Orientation.signs 29 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4))).map Grid.toRows)
private def box17480_6_gram3_run32 : Option (Grid 12) := box17480_6_gram3_run32Rows.map Grid.ofRows
private theorem box17480_6_gram3_run32_eq : (box17480_6_gram3_run0.bind (run row17480Orientation.signs 29 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4)) = box17480_6_gram3_run32 := by decide +kernel

private theorem box17480_6_gram3_run : box17480_6_gram1_right.bind (run row17480Orientation.signs 61 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4b274b25491b270426042403132402130431084b584a5b685a5b4b5744072756240313240431092b6407676b4b6747064b2547642b685b5747652645286427542) = box17480_6_gram3_run32 :=
  run_from_eq row17480Orientation.signs 32 29 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4b274b25491b270426042403132402130431084b584a5b685a5b4b5744072756240313240431092b6407676b4b6747064b2547642b685b5747652645286427542 box17480_6_gram3_run0_eq (box17480_6_gram3_run32_eq)

def box17480_6_gram3 : Tree 12 := .close 61 0x62a5a690a2b7b2a7a075a5b4b574a27450a2a07275627042604250424031432132402130431021b9a2b792b6a0965076a685a075a8b476b4a2b4b274b25491b270426042403132402130431084b584a5b685a5b4b5744072756240313240431092b6407676b4b6747064b2547642b685b5747652645286427542
private theorem box17480_6_gram3_checked : box17480_6_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_6_gram3_run (by decide +kernel)

def box17480_6_gram1 : Tree 12 := .split 1 0x4031 2 4 (75236930751592) box17480_6_gram2 box17480_6_gram3
private theorem box17480_6_gram1_checked : box17480_6_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_6_gram1_run box17480_6_gram1_left_eq box17480_6_gram1_right_eq box17480_6_gram2_checked box17480_6_gram3_checked

private def box17480_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram0_right.bind (run row17480Orientation.signs 30 0x3241403121304320324140312130432061523241403121304320517440314320714232414031213043203241403121304320321021b4a274b2544031))).map Grid.toRows)
private def box17480_6_gram4_run0 : Option (Grid 12) := box17480_6_gram4_run0Rows.map Grid.ofRows
private theorem box17480_6_gram4_run0_eq : (box17480_6_gram0_right.bind (run row17480Orientation.signs 30 0x3241403121304320324140312130432061523241403121304320517440314320714232414031213043203241403121304320321021b4a274b2544031)) = box17480_6_gram4_run0 := by decide +kernel

private theorem box17480_6_gram4_run : box17480_6_gram0_right.bind (run row17480Orientation.signs 30 0x3241403121304320324140312130432061523241403121304320517440314320714232414031213043203241403121304320321021b4a274b2544031) = box17480_6_gram4_run0 :=
  box17480_6_gram4_run0_eq

private def box17480_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram4_run0 0 0 2 4 (137013235967298) false).map Grid.toRows)
private def box17480_6_gram4_left : Option (Grid 12) := box17480_6_gram4_leftRows.map Grid.ofRows
private theorem box17480_6_gram4_left_eq : splitChild? row17480Orientation.signs box17480_6_gram4_run0 0 0 2 4 (137013235967298) false = box17480_6_gram4_left := by decide +kernel

private def box17480_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram4_run0 0 0 2 4 (137013235967298) true).map Grid.toRows)
private def box17480_6_gram4_right : Option (Grid 12) := box17480_6_gram4_rightRows.map Grid.ofRows
private theorem box17480_6_gram4_right_eq : splitChild? row17480Orientation.signs box17480_6_gram4_run0 0 0 2 4 (137013235967298) true = box17480_6_gram4_right := by decide +kernel

private def box17480_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram4_left.bind (run row17480Orientation.signs 32 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b0547142504240314021956094602130432097a5b642764250423241a0414031402195602130432095b4a274b654b254a1b264525042324140314021946021304320))).map Grid.toRows)
private def box17480_6_gram5_run0 : Option (Grid 12) := box17480_6_gram5_run0Rows.map Grid.ofRows
private theorem box17480_6_gram5_run0_eq : (box17480_6_gram4_left.bind (run row17480Orientation.signs 32 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b0547142504240314021956094602130432097a5b642764250423241a0414031402195602130432095b4a274b654b254a1b264525042324140314021946021304320)) = box17480_6_gram5_run0 := by decide +kernel

private def box17480_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram5_run0.bind (run row17480Orientation.signs 32 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b054))).map Grid.toRows)
private def box17480_6_gram5_run32 : Option (Grid 12) := box17480_6_gram5_run32Rows.map Grid.ofRows
private theorem box17480_6_gram5_run32_eq : (box17480_6_gram5_run0.bind (run row17480Orientation.signs 32 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b054)) = box17480_6_gram5_run32 := by decide +kernel

private def box17480_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram5_run32.bind (run row17480Orientation.signs 15 0x61b9a39591a42164956094602130321061b953b8b1a4a174714260425042))).map Grid.toRows)
private def box17480_6_gram5_run64 : Option (Grid 12) := box17480_6_gram5_run64Rows.map Grid.ofRows
private theorem box17480_6_gram5_run64_eq : (box17480_6_gram5_run32.bind (run row17480Orientation.signs 15 0x61b9a39591a42164956094602130321061b953b8b1a4a174714260425042)) = box17480_6_gram5_run64 := by decide +kernel

private theorem box17480_6_gram5_run : box17480_6_gram4_left.bind (run row17480Orientation.signs 79 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b0547142504240314021956094602130432097a5b642764250423241a0414031402195602130432095b4a274b654b254a1b264525042324140314021946021304320) = box17480_6_gram5_run64 :=
  run_from_eq row17480Orientation.signs 32 47 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b0547142504240314021956094602130432097a5b642764250423241a0414031402195602130432095b4a274b654b254a1b264525042324140314021946021304320 box17480_6_gram5_run0_eq (run_from_eq row17480Orientation.signs 32 15 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b054 box17480_6_gram5_run32_eq (box17480_6_gram5_run64_eq))

private def box17480_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram5_run64 0 0 2 4 (121569159663371) false).map Grid.toRows)
private def box17480_6_gram5_left : Option (Grid 12) := box17480_6_gram5_leftRows.map Grid.ofRows
private theorem box17480_6_gram5_left_eq : splitChild? row17480Orientation.signs box17480_6_gram5_run64 0 0 2 4 (121569159663371) false = box17480_6_gram5_left := by decide +kernel

private def box17480_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_6_gram5_run64 0 0 2 4 (121569159663371) true).map Grid.toRows)
private def box17480_6_gram5_right : Option (Grid 12) := box17480_6_gram5_rightRows.map Grid.ofRows
private theorem box17480_6_gram5_right_eq : splitChild? row17480Orientation.signs box17480_6_gram5_run64 0 0 2 4 (121569159663371) true = box17480_6_gram5_right := by decide +kernel

private def box17480_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram5_left.bind (run row17480Orientation.signs 14 0x2143435243212130321053b8b3a4b574216464527542432121303210))).map Grid.toRows)
private def box17480_6_gram6_run0 : Option (Grid 12) := box17480_6_gram6_run0Rows.map Grid.ofRows
private theorem box17480_6_gram6_run0_eq : (box17480_6_gram5_left.bind (run row17480Orientation.signs 14 0x2143435243212130321053b8b3a4b574216464527542432121303210)) = box17480_6_gram6_run0 := by decide +kernel

private theorem box17480_6_gram6_run : box17480_6_gram5_left.bind (run row17480Orientation.signs 14 0x2143435243212130321053b8b3a4b574216464527542432121303210) = box17480_6_gram6_run0 :=
  box17480_6_gram6_run0_eq

def box17480_6_gram6 : Tree 12 := .close 14 0x2143435243212130321053b8b3a4b574216464527542432121303210
private theorem box17480_6_gram6_checked : box17480_6_gram6.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box17480_6_gram6_run (by decide +kernel)

private def box17480_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram5_right.bind (run row17480Orientation.signs 8 0xa210a096a674a1746452764271426042))).map Grid.toRows)
private def box17480_6_gram7_run0 : Option (Grid 12) := box17480_6_gram7_run0Rows.map Grid.ofRows
private theorem box17480_6_gram7_run0_eq : (box17480_6_gram5_right.bind (run row17480Orientation.signs 8 0xa210a096a674a1746452764271426042)) = box17480_6_gram7_run0 := by decide +kernel

private theorem box17480_6_gram7_run : box17480_6_gram5_right.bind (run row17480Orientation.signs 8 0xa210a096a674a1746452764271426042) = box17480_6_gram7_run0 :=
  box17480_6_gram7_run0_eq

def box17480_6_gram7 : Tree 12 := .close 8 0xa210a096a674a1746452764271426042
private theorem box17480_6_gram7_checked : box17480_6_gram7.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box17480_6_gram7_run (by decide +kernel)

def box17480_6_gram5 : Tree 12 := .split 79 0x61b9a39591a42164956094602130321061b953b8b1a4a1747142604250424031b3214321402121303210216461b991b6b1a4a17471426142213032102164614261b961a9a690a6b4b1a491a4b674b690b0a2a095a075a0317095a174b0547142504240314021956094602130432097a5b642764250423241a0414031402195602130432095b4a274b654b254a1b264525042324140314021946021304320 2 4 (121569159663371) box17480_6_gram6 box17480_6_gram7
private theorem box17480_6_gram5_checked : box17480_6_gram5.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box17480_6_gram5_run box17480_6_gram5_left_eq box17480_6_gram5_right_eq box17480_6_gram6_checked box17480_6_gram7_checked

private def box17480_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_6_gram4_right.bind (run row17480Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17480_6_gram8_run0 : Option (Grid 12) := box17480_6_gram8_run0Rows.map Grid.ofRows
private theorem box17480_6_gram8_run0_eq : (box17480_6_gram4_right.bind (run row17480Orientation.signs 1 0x7042)) = box17480_6_gram8_run0 := by decide +kernel

private theorem box17480_6_gram8_run : box17480_6_gram4_right.bind (run row17480Orientation.signs 1 0x7042) = box17480_6_gram8_run0 :=
  box17480_6_gram8_run0_eq

def box17480_6_gram8 : Tree 12 := .close 1 0x7042
private theorem box17480_6_gram8_checked : box17480_6_gram8.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box17480_6_gram8_run (by decide +kernel)

def box17480_6_gram4 : Tree 12 := .split 30 0x3241403121304320324140312130432061523241403121304320517440314320714232414031213043203241403121304320321021b4a274b2544031 2 4 (137013235967298) box17480_6_gram5 box17480_6_gram8
private theorem box17480_6_gram4_checked : box17480_6_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17480_6_gram4_run box17480_6_gram4_left_eq box17480_6_gram4_right_eq box17480_6_gram5_checked box17480_6_gram8_checked

def box17480_6_gram0 : Tree 12 := .split 11 0x328084b5a5b4b574b5a74375427571b44253a3827382 2 4 (106125083359445) box17480_6_gram1 box17480_6_gram4
private theorem box17480_6_gram0_checked : box17480_6_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_6_start = true :=
  Tree.checkToFrom_split_eq box17480_6_gram0_run box17480_6_gram0_left_eq box17480_6_gram0_right_eq box17480_6_gram1_checked box17480_6_gram4_checked

def box17480_6 : CoherenceTree 12 := .box box17480_6_gram0

theorem box17480_6_checked : box17480_6.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17480_6_gram0)
    box17480_6_start_eq box17480_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
