module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23071_7_start : Option (Grid 12) := box23071_7_startRows.map Grid.ofRows
private theorem box23071_7_start_eq : (some (angleStart row23071Pattern row23071Cuts (207851678114774, 208221114021707))) = box23071_7_start := by decide +kernel

private def box23071_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_start.bind (run row23071Orientation.signs 29 0x2153213032102153213032102153213032102153213032107385a06421538051502164902130321064a9a5b785b7a587b2752153a06221303210))).map Grid.toRows)
private def box23071_7_gram0_run0 : Option (Grid 12) := box23071_7_gram0_run0Rows.map Grid.ofRows
private theorem box23071_7_gram0_run0_eq : (box23071_7_start.bind (run row23071Orientation.signs 29 0x2153213032102153213032102153213032102153213032107385a06421538051502164902130321064a9a5b785b7a587b2752153a06221303210)) = box23071_7_gram0_run0 := by decide +kernel

private theorem box23071_7_gram0_run : box23071_7_start.bind (run row23071Orientation.signs 29 0x2153213032102153213032102153213032102153213032107385a06421538051502164902130321064a9a5b785b7a587b2752153a06221303210) = box23071_7_gram0_run0 :=
  box23071_7_gram0_run0_eq

private def box23071_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram0_run0 0 0 2 11 (97796830076667) false).map Grid.toRows)
private def box23071_7_gram0_left : Option (Grid 12) := box23071_7_gram0_leftRows.map Grid.ofRows
private theorem box23071_7_gram0_left_eq : splitChild? row23071Orientation.signs box23071_7_gram0_run0 0 0 2 11 (97796830076667) false = box23071_7_gram0_left := by decide +kernel

private def box23071_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram0_run0 0 0 2 11 (97796830076667) true).map Grid.toRows)
private def box23071_7_gram0_right : Option (Grid 12) := box23071_7_gram0_rightRows.map Grid.ofRows
private theorem box23071_7_gram0_right_eq : splitChild? row23071Orientation.signs box23071_7_gram0_run0 0 0 2 11 (97796830076667) true = box23071_7_gram0_right := by decide +kernel

private def box23071_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram0_left.bind (run row23071Orientation.signs 32 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8a2b782b782a7b287a28742a6218582baa2b782a7b28782baa2b782a7b28782baa2b782a7a27373b8b3722130321073b8a2532153b372321073b8b37221303210))).map Grid.toRows)
private def box23071_7_gram1_run0 : Option (Grid 12) := box23071_7_gram1_run0Rows.map Grid.ofRows
private theorem box23071_7_gram1_run0_eq : (box23071_7_gram0_left.bind (run row23071Orientation.signs 32 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8a2b782b782a7b287a28742a6218582baa2b782a7b28782baa2b782a7b28782baa2b782a7a27373b8b3722130321073b8a2532153b372321073b8b37221303210)) = box23071_7_gram1_run0 := by decide +kernel

private def box23071_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram1_run0.bind (run row23071Orientation.signs 16 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8))).map Grid.toRows)
private def box23071_7_gram1_run32 : Option (Grid 12) := box23071_7_gram1_run32Rows.map Grid.ofRows
private theorem box23071_7_gram1_run32_eq : (box23071_7_gram1_run0.bind (run row23071Orientation.signs 16 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8)) = box23071_7_gram1_run32 := by decide +kernel

private theorem box23071_7_gram1_run : box23071_7_gram0_left.bind (run row23071Orientation.signs 48 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8a2b782b782a7b287a28742a6218582baa2b782a7b28782baa2b782a7b28782baa2b782a7a27373b8b3722130321073b8a2532153b372321073b8b37221303210) = box23071_7_gram1_run32 :=
  run_from_eq row23071Orientation.signs 32 16 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8a2b782b782a7b287a28742a6218582baa2b782a7b28782baa2b782a7b28782baa2b782a7a27373b8b3722130321073b8a2532153b372321073b8b37221303210 box23071_7_gram1_run0_eq (box23071_7_gram1_run32_eq)

def box23071_7_gram1 : Tree 12 := .close 48 0xb4a2b462428121303210b2a882a7a28742b62185b4a2b482428121303210b2a8a2b782b782a7b287a28742a6218582baa2b782a7b28782baa2b782a7b28782baa2b782a7a27373b8b3722130321073b8a2532153b372321073b8b37221303210
private theorem box23071_7_gram1_checked : box23071_7_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box23071_7_gram1_run (by decide +kernel)

private def box23071_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram0_right.bind (run row23071Orientation.signs 5 0xb052502182b7a2b576a2))).map Grid.toRows)
private def box23071_7_gram2_run0 : Option (Grid 12) := box23071_7_gram2_run0Rows.map Grid.ofRows
private theorem box23071_7_gram2_run0_eq : (box23071_7_gram0_right.bind (run row23071Orientation.signs 5 0xb052502182b7a2b576a2)) = box23071_7_gram2_run0 := by decide +kernel

private theorem box23071_7_gram2_run : box23071_7_gram0_right.bind (run row23071Orientation.signs 5 0xb052502182b7a2b576a2) = box23071_7_gram2_run0 :=
  box23071_7_gram2_run0_eq

private def box23071_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram2_run0 0 0 0 7 (138583607473608) false).map Grid.toRows)
private def box23071_7_gram2_left : Option (Grid 12) := box23071_7_gram2_leftRows.map Grid.ofRows
private theorem box23071_7_gram2_left_eq : splitChild? row23071Orientation.signs box23071_7_gram2_run0 0 0 0 7 (138583607473608) false = box23071_7_gram2_left := by decide +kernel

private def box23071_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram2_run0 0 0 0 7 (138583607473608) true).map Grid.toRows)
private def box23071_7_gram2_right : Option (Grid 12) := box23071_7_gram2_rightRows.map Grid.ofRows
private theorem box23071_7_gram2_right_eq : splitChild? row23071Orientation.signs box23071_7_gram2_run0 0 0 0 7 (138583607473608) true = box23071_7_gram2_right := by decide +kernel

private def box23071_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram2_left.bind (run row23071Orientation.signs 10 0xa960a940a0b7b0a7a08770a4b072a07280727460))).map Grid.toRows)
private def box23071_7_gram3_run0 : Option (Grid 12) := box23071_7_gram3_run0Rows.map Grid.ofRows
private theorem box23071_7_gram3_run0_eq : (box23071_7_gram2_left.bind (run row23071Orientation.signs 10 0xa960a940a0b7b0a7a08770a4b072a07280727460)) = box23071_7_gram3_run0 := by decide +kernel

private theorem box23071_7_gram3_run : box23071_7_gram2_left.bind (run row23071Orientation.signs 10 0xa960a940a0b7b0a7a08770a4b072a07280727460) = box23071_7_gram3_run0 :=
  box23071_7_gram3_run0_eq

def box23071_7_gram3 : Tree 12 := .close 10 0xa960a940a0b7b0a7a08770a4b072a07280727460
private theorem box23071_7_gram3_checked : box23071_7_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_7_gram3_run (by decide +kernel)

private theorem box23071_7_gram4_run : box23071_7_gram2_right.bind (run row23071Orientation.signs 0 0x0) = box23071_7_gram2_right :=
  run_from_zero row23071Orientation.signs 0 box23071_7_gram2_right

private def box23071_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram2_right 0 0 2 11 (133947259912451) false).map Grid.toRows)
private def box23071_7_gram4_left : Option (Grid 12) := box23071_7_gram4_leftRows.map Grid.ofRows
private theorem box23071_7_gram4_left_eq : splitChild? row23071Orientation.signs box23071_7_gram2_right 0 0 2 11 (133947259912451) false = box23071_7_gram4_left := by decide +kernel

private def box23071_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram2_right 0 0 2 11 (133947259912451) true).map Grid.toRows)
private def box23071_7_gram4_right : Option (Grid 12) := box23071_7_gram4_rightRows.map Grid.ofRows
private theorem box23071_7_gram4_right_eq : splitChild? row23071Orientation.signs box23071_7_gram2_right 0 0 2 11 (133947259912451) true = box23071_7_gram4_right := by decide +kernel

private def box23071_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052))).map Grid.toRows)
private def box23071_7_gram5_run0 : Option (Grid 12) := box23071_7_gram5_run0Rows.map Grid.ofRows
private theorem box23071_7_gram5_run0_eq : (box23071_7_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052)) = box23071_7_gram5_run0 := by decide +kernel

private theorem box23071_7_gram5_run : box23071_7_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052) = box23071_7_gram5_run0 :=
  box23071_7_gram5_run0_eq

private def box23071_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram5_run0 0 0 0 7 (173402360747657) false).map Grid.toRows)
private def box23071_7_gram5_left : Option (Grid 12) := box23071_7_gram5_leftRows.map Grid.ofRows
private theorem box23071_7_gram5_left_eq : splitChild? row23071Orientation.signs box23071_7_gram5_run0 0 0 0 7 (173402360747657) false = box23071_7_gram5_left := by decide +kernel

private def box23071_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram5_run0 0 0 0 7 (173402360747657) true).map Grid.toRows)
private def box23071_7_gram5_right : Option (Grid 12) := box23071_7_gram5_rightRows.map Grid.ofRows
private theorem box23071_7_gram5_right_eq : splitChild? row23071Orientation.signs box23071_7_gram5_run0 0 0 0 7 (173402360747657) true = box23071_7_gram5_right := by decide +kernel

private def box23071_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram5_left.bind (run row23071Orientation.signs 32 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4b064a06490a292a032a06490a960b940a940a13040b7b4a792b690a274b0b9a0b4a074baa0b7b0a792b6a064b9a0b4a064a092a0b460a940a0b7b0a7a087b072))).map Grid.toRows)
private def box23071_7_gram6_run0 : Option (Grid 12) := box23071_7_gram6_run0Rows.map Grid.ofRows
private theorem box23071_7_gram6_run0_eq : (box23071_7_gram5_left.bind (run row23071Orientation.signs 32 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4b064a06490a292a032a06490a960b940a940a13040b7b4a792b690a274b0b9a0b4a074baa0b7b0a792b6a064b9a0b4a064a092a0b460a940a0b7b0a7a087b072)) = box23071_7_gram6_run0 := by decide +kernel

private def box23071_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram6_run0.bind (run row23071Orientation.signs 14 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4))).map Grid.toRows)
private def box23071_7_gram6_run32 : Option (Grid 12) := box23071_7_gram6_run32Rows.map Grid.ofRows
private theorem box23071_7_gram6_run32_eq : (box23071_7_gram6_run0.bind (run row23071Orientation.signs 14 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4)) = box23071_7_gram6_run32 := by decide +kernel

private theorem box23071_7_gram6_run : box23071_7_gram5_left.bind (run row23071Orientation.signs 46 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4b064a06490a292a032a06490a960b940a940a13040b7b4a792b690a274b0b9a0b4a074baa0b7b0a792b6a064b9a0b4a064a092a0b460a940a0b7b0a7a087b072) = box23071_7_gram6_run32 :=
  run_from_eq row23071Orientation.signs 32 14 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4b064a06490a292a032a06490a960b940a940a13040b7b4a792b690a274b0b9a0b4a074baa0b7b0a792b6a064b9a0b4a064a092a0b460a940a0b7b0a7a087b072 box23071_7_gram6_run0_eq (box23071_7_gram6_run32_eq)

def box23071_7_gram6 : Tree 12 := .close 46 0x109391a290a292a0a290a940a1302130a920a0b740b792b6a2b591a4b064a06490a292a032a06490a960b940a940a13040b7b4a792b690a274b0b9a0b4a074baa0b7b0a792b6a064b9a0b4a064a092a0b460a940a0b7b0a7a087b072
private theorem box23071_7_gram6_checked : box23071_7_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box23071_7_gram6_run (by decide +kernel)

private def box23071_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram5_right.bind (run row23071Orientation.signs 3 0x61a4a130a087))).map Grid.toRows)
private def box23071_7_gram7_run0 : Option (Grid 12) := box23071_7_gram7_run0Rows.map Grid.ofRows
private theorem box23071_7_gram7_run0_eq : (box23071_7_gram5_right.bind (run row23071Orientation.signs 3 0x61a4a130a087)) = box23071_7_gram7_run0 := by decide +kernel

private theorem box23071_7_gram7_run : box23071_7_gram5_right.bind (run row23071Orientation.signs 3 0x61a4a130a087) = box23071_7_gram7_run0 :=
  box23071_7_gram7_run0_eq

private def box23071_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram7_run0 0 0 2 11 (115872044994559) false).map Grid.toRows)
private def box23071_7_gram7_left : Option (Grid 12) := box23071_7_gram7_leftRows.map Grid.ofRows
private theorem box23071_7_gram7_left_eq : splitChild? row23071Orientation.signs box23071_7_gram7_run0 0 0 2 11 (115872044994559) false = box23071_7_gram7_left := by decide +kernel

private def box23071_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_7_gram7_run0 0 0 2 11 (115872044994559) true).map Grid.toRows)
private def box23071_7_gram7_right : Option (Grid 12) := box23071_7_gram7_rightRows.map Grid.ofRows
private theorem box23071_7_gram7_right_eq : splitChild? row23071Orientation.signs box23071_7_gram7_run0 0 0 2 11 (115872044994559) true = box23071_7_gram7_right := by decide +kernel

private def box23071_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram7_left.bind (run row23071Orientation.signs 14 0x42b6b4a24281649082baa2b742a6a2b5b4a560525481a5b775b265b2))).map Grid.toRows)
private def box23071_7_gram8_run0 : Option (Grid 12) := box23071_7_gram8_run0Rows.map Grid.ofRows
private theorem box23071_7_gram8_run0_eq : (box23071_7_gram7_left.bind (run row23071Orientation.signs 14 0x42b6b4a24281649082baa2b742a6a2b5b4a560525481a5b775b265b2)) = box23071_7_gram8_run0 := by decide +kernel

private theorem box23071_7_gram8_run : box23071_7_gram7_left.bind (run row23071Orientation.signs 14 0x42b6b4a24281649082baa2b742a6a2b5b4a560525481a5b775b265b2) = box23071_7_gram8_run0 :=
  box23071_7_gram8_run0_eq

def box23071_7_gram8 : Tree 12 := .close 14 0x42b6b4a24281649082baa2b742a6a2b5b4a560525481a5b775b265b2
private theorem box23071_7_gram8_checked : box23071_7_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box23071_7_gram8_run (by decide +kernel)

private def box23071_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram7_right.bind (run row23071Orientation.signs 32 0x712071baa1b8b1a881b7a18721b6b17561a4a16461527532a132713232a0213073b871a8a087a164a0642153a382b3526152803232a0649071bab1a5a164a0642153a382a1826152605232a0713082b7a2b565b2))).map Grid.toRows)
private def box23071_7_gram9_run0 : Option (Grid 12) := box23071_7_gram9_run0Rows.map Grid.ofRows
private theorem box23071_7_gram9_run0_eq : (box23071_7_gram7_right.bind (run row23071Orientation.signs 32 0x712071baa1b8b1a881b7a18721b6b17561a4a16461527532a132713232a0213073b871a8a087a164a0642153a382b3526152803232a0649071bab1a5a164a0642153a382a1826152605232a0713082b7a2b565b2)) = box23071_7_gram9_run0 := by decide +kernel

private def box23071_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram9_run0.bind (run row23071Orientation.signs 10 0x712071baa1b8b1a881b7a18721b6b17561a4a164))).map Grid.toRows)
private def box23071_7_gram9_run32 : Option (Grid 12) := box23071_7_gram9_run32Rows.map Grid.ofRows
private theorem box23071_7_gram9_run32_eq : (box23071_7_gram9_run0.bind (run row23071Orientation.signs 10 0x712071baa1b8b1a881b7a18721b6b17561a4a164)) = box23071_7_gram9_run32 := by decide +kernel

private theorem box23071_7_gram9_run : box23071_7_gram7_right.bind (run row23071Orientation.signs 42 0x712071baa1b8b1a881b7a18721b6b17561a4a16461527532a132713232a0213073b871a8a087a164a0642153a382b3526152803232a0649071bab1a5a164a0642153a382a1826152605232a0713082b7a2b565b2) = box23071_7_gram9_run32 :=
  run_from_eq row23071Orientation.signs 32 10 0x712071baa1b8b1a881b7a18721b6b17561a4a16461527532a132713232a0213073b871a8a087a164a0642153a382b3526152803232a0649071bab1a5a164a0642153a382a1826152605232a0713082b7a2b565b2 box23071_7_gram9_run0_eq (box23071_7_gram9_run32_eq)

def box23071_7_gram9 : Tree 12 := .close 42 0x712071baa1b8b1a881b7a18721b6b17561a4a16461527532a132713232a0213073b871a8a087a164a0642153a382b3526152803232a0649071bab1a5a164a0642153a382a1826152605232a0713082b7a2b565b2
private theorem box23071_7_gram9_checked : box23071_7_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box23071_7_gram9_run (by decide +kernel)

def box23071_7_gram7 : Tree 12 := .split 3 0x61a4a130a087 2 11 (115872044994559) box23071_7_gram8 box23071_7_gram9
private theorem box23071_7_gram7_checked : box23071_7_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box23071_7_gram7_run box23071_7_gram7_left_eq box23071_7_gram7_right_eq box23071_7_gram8_checked box23071_7_gram9_checked

def box23071_7_gram5 : Tree 12 := .split 5 0xa0646490605265b2b052 0 7 (173402360747657) box23071_7_gram6 box23071_7_gram7
private theorem box23071_7_gram5_checked : box23071_7_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box23071_7_gram5_run box23071_7_gram5_left_eq box23071_7_gram5_right_eq box23071_7_gram6_checked box23071_7_gram7_checked

private def box23071_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_7_gram4_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_7_gram10_run0 : Option (Grid 12) := box23071_7_gram10_run0Rows.map Grid.ofRows
private theorem box23071_7_gram10_run0_eq : (box23071_7_gram4_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_7_gram10_run0 := by decide +kernel

private theorem box23071_7_gram10_run : box23071_7_gram4_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_7_gram10_run0 :=
  box23071_7_gram10_run0_eq

def box23071_7_gram10 : Tree 12 := .close 1 0xb072
private theorem box23071_7_gram10_checked : box23071_7_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_7_gram10_run (by decide +kernel)

def box23071_7_gram4 : Tree 12 := .split 0 0x0 2 11 (133947259912451) box23071_7_gram5 box23071_7_gram10
private theorem box23071_7_gram4_checked : box23071_7_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_7_gram4_run box23071_7_gram4_left_eq box23071_7_gram4_right_eq box23071_7_gram5_checked box23071_7_gram10_checked

def box23071_7_gram2 : Tree 12 := .split 5 0xb052502182b7a2b576a2 0 7 (138583607473608) box23071_7_gram3 box23071_7_gram4
private theorem box23071_7_gram2_checked : box23071_7_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_7_gram2_run box23071_7_gram2_left_eq box23071_7_gram2_right_eq box23071_7_gram3_checked box23071_7_gram4_checked

def box23071_7_gram0 : Tree 12 := .split 29 0x2153213032102153213032102153213032102153213032107385a06421538051502164902130321064a9a5b785b7a587b2752153a06221303210 2 11 (97796830076667) box23071_7_gram1 box23071_7_gram2
private theorem box23071_7_gram0_checked : box23071_7_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_7_start = true :=
  Tree.checkToFrom_split_eq box23071_7_gram0_run box23071_7_gram0_left_eq box23071_7_gram0_right_eq box23071_7_gram1_checked box23071_7_gram2_checked

def box23071_7 : CoherenceTree 12 := .box box23071_7_gram0

theorem box23071_7_checked : box23071_7.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23071_7_gram0)
    box23071_7_start_eq box23071_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
