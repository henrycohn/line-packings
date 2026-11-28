module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12263_9_start : Option (Grid 12) := box12263_9_startRows.map Grid.ofRows
private theorem box12263_9_start_eq : (some (angleStart row12263Pattern row12263Cuts (207112806300908, 207482242207841))) = box12263_9_start := by decide +kernel

private def box12263_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_start.bind (run row12263Orientation.signs 17 0x927140312130321021303210213032104391937121303210649772b6b976a9749174))).map Grid.toRows)
private def box12263_9_gram0_run0 : Option (Grid 12) := box12263_9_gram0_run0Rows.map Grid.ofRows
private theorem box12263_9_gram0_run0_eq : (box12263_9_start.bind (run row12263Orientation.signs 17 0x927140312130321021303210213032104391937121303210649772b6b976a9749174)) = box12263_9_gram0_run0 := by decide +kernel

private theorem box12263_9_gram0_run : box12263_9_start.bind (run row12263Orientation.signs 17 0x927140312130321021303210213032104391937121303210649772b6b976a9749174) = box12263_9_gram0_run0 :=
  box12263_9_gram0_run0_eq

private def box12263_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram0_run0 0 0 6 8 (-115399824534878) false).map Grid.toRows)
private def box12263_9_gram0_left : Option (Grid 12) := box12263_9_gram0_leftRows.map Grid.ofRows
private theorem box12263_9_gram0_left_eq : splitChild? row12263Orientation.signs box12263_9_gram0_run0 0 0 6 8 (-115399824534878) false = box12263_9_gram0_left := by decide +kernel

private def box12263_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram0_run0 0 0 6 8 (-115399824534878) true).map Grid.toRows)
private def box12263_9_gram0_right : Option (Grid 12) := box12263_9_gram0_rightRows.map Grid.ofRows
private theorem box12263_9_gram0_right_eq : splitChild? row12263Orientation.signs box12263_9_gram0_run0 0 0 6 8 (-115399824534878) true = box12263_9_gram0_right := by decide +kernel

private def box12263_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296))).map Grid.toRows)
private def box12263_9_gram1_run0 : Option (Grid 12) := box12263_9_gram1_run0Rows.map Grid.ofRows
private theorem box12263_9_gram1_run0_eq : (box12263_9_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296)) = box12263_9_gram1_run0 := by decide +kernel

private theorem box12263_9_gram1_run : box12263_9_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296) = box12263_9_gram1_run0 :=
  box12263_9_gram1_run0_eq

private def box12263_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram1_run0 0 0 8 11 (-115399824534878) false).map Grid.toRows)
private def box12263_9_gram1_left : Option (Grid 12) := box12263_9_gram1_leftRows.map Grid.ofRows
private theorem box12263_9_gram1_left_eq : splitChild? row12263Orientation.signs box12263_9_gram1_run0 0 0 8 11 (-115399824534878) false = box12263_9_gram1_left := by decide +kernel

private def box12263_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram1_run0 0 0 8 11 (-115399824534878) true).map Grid.toRows)
private def box12263_9_gram1_right : Option (Grid 12) := box12263_9_gram1_rightRows.map Grid.ofRows
private theorem box12263_9_gram1_right_eq : splitChild? row12263Orientation.signs box12263_9_gram1_run0 0 0 8 11 (-115399824534878) true = box12263_9_gram1_right := by decide +kernel

private def box12263_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram1_left.bind (run row12263Orientation.signs 15 0x803232a7a2b672b68296b285b852927172baa2b6829682b5b28592712130))).map Grid.toRows)
private def box12263_9_gram2_run0 : Option (Grid 12) := box12263_9_gram2_run0Rows.map Grid.ofRows
private theorem box12263_9_gram2_run0_eq : (box12263_9_gram1_left.bind (run row12263Orientation.signs 15 0x803232a7a2b672b68296b285b852927172baa2b6829682b5b28592712130)) = box12263_9_gram2_run0 := by decide +kernel

private theorem box12263_9_gram2_run : box12263_9_gram1_left.bind (run row12263Orientation.signs 15 0x803232a7a2b672b68296b285b852927172baa2b6829682b5b28592712130) = box12263_9_gram2_run0 :=
  box12263_9_gram2_run0_eq

def box12263_9_gram2 : Tree 12 := .close 15 0x803232a7a2b672b68296b285b852927172baa2b6829682b5b28592712130
private theorem box12263_9_gram2_checked : box12263_9_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram2_run (by decide +kernel)

private def box12263_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram1_right.bind (run row12263Orientation.signs 32 0xb285b298b8968296b98595829271213086b7829687947283849192713280213082967283927132802130819787b6829692713280213086b7829687948491927132802130819787b68296328086b7829692712130))).map Grid.toRows)
private def box12263_9_gram3_run0 : Option (Grid 12) := box12263_9_gram3_run0Rows.map Grid.ofRows
private theorem box12263_9_gram3_run0_eq : (box12263_9_gram1_right.bind (run row12263Orientation.signs 32 0xb285b298b8968296b98595829271213086b7829687947283849192713280213082967283927132802130819787b6829692713280213086b7829687948491927132802130819787b68296328086b7829692712130)) = box12263_9_gram3_run0 := by decide +kernel

private def box12263_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram3_run0.bind (run row12263Orientation.signs 10 0xb285b298b8968296b98595829271213086b78296))).map Grid.toRows)
private def box12263_9_gram3_run32 : Option (Grid 12) := box12263_9_gram3_run32Rows.map Grid.ofRows
private theorem box12263_9_gram3_run32_eq : (box12263_9_gram3_run0.bind (run row12263Orientation.signs 10 0xb285b298b8968296b98595829271213086b78296)) = box12263_9_gram3_run32 := by decide +kernel

private theorem box12263_9_gram3_run : box12263_9_gram1_right.bind (run row12263Orientation.signs 42 0xb285b298b8968296b98595829271213086b7829687947283849192713280213082967283927132802130819787b6829692713280213086b7829687948491927132802130819787b68296328086b7829692712130) = box12263_9_gram3_run32 :=
  run_from_eq row12263Orientation.signs 32 10 0xb285b298b8968296b98595829271213086b7829687947283849192713280213082967283927132802130819787b6829692713280213086b7829687948491927132802130819787b68296328086b7829692712130 box12263_9_gram3_run0_eq (box12263_9_gram3_run32_eq)

def box12263_9_gram3 : Tree 12 := .close 42 0xb285b298b8968296b98595829271213086b7829687947283849192713280213082967283927132802130819787b6829692713280213086b7829687948491927132802130819787b68296328086b7829692712130
private theorem box12263_9_gram3_checked : box12263_9_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram3_run (by decide +kernel)

def box12263_9_gram1 : Tree 12 := .split 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296 8 11 (-115399824534878) box12263_9_gram2 box12263_9_gram3
private theorem box12263_9_gram1_checked : box12263_9_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram1_run box12263_9_gram1_left_eq box12263_9_gram1_right_eq box12263_9_gram2_checked box12263_9_gram3_checked

private def box12263_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram0_right.bind (run row12263Orientation.signs 10 0x9580904140314310403143104031431040314310))).map Grid.toRows)
private def box12263_9_gram4_run0 : Option (Grid 12) := box12263_9_gram4_run0Rows.map Grid.ofRows
private theorem box12263_9_gram4_run0_eq : (box12263_9_gram0_right.bind (run row12263Orientation.signs 10 0x9580904140314310403143104031431040314310)) = box12263_9_gram4_run0 := by decide +kernel

private theorem box12263_9_gram4_run : box12263_9_gram0_right.bind (run row12263Orientation.signs 10 0x9580904140314310403143104031431040314310) = box12263_9_gram4_run0 :=
  box12263_9_gram4_run0_eq

private def box12263_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram4_run0 0 0 8 11 (-115399824534878) false).map Grid.toRows)
private def box12263_9_gram4_left : Option (Grid 12) := box12263_9_gram4_leftRows.map Grid.ofRows
private theorem box12263_9_gram4_left_eq : splitChild? row12263Orientation.signs box12263_9_gram4_run0 0 0 8 11 (-115399824534878) false = box12263_9_gram4_left := by decide +kernel

private def box12263_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram4_run0 0 0 8 11 (-115399824534878) true).map Grid.toRows)
private def box12263_9_gram4_right : Option (Grid 12) := box12263_9_gram4_rightRows.map Grid.ofRows
private theorem box12263_9_gram4_right_eq : splitChild? row12263Orientation.signs box12263_9_gram4_run0 0 0 8 11 (-115399824534878) true = box12263_9_gram4_right := by decide +kernel

private def box12263_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_9_gram5_run0 : Option (Grid 12) := box12263_9_gram5_run0Rows.map Grid.ofRows
private theorem box12263_9_gram5_run0_eq : (box12263_9_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_9_gram5_run0 := by decide +kernel

private theorem box12263_9_gram5_run : box12263_9_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_9_gram5_run0 :=
  box12263_9_gram5_run0_eq

private def box12263_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram5_run0 0 0 6 8 (-69358615698396) false).map Grid.toRows)
private def box12263_9_gram5_left : Option (Grid 12) := box12263_9_gram5_leftRows.map Grid.ofRows
private theorem box12263_9_gram5_left_eq : splitChild? row12263Orientation.signs box12263_9_gram5_run0 0 0 6 8 (-69358615698396) false = box12263_9_gram5_left := by decide +kernel

private def box12263_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram5_run0 0 0 6 8 (-69358615698396) true).map Grid.toRows)
private def box12263_9_gram5_right : Option (Grid 12) := box12263_9_gram5_rightRows.map Grid.ofRows
private theorem box12263_9_gram5_right_eq : splitChild? row12263Orientation.signs box12263_9_gram5_run0 0 0 6 8 (-69358615698396) true = box12263_9_gram5_right := by decide +kernel

private def box12263_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram5_left.bind (run row12263Orientation.signs 24 0x8296927172baa2b6b2858296927172baa2b6b2858296927172baa2b6b2858296927172bab2858296927172bab2858296))).map Grid.toRows)
private def box12263_9_gram6_run0 : Option (Grid 12) := box12263_9_gram6_run0Rows.map Grid.ofRows
private theorem box12263_9_gram6_run0_eq : (box12263_9_gram5_left.bind (run row12263Orientation.signs 24 0x8296927172baa2b6b2858296927172baa2b6b2858296927172baa2b6b2858296927172bab2858296927172bab2858296)) = box12263_9_gram6_run0 := by decide +kernel

private theorem box12263_9_gram6_run : box12263_9_gram5_left.bind (run row12263Orientation.signs 24 0x8296927172baa2b6b2858296927172baa2b6b2858296927172baa2b6b2858296927172bab2858296927172bab2858296) = box12263_9_gram6_run0 :=
  box12263_9_gram6_run0_eq

private def box12263_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram6_run0 0 0 8 11 (-161441033371360) false).map Grid.toRows)
private def box12263_9_gram6_left : Option (Grid 12) := box12263_9_gram6_leftRows.map Grid.ofRows
private theorem box12263_9_gram6_left_eq : splitChild? row12263Orientation.signs box12263_9_gram6_run0 0 0 8 11 (-161441033371360) false = box12263_9_gram6_left := by decide +kernel

private def box12263_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram6_run0 0 0 8 11 (-161441033371360) true).map Grid.toRows)
private def box12263_9_gram6_right : Option (Grid 12) := box12263_9_gram6_rightRows.map Grid.ofRows
private theorem box12263_9_gram6_right_eq : splitChild? row12263Orientation.signs box12263_9_gram6_run0 0 0 8 11 (-161441033371360) true = box12263_9_gram6_right := by decide +kernel

private def box12263_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram6_left.bind (run row12263Orientation.signs 21 0x609290726072906270326032729192719041403197214321213032104297219772b64296928682b5b285))).map Grid.toRows)
private def box12263_9_gram7_run0 : Option (Grid 12) := box12263_9_gram7_run0Rows.map Grid.ofRows
private theorem box12263_9_gram7_run0_eq : (box12263_9_gram6_left.bind (run row12263Orientation.signs 21 0x609290726072906270326032729192719041403197214321213032104297219772b64296928682b5b285)) = box12263_9_gram7_run0 := by decide +kernel

private theorem box12263_9_gram7_run : box12263_9_gram6_left.bind (run row12263Orientation.signs 21 0x609290726072906270326032729192719041403197214321213032104297219772b64296928682b5b285) = box12263_9_gram7_run0 :=
  box12263_9_gram7_run0_eq

def box12263_9_gram7 : Tree 12 := .close 21 0x609290726072906270326032729192719041403197214321213032104297219772b64296928682b5b285
private theorem box12263_9_gram7_checked : box12263_9_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram7_run (by decide +kernel)

private def box12263_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram6_right.bind (run row12263Orientation.signs 10 0x8296927172b6b28582969271a8b787b672b6b285))).map Grid.toRows)
private def box12263_9_gram8_run0 : Option (Grid 12) := box12263_9_gram8_run0Rows.map Grid.ofRows
private theorem box12263_9_gram8_run0_eq : (box12263_9_gram6_right.bind (run row12263Orientation.signs 10 0x8296927172b6b28582969271a8b787b672b6b285)) = box12263_9_gram8_run0 := by decide +kernel

private theorem box12263_9_gram8_run : box12263_9_gram6_right.bind (run row12263Orientation.signs 10 0x8296927172b6b28582969271a8b787b672b6b285) = box12263_9_gram8_run0 :=
  box12263_9_gram8_run0_eq

private def box12263_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram8_run0 0 0 6 8 (-92379220116637) false).map Grid.toRows)
private def box12263_9_gram8_left : Option (Grid 12) := box12263_9_gram8_leftRows.map Grid.ofRows
private theorem box12263_9_gram8_left_eq : splitChild? row12263Orientation.signs box12263_9_gram8_run0 0 0 6 8 (-92379220116637) false = box12263_9_gram8_left := by decide +kernel

private def box12263_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram8_run0 0 0 6 8 (-92379220116637) true).map Grid.toRows)
private def box12263_9_gram8_right : Option (Grid 12) := box12263_9_gram8_rightRows.map Grid.ofRows
private theorem box12263_9_gram8_right_eq : splitChild? row12263Orientation.signs box12263_9_gram8_run0 0 0 6 8 (-92379220116637) true = box12263_9_gram8_right := by decide +kernel

private def box12263_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram8_left.bind (run row12263Orientation.signs 8 0xa287a8b687b682b672b68296a276b285))).map Grid.toRows)
private def box12263_9_gram9_run0 : Option (Grid 12) := box12263_9_gram9_run0Rows.map Grid.ofRows
private theorem box12263_9_gram9_run0_eq : (box12263_9_gram8_left.bind (run row12263Orientation.signs 8 0xa287a8b687b682b672b68296a276b285)) = box12263_9_gram9_run0 := by decide +kernel

private theorem box12263_9_gram9_run : box12263_9_gram8_left.bind (run row12263Orientation.signs 8 0xa287a8b687b682b672b68296a276b285) = box12263_9_gram9_run0 :=
  box12263_9_gram9_run0_eq

def box12263_9_gram9 : Tree 12 := .close 8 0xa287a8b687b682b672b68296a276b285
private theorem box12263_9_gram9_checked : box12263_9_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram9_run (by decide +kernel)

private def box12263_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram8_right.bind (run row12263Orientation.signs 5 0xa287a8b687b682b6b286))).map Grid.toRows)
private def box12263_9_gram10_run0 : Option (Grid 12) := box12263_9_gram10_run0Rows.map Grid.ofRows
private theorem box12263_9_gram10_run0_eq : (box12263_9_gram8_right.bind (run row12263Orientation.signs 5 0xa287a8b687b682b6b286)) = box12263_9_gram10_run0 := by decide +kernel

private theorem box12263_9_gram10_run : box12263_9_gram8_right.bind (run row12263Orientation.signs 5 0xa287a8b687b682b6b286) = box12263_9_gram10_run0 :=
  box12263_9_gram10_run0_eq

def box12263_9_gram10 : Tree 12 := .close 5 0xa287a8b687b682b6b286
private theorem box12263_9_gram10_checked : box12263_9_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram10_run (by decide +kernel)

def box12263_9_gram8 : Tree 12 := .split 10 0x8296927172b6b28582969271a8b787b672b6b285 6 8 (-92379220116637) box12263_9_gram9 box12263_9_gram10
private theorem box12263_9_gram8_checked : box12263_9_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram8_run box12263_9_gram8_left_eq box12263_9_gram8_right_eq box12263_9_gram9_checked box12263_9_gram10_checked

def box12263_9_gram6 : Tree 12 := .split 24 0x8296927172baa2b6b2858296927172baa2b6b2858296927172baa2b6b2858296927172bab2858296927172bab2858296 8 11 (-161441033371360) box12263_9_gram7 box12263_9_gram8
private theorem box12263_9_gram6_checked : box12263_9_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram6_run box12263_9_gram6_left_eq box12263_9_gram6_right_eq box12263_9_gram7_checked box12263_9_gram8_checked

private theorem box12263_9_gram11_run : box12263_9_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_9_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_9_gram5_right

private def box12263_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram5_right 0 0 8 11 (-161441033371360) false).map Grid.toRows)
private def box12263_9_gram11_left : Option (Grid 12) := box12263_9_gram11_leftRows.map Grid.ofRows
private theorem box12263_9_gram11_left_eq : splitChild? row12263Orientation.signs box12263_9_gram5_right 0 0 8 11 (-161441033371360) false = box12263_9_gram11_left := by decide +kernel

private def box12263_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram5_right 0 0 8 11 (-161441033371360) true).map Grid.toRows)
private def box12263_9_gram11_right : Option (Grid 12) := box12263_9_gram11_rightRows.map Grid.ofRows
private theorem box12263_9_gram11_right_eq : splitChild? row12263Orientation.signs box12263_9_gram5_right 0 0 8 11 (-161441033371360) true = box12263_9_gram11_right := by decide +kernel

private theorem box12263_9_gram12_run : box12263_9_gram11_left.bind (run row12263Orientation.signs 0 0x0) = box12263_9_gram11_left :=
  run_from_zero row12263Orientation.signs 0 box12263_9_gram11_left

private def box12263_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram11_left 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box12263_9_gram12_left : Option (Grid 12) := box12263_9_gram12_leftRows.map Grid.ofRows
private theorem box12263_9_gram12_left_eq : splitChild? row12263Orientation.signs box12263_9_gram11_left 0 0 6 8 (-46338011280155) false = box12263_9_gram12_left := by decide +kernel

private def box12263_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram11_left 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box12263_9_gram12_right : Option (Grid 12) := box12263_9_gram12_rightRows.map Grid.ofRows
private theorem box12263_9_gram12_right_eq : splitChild? row12263Orientation.signs box12263_9_gram11_left 0 0 6 8 (-46338011280155) true = box12263_9_gram12_right := by decide +kernel

private def box12263_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram12_left.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8))).map Grid.toRows)
private def box12263_9_gram13_run0 : Option (Grid 12) := box12263_9_gram13_run0Rows.map Grid.ofRows
private theorem box12263_9_gram13_run0_eq : (box12263_9_gram12_left.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8)) = box12263_9_gram13_run0 := by decide +kernel

private theorem box12263_9_gram13_run : box12263_9_gram12_left.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8) = box12263_9_gram13_run0 :=
  box12263_9_gram13_run0_eq

private def box12263_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram13_run0 0 0 8 11 (-184461637789601) false).map Grid.toRows)
private def box12263_9_gram13_left : Option (Grid 12) := box12263_9_gram13_leftRows.map Grid.ofRows
private theorem box12263_9_gram13_left_eq : splitChild? row12263Orientation.signs box12263_9_gram13_run0 0 0 8 11 (-184461637789601) false = box12263_9_gram13_left := by decide +kernel

private def box12263_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram13_run0 0 0 8 11 (-184461637789601) true).map Grid.toRows)
private def box12263_9_gram13_right : Option (Grid 12) := box12263_9_gram13_rightRows.map Grid.ofRows
private theorem box12263_9_gram13_right_eq : splitChild? row12263Orientation.signs box12263_9_gram13_run0 0 0 8 11 (-184461637789601) true = box12263_9_gram13_right := by decide +kernel

private def box12263_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram13_left.bind (run row12263Orientation.signs 32 0x806260323210219782b672b68296b2869286b2857291927121303210219782b6829682b5b28592712130321021978296928682b5b28592712130321021978296928682b5b2a59271213032102197a5b692712130321065b82197928682b5))).map Grid.toRows)
private def box12263_9_gram14_run0 : Option (Grid 12) := box12263_9_gram14_run0Rows.map Grid.ofRows
private theorem box12263_9_gram14_run0_eq : (box12263_9_gram13_left.bind (run row12263Orientation.signs 32 0x806260323210219782b672b68296b2869286b2857291927121303210219782b6829682b5b28592712130321021978296928682b5b28592712130321021978296928682b5b2a59271213032102197a5b692712130321065b82197928682b5)) = box12263_9_gram14_run0 := by decide +kernel

private def box12263_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram14_run0.bind (run row12263Orientation.signs 15 0x806260323210219782b672b68296b2869286b28572919271213032102197))).map Grid.toRows)
private def box12263_9_gram14_run32 : Option (Grid 12) := box12263_9_gram14_run32Rows.map Grid.ofRows
private theorem box12263_9_gram14_run32_eq : (box12263_9_gram14_run0.bind (run row12263Orientation.signs 15 0x806260323210219782b672b68296b2869286b28572919271213032102197)) = box12263_9_gram14_run32 := by decide +kernel

private theorem box12263_9_gram14_run : box12263_9_gram13_left.bind (run row12263Orientation.signs 47 0x806260323210219782b672b68296b2869286b2857291927121303210219782b6829682b5b28592712130321021978296928682b5b28592712130321021978296928682b5b2a59271213032102197a5b692712130321065b82197928682b5) = box12263_9_gram14_run32 :=
  run_from_eq row12263Orientation.signs 32 15 0x806260323210219782b672b68296b2869286b2857291927121303210219782b6829682b5b28592712130321021978296928682b5b28592712130321021978296928682b5b2a59271213032102197a5b692712130321065b82197928682b5 box12263_9_gram14_run0_eq (box12263_9_gram14_run32_eq)

def box12263_9_gram14 : Tree 12 := .close 47 0x806260323210219782b672b68296b2869286b2857291927121303210219782b6829682b5b28592712130321021978296928682b5b28592712130321021978296928682b5b2a59271213032102197a5b692712130321065b82197928682b5
private theorem box12263_9_gram14_checked : box12263_9_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram14_run (by decide +kernel)

private def box12263_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram13_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b6b985b28582a39562321021979286826565a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_9_gram15_run0 : Option (Grid 12) := box12263_9_gram15_run0Rows.map Grid.ofRows
private theorem box12263_9_gram15_run0_eq : (box12263_9_gram13_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b6b985b28582a39562321021979286826565a8a8b665b8a8b787b6)) = box12263_9_gram15_run0 := by decide +kernel

private theorem box12263_9_gram15_run : box12263_9_gram13_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b6b985b28582a39562321021979286826565a8a8b665b8a8b787b6) = box12263_9_gram15_run0 :=
  box12263_9_gram15_run0_eq

def box12263_9_gram15 : Tree 12 := .close 18 0x321032a8219792b682b6b985b28582a39562321021979286826565a8a8b665b8a8b787b6
private theorem box12263_9_gram15_checked : box12263_9_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram15_run (by decide +kernel)

def box12263_9_gram13 : Tree 12 := .split 3 0xb2a5a5b665b8 8 11 (-184461637789601) box12263_9_gram14 box12263_9_gram15
private theorem box12263_9_gram13_checked : box12263_9_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram13_run box12263_9_gram13_left_eq box12263_9_gram13_right_eq box12263_9_gram14_checked box12263_9_gram15_checked

private def box12263_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram12_right.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_9_gram16_run0 : Option (Grid 12) := box12263_9_gram16_run0Rows.map Grid.ofRows
private theorem box12263_9_gram16_run0_eq : (box12263_9_gram12_right.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_9_gram16_run0 := by decide +kernel

private theorem box12263_9_gram16_run : box12263_9_gram12_right.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_9_gram16_run0 :=
  box12263_9_gram16_run0_eq

private def box12263_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram16_run0 0 0 8 11 (-184461637789601) false).map Grid.toRows)
private def box12263_9_gram16_left : Option (Grid 12) := box12263_9_gram16_leftRows.map Grid.ofRows
private theorem box12263_9_gram16_left_eq : splitChild? row12263Orientation.signs box12263_9_gram16_run0 0 0 8 11 (-184461637789601) false = box12263_9_gram16_left := by decide +kernel

private def box12263_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram16_run0 0 0 8 11 (-184461637789601) true).map Grid.toRows)
private def box12263_9_gram16_right : Option (Grid 12) := box12263_9_gram16_rightRows.map Grid.ofRows
private theorem box12263_9_gram16_right_eq : splitChild? row12263Orientation.signs box12263_9_gram16_run0 0 0 8 11 (-184461637789601) true = box12263_9_gram16_right := by decide +kernel

private def box12263_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram16_left.bind (run row12263Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box12263_9_gram17_run0 : Option (Grid 12) := box12263_9_gram17_run0Rows.map Grid.ofRows
private theorem box12263_9_gram17_run0_eq : (box12263_9_gram16_left.bind (run row12263Orientation.signs 1 0x65b8)) = box12263_9_gram17_run0 := by decide +kernel

private theorem box12263_9_gram17_run : box12263_9_gram16_left.bind (run row12263Orientation.signs 1 0x65b8) = box12263_9_gram17_run0 :=
  box12263_9_gram17_run0_eq

private def box12263_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram17_run0 0 0 6 8 (-34827709071035) false).map Grid.toRows)
private def box12263_9_gram17_left : Option (Grid 12) := box12263_9_gram17_leftRows.map Grid.ofRows
private theorem box12263_9_gram17_left_eq : splitChild? row12263Orientation.signs box12263_9_gram17_run0 0 0 6 8 (-34827709071035) false = box12263_9_gram17_left := by decide +kernel

private def box12263_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram17_run0 0 0 6 8 (-34827709071035) true).map Grid.toRows)
private def box12263_9_gram17_right : Option (Grid 12) := box12263_9_gram17_rightRows.map Grid.ofRows
private theorem box12263_9_gram17_right_eq : splitChild? row12263Orientation.signs box12263_9_gram17_run0 0 0 6 8 (-34827709071035) true = box12263_9_gram17_right := by decide +kernel

private def box12263_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram17_left.bind (run row12263Orientation.signs 1 0x75b6))).map Grid.toRows)
private def box12263_9_gram18_run0 : Option (Grid 12) := box12263_9_gram18_run0Rows.map Grid.ofRows
private theorem box12263_9_gram18_run0_eq : (box12263_9_gram17_left.bind (run row12263Orientation.signs 1 0x75b6)) = box12263_9_gram18_run0 := by decide +kernel

private theorem box12263_9_gram18_run : box12263_9_gram17_left.bind (run row12263Orientation.signs 1 0x75b6) = box12263_9_gram18_run0 :=
  box12263_9_gram18_run0_eq

private def box12263_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram18_run0 0 0 8 11 (-195971939998721) false).map Grid.toRows)
private def box12263_9_gram18_left : Option (Grid 12) := box12263_9_gram18_leftRows.map Grid.ofRows
private theorem box12263_9_gram18_left_eq : splitChild? row12263Orientation.signs box12263_9_gram18_run0 0 0 8 11 (-195971939998721) false = box12263_9_gram18_left := by decide +kernel

private def box12263_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram18_run0 0 0 8 11 (-195971939998721) true).map Grid.toRows)
private def box12263_9_gram18_right : Option (Grid 12) := box12263_9_gram18_rightRows.map Grid.ofRows
private theorem box12263_9_gram18_right_eq : splitChild? row12263Orientation.signs box12263_9_gram18_run0 0 0 8 11 (-195971939998721) true = box12263_9_gram18_right := by decide +kernel

private def box12263_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram18_left.bind (run row12263Orientation.signs 12 0x321032a82197a8b672b6b2869286826565b8a8b787b687b5))).map Grid.toRows)
private def box12263_9_gram19_run0 : Option (Grid 12) := box12263_9_gram19_run0Rows.map Grid.ofRows
private theorem box12263_9_gram19_run0_eq : (box12263_9_gram18_left.bind (run row12263Orientation.signs 12 0x321032a82197a8b672b6b2869286826565b8a8b787b687b5)) = box12263_9_gram19_run0 := by decide +kernel

private theorem box12263_9_gram19_run : box12263_9_gram18_left.bind (run row12263Orientation.signs 12 0x321032a82197a8b672b6b2869286826565b8a8b787b687b5) = box12263_9_gram19_run0 :=
  box12263_9_gram19_run0_eq

def box12263_9_gram19 : Tree 12 := .close 12 0x321032a82197a8b672b6b2869286826565b8a8b787b687b5
private theorem box12263_9_gram19_checked : box12263_9_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram19_run (by decide +kernel)

private def box12263_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram18_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6))).map Grid.toRows)
private def box12263_9_gram20_run0 : Option (Grid 12) := box12263_9_gram20_run0Rows.map Grid.ofRows
private theorem box12263_9_gram20_run0_eq : (box12263_9_gram18_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6)) = box12263_9_gram20_run0 := by decide +kernel

private theorem box12263_9_gram20_run : box12263_9_gram18_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6) = box12263_9_gram20_run0 :=
  box12263_9_gram20_run0_eq

def box12263_9_gram20 : Tree 12 := .close 9 0x321032a82197a8b69286826565b8a8b787b6
private theorem box12263_9_gram20_checked : box12263_9_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram20_run (by decide +kernel)

def box12263_9_gram18 : Tree 12 := .split 1 0x75b6 8 11 (-195971939998721) box12263_9_gram19 box12263_9_gram20
private theorem box12263_9_gram18_checked : box12263_9_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram18_run box12263_9_gram18_left_eq box12263_9_gram18_right_eq box12263_9_gram19_checked box12263_9_gram20_checked

private def box12263_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram17_right.bind (run row12263Orientation.signs 21 0x7192927197212130321032a82197a8b697b672b6b286b985826565b86598a8b787b68796b98695869286))).map Grid.toRows)
private def box12263_9_gram21_run0 : Option (Grid 12) := box12263_9_gram21_run0Rows.map Grid.ofRows
private theorem box12263_9_gram21_run0_eq : (box12263_9_gram17_right.bind (run row12263Orientation.signs 21 0x7192927197212130321032a82197a8b697b672b6b286b985826565b86598a8b787b68796b98695869286)) = box12263_9_gram21_run0 := by decide +kernel

private theorem box12263_9_gram21_run : box12263_9_gram17_right.bind (run row12263Orientation.signs 21 0x7192927197212130321032a82197a8b697b672b6b286b985826565b86598a8b787b68796b98695869286) = box12263_9_gram21_run0 :=
  box12263_9_gram21_run0_eq

def box12263_9_gram21 : Tree 12 := .close 21 0x7192927197212130321032a82197a8b697b672b6b286b985826565b86598a8b787b68796b98695869286
private theorem box12263_9_gram21_checked : box12263_9_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram21_run (by decide +kernel)

def box12263_9_gram17 : Tree 12 := .split 1 0x65b8 6 8 (-34827709071035) box12263_9_gram18 box12263_9_gram21
private theorem box12263_9_gram17_checked : box12263_9_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram17_run box12263_9_gram17_left_eq box12263_9_gram17_right_eq box12263_9_gram18_checked box12263_9_gram21_checked

private def box12263_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram16_right.bind (run row12263Orientation.signs 18 0x3210219772b6b2963276b985956272919271213063a832a8a8b682b565b8a8b787b6b286))).map Grid.toRows)
private def box12263_9_gram22_run0 : Option (Grid 12) := box12263_9_gram22_run0Rows.map Grid.ofRows
private theorem box12263_9_gram22_run0_eq : (box12263_9_gram16_right.bind (run row12263Orientation.signs 18 0x3210219772b6b2963276b985956272919271213063a832a8a8b682b565b8a8b787b6b286)) = box12263_9_gram22_run0 := by decide +kernel

private theorem box12263_9_gram22_run : box12263_9_gram16_right.bind (run row12263Orientation.signs 18 0x3210219772b6b2963276b985956272919271213063a832a8a8b682b565b8a8b787b6b286) = box12263_9_gram22_run0 :=
  box12263_9_gram22_run0_eq

def box12263_9_gram22 : Tree 12 := .close 18 0x3210219772b6b2963276b985956272919271213063a832a8a8b682b565b8a8b787b6b286
private theorem box12263_9_gram22_checked : box12263_9_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram22_run (by decide +kernel)

def box12263_9_gram16 : Tree 12 := .split 2 0x82b5b2a5 8 11 (-184461637789601) box12263_9_gram17 box12263_9_gram22
private theorem box12263_9_gram16_checked : box12263_9_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram16_run box12263_9_gram16_left_eq box12263_9_gram16_right_eq box12263_9_gram17_checked box12263_9_gram22_checked

def box12263_9_gram12 : Tree 12 := .split 0 0x0 6 8 (-46338011280155) box12263_9_gram13 box12263_9_gram16
private theorem box12263_9_gram12_checked : box12263_9_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram12_run box12263_9_gram12_left_eq box12263_9_gram12_right_eq box12263_9_gram13_checked box12263_9_gram16_checked

private def box12263_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram11_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_9_gram23_run0 : Option (Grid 12) := box12263_9_gram23_run0Rows.map Grid.ofRows
private theorem box12263_9_gram23_run0_eq : (box12263_9_gram11_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_9_gram23_run0 := by decide +kernel

private theorem box12263_9_gram23_run : box12263_9_gram11_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_9_gram23_run0 :=
  box12263_9_gram23_run0_eq

private def box12263_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram23_run0 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box12263_9_gram23_left : Option (Grid 12) := box12263_9_gram23_leftRows.map Grid.ofRows
private theorem box12263_9_gram23_left_eq : splitChild? row12263Orientation.signs box12263_9_gram23_run0 0 0 6 8 (-46338011280155) false = box12263_9_gram23_left := by decide +kernel

private def box12263_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram23_run0 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box12263_9_gram23_right : Option (Grid 12) := box12263_9_gram23_rightRows.map Grid.ofRows
private theorem box12263_9_gram23_right_eq : splitChild? row12263Orientation.signs box12263_9_gram23_run0 0 0 6 8 (-46338011280155) true = box12263_9_gram23_right := by decide +kernel

private def box12263_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram23_left.bind (run row12263Orientation.signs 2 0x958665b8))).map Grid.toRows)
private def box12263_9_gram24_run0 : Option (Grid 12) := box12263_9_gram24_run0Rows.map Grid.ofRows
private theorem box12263_9_gram24_run0_eq : (box12263_9_gram23_left.bind (run row12263Orientation.signs 2 0x958665b8)) = box12263_9_gram24_run0 := by decide +kernel

private theorem box12263_9_gram24_run : box12263_9_gram23_left.bind (run row12263Orientation.signs 2 0x958665b8) = box12263_9_gram24_run0 :=
  box12263_9_gram24_run0_eq

private def box12263_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram24_run0 0 0 8 11 (-138420428953119) false).map Grid.toRows)
private def box12263_9_gram24_left : Option (Grid 12) := box12263_9_gram24_leftRows.map Grid.ofRows
private theorem box12263_9_gram24_left_eq : splitChild? row12263Orientation.signs box12263_9_gram24_run0 0 0 8 11 (-138420428953119) false = box12263_9_gram24_left := by decide +kernel

private def box12263_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram24_run0 0 0 8 11 (-138420428953119) true).map Grid.toRows)
private def box12263_9_gram24_right : Option (Grid 12) := box12263_9_gram24_rightRows.map Grid.ofRows
private theorem box12263_9_gram24_right_eq : splitChild? row12263Orientation.signs box12263_9_gram24_run0 0 0 8 11 (-138420428953119) true = box12263_9_gram24_right := by decide +kernel

private def box12263_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram24_left.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b986b985))).map Grid.toRows)
private def box12263_9_gram25_run0 : Option (Grid 12) := box12263_9_gram25_run0Rows.map Grid.ofRows
private theorem box12263_9_gram25_run0_eq : (box12263_9_gram24_left.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b986b985)) = box12263_9_gram25_run0 := by decide +kernel

private theorem box12263_9_gram25_run : box12263_9_gram24_left.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b986b985) = box12263_9_gram25_run0 :=
  box12263_9_gram25_run0_eq

def box12263_9_gram25 : Tree 12 := .close 12 0xb28682b5b28582a332102197a8b697b672b6b296b986b985
private theorem box12263_9_gram25_checked : box12263_9_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram25_run (by decide +kernel)

private def box12263_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram24_right.bind (run row12263Orientation.signs 10 0x928682b5927121303210219772b6b296b986b985))).map Grid.toRows)
private def box12263_9_gram26_run0 : Option (Grid 12) := box12263_9_gram26_run0Rows.map Grid.ofRows
private theorem box12263_9_gram26_run0_eq : (box12263_9_gram24_right.bind (run row12263Orientation.signs 10 0x928682b5927121303210219772b6b296b986b985)) = box12263_9_gram26_run0 := by decide +kernel

private theorem box12263_9_gram26_run : box12263_9_gram24_right.bind (run row12263Orientation.signs 10 0x928682b5927121303210219772b6b296b986b985) = box12263_9_gram26_run0 :=
  box12263_9_gram26_run0_eq

def box12263_9_gram26 : Tree 12 := .close 10 0x928682b5927121303210219772b6b296b986b985
private theorem box12263_9_gram26_checked : box12263_9_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram26_run (by decide +kernel)

def box12263_9_gram24 : Tree 12 := .split 2 0x958665b8 8 11 (-138420428953119) box12263_9_gram25 box12263_9_gram26
private theorem box12263_9_gram24_checked : box12263_9_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram24_run box12263_9_gram24_left_eq box12263_9_gram24_right_eq box12263_9_gram25_checked box12263_9_gram26_checked

private def box12263_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram23_right.bind (run row12263Orientation.signs 32 0x321032a82197a2b682b672b6b28682b5b285917482a3927121303210219772b697a6b28682b59271a9b672b6b28682b5b985a9b79586b286b985826565b865a8a8b69586))).map Grid.toRows)
private def box12263_9_gram27_run0 : Option (Grid 12) := box12263_9_gram27_run0Rows.map Grid.ofRows
private theorem box12263_9_gram27_run0_eq : (box12263_9_gram23_right.bind (run row12263Orientation.signs 32 0x321032a82197a2b682b672b6b28682b5b285917482a3927121303210219772b697a6b28682b59271a9b672b6b28682b5b985a9b79586b286b985826565b865a8a8b69586)) = box12263_9_gram27_run0 := by decide +kernel

private def box12263_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram27_run0.bind (run row12263Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box12263_9_gram27_run32 : Option (Grid 12) := box12263_9_gram27_run32Rows.map Grid.ofRows
private theorem box12263_9_gram27_run32_eq : (box12263_9_gram27_run0.bind (run row12263Orientation.signs 2 0x321032a8)) = box12263_9_gram27_run32 := by decide +kernel

private theorem box12263_9_gram27_run : box12263_9_gram23_right.bind (run row12263Orientation.signs 34 0x321032a82197a2b682b672b6b28682b5b285917482a3927121303210219772b697a6b28682b59271a9b672b6b28682b5b985a9b79586b286b985826565b865a8a8b69586) = box12263_9_gram27_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0x321032a82197a2b682b672b6b28682b5b285917482a3927121303210219772b697a6b28682b59271a9b672b6b28682b5b985a9b79586b286b985826565b865a8a8b69586 box12263_9_gram27_run0_eq (box12263_9_gram27_run32_eq)

def box12263_9_gram27 : Tree 12 := .close 34 0x321032a82197a2b682b672b6b28682b5b285917482a3927121303210219772b697a6b28682b59271a9b672b6b28682b5b985a9b79586b286b985826565b865a8a8b69586
private theorem box12263_9_gram27_checked : box12263_9_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram27_run (by decide +kernel)

def box12263_9_gram23 : Tree 12 := .split 2 0xa8b787b6 6 8 (-46338011280155) box12263_9_gram24 box12263_9_gram27
private theorem box12263_9_gram23_checked : box12263_9_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram23_run box12263_9_gram23_left_eq box12263_9_gram23_right_eq box12263_9_gram24_checked box12263_9_gram27_checked

def box12263_9_gram11 : Tree 12 := .split 0 0x0 8 11 (-161441033371360) box12263_9_gram12 box12263_9_gram23
private theorem box12263_9_gram11_checked : box12263_9_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram11_run box12263_9_gram11_left_eq box12263_9_gram11_right_eq box12263_9_gram12_checked box12263_9_gram23_checked

def box12263_9_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-69358615698396) box12263_9_gram6 box12263_9_gram11
private theorem box12263_9_gram5_checked : box12263_9_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram5_run box12263_9_gram5_left_eq box12263_9_gram5_right_eq box12263_9_gram6_checked box12263_9_gram11_checked

private theorem box12263_9_gram28_run : box12263_9_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_9_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_9_gram4_right

private def box12263_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram4_right 0 0 6 8 (-69358615698396) false).map Grid.toRows)
private def box12263_9_gram28_left : Option (Grid 12) := box12263_9_gram28_leftRows.map Grid.ofRows
private theorem box12263_9_gram28_left_eq : splitChild? row12263Orientation.signs box12263_9_gram4_right 0 0 6 8 (-69358615698396) false = box12263_9_gram28_left := by decide +kernel

private def box12263_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram4_right 0 0 6 8 (-69358615698396) true).map Grid.toRows)
private def box12263_9_gram28_right : Option (Grid 12) := box12263_9_gram28_rightRows.map Grid.ofRows
private theorem box12263_9_gram28_right_eq : splitChild? row12263Orientation.signs box12263_9_gram4_right 0 0 6 8 (-69358615698396) true = box12263_9_gram28_right := by decide +kernel

private def box12263_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram28_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896))).map Grid.toRows)
private def box12263_9_gram29_run0 : Option (Grid 12) := box12263_9_gram29_run0Rows.map Grid.ofRows
private theorem box12263_9_gram29_run0_eq : (box12263_9_gram28_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896)) = box12263_9_gram29_run0 := by decide +kernel

private theorem box12263_9_gram29_run : box12263_9_gram28_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896) = box12263_9_gram29_run0 :=
  box12263_9_gram29_run0_eq

private def box12263_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram29_run0 0 0 8 11 (-82523723497291) false).map Grid.toRows)
private def box12263_9_gram29_left : Option (Grid 12) := box12263_9_gram29_leftRows.map Grid.ofRows
private theorem box12263_9_gram29_left_eq : splitChild? row12263Orientation.signs box12263_9_gram29_run0 0 0 8 11 (-82523723497291) false = box12263_9_gram29_left := by decide +kernel

private def box12263_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram29_run0 0 0 8 11 (-82523723497291) true).map Grid.toRows)
private def box12263_9_gram29_right : Option (Grid 12) := box12263_9_gram29_rightRows.map Grid.ofRows
private theorem box12263_9_gram29_right_eq : splitChild? row12263Orientation.signs box12263_9_gram29_run0 0 0 8 11 (-82523723497291) true = box12263_9_gram29_right := by decide +kernel

private def box12263_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram29_left.bind (run row12263Orientation.signs 1 0xb985))).map Grid.toRows)
private def box12263_9_gram30_run0 : Option (Grid 12) := box12263_9_gram30_run0Rows.map Grid.ofRows
private theorem box12263_9_gram30_run0_eq : (box12263_9_gram29_left.bind (run row12263Orientation.signs 1 0xb985)) = box12263_9_gram30_run0 := by decide +kernel

private theorem box12263_9_gram30_run : box12263_9_gram29_left.bind (run row12263Orientation.signs 1 0xb985) = box12263_9_gram30_run0 :=
  box12263_9_gram30_run0_eq

private def box12263_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram30_run0 0 0 6 8 (-92379220116637) false).map Grid.toRows)
private def box12263_9_gram30_left : Option (Grid 12) := box12263_9_gram30_leftRows.map Grid.ofRows
private theorem box12263_9_gram30_left_eq : splitChild? row12263Orientation.signs box12263_9_gram30_run0 0 0 6 8 (-92379220116637) false = box12263_9_gram30_left := by decide +kernel

private def box12263_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram30_run0 0 0 6 8 (-92379220116637) true).map Grid.toRows)
private def box12263_9_gram30_right : Option (Grid 12) := box12263_9_gram30_rightRows.map Grid.ofRows
private theorem box12263_9_gram30_right_eq : splitChild? row12263Orientation.signs box12263_9_gram30_run0 0 0 6 8 (-92379220116637) true = box12263_9_gram30_right := by decide +kernel

private def box12263_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram30_left.bind (run row12263Orientation.signs 2 0xb896b986))).map Grid.toRows)
private def box12263_9_gram31_run0 : Option (Grid 12) := box12263_9_gram31_run0Rows.map Grid.ofRows
private theorem box12263_9_gram31_run0_eq : (box12263_9_gram30_left.bind (run row12263Orientation.signs 2 0xb896b986)) = box12263_9_gram31_run0 := by decide +kernel

private theorem box12263_9_gram31_run : box12263_9_gram30_left.bind (run row12263Orientation.signs 2 0xb896b986) = box12263_9_gram31_run0 :=
  box12263_9_gram31_run0_eq

def box12263_9_gram31 : Tree 12 := .close 2 0xb896b986
private theorem box12263_9_gram31_checked : box12263_9_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram31_run (by decide +kernel)

private def box12263_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram30_right.bind (run row12263Orientation.signs 10 0x649884b764b7b49797b687b687a6b896a896b986))).map Grid.toRows)
private def box12263_9_gram32_run0 : Option (Grid 12) := box12263_9_gram32_run0Rows.map Grid.ofRows
private theorem box12263_9_gram32_run0_eq : (box12263_9_gram30_right.bind (run row12263Orientation.signs 10 0x649884b764b7b49797b687b687a6b896a896b986)) = box12263_9_gram32_run0 := by decide +kernel

private theorem box12263_9_gram32_run : box12263_9_gram30_right.bind (run row12263Orientation.signs 10 0x649884b764b7b49797b687b687a6b896a896b986) = box12263_9_gram32_run0 :=
  box12263_9_gram32_run0_eq

def box12263_9_gram32 : Tree 12 := .close 10 0x649884b764b7b49797b687b687a6b896a896b986
private theorem box12263_9_gram32_checked : box12263_9_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram32_run (by decide +kernel)

def box12263_9_gram30 : Tree 12 := .split 1 0xb985 6 8 (-92379220116637) box12263_9_gram31 box12263_9_gram32
private theorem box12263_9_gram30_checked : box12263_9_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram30_run box12263_9_gram30_left_eq box12263_9_gram30_right_eq box12263_9_gram31_checked box12263_9_gram32_checked

private def box12263_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram29_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986))).map Grid.toRows)
private def box12263_9_gram33_run0 : Option (Grid 12) := box12263_9_gram33_run0Rows.map Grid.ofRows
private theorem box12263_9_gram33_run0_eq : (box12263_9_gram29_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986)) = box12263_9_gram33_run0 := by decide +kernel

private theorem box12263_9_gram33_run : box12263_9_gram29_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986) = box12263_9_gram33_run0 :=
  box12263_9_gram33_run0_eq

def box12263_9_gram33 : Tree 12 := .close 9 0xa894a964649884b7b497a9b6a8b687b6b986
private theorem box12263_9_gram33_checked : box12263_9_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram33_run (by decide +kernel)

def box12263_9_gram29 : Tree 12 := .split 7 0xb8a687a6a8b6b8a6a8b787b6a896 8 11 (-82523723497291) box12263_9_gram30 box12263_9_gram33
private theorem box12263_9_gram29_checked : box12263_9_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram29_run box12263_9_gram29_left_eq box12263_9_gram29_right_eq box12263_9_gram30_checked box12263_9_gram33_checked

private def box12263_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram28_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_9_gram34_run0 : Option (Grid 12) := box12263_9_gram34_run0Rows.map Grid.ofRows
private theorem box12263_9_gram34_run0_eq : (box12263_9_gram28_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_9_gram34_run0 := by decide +kernel

private theorem box12263_9_gram34_run : box12263_9_gram28_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_9_gram34_run0 :=
  box12263_9_gram34_run0_eq

private def box12263_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram34_run0 0 0 8 11 (-69358615698396) false).map Grid.toRows)
private def box12263_9_gram34_left : Option (Grid 12) := box12263_9_gram34_leftRows.map Grid.ofRows
private theorem box12263_9_gram34_left_eq : splitChild? row12263Orientation.signs box12263_9_gram34_run0 0 0 8 11 (-69358615698396) false = box12263_9_gram34_left := by decide +kernel

private def box12263_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram34_run0 0 0 8 11 (-69358615698396) true).map Grid.toRows)
private def box12263_9_gram34_right : Option (Grid 12) := box12263_9_gram34_rightRows.map Grid.ofRows
private theorem box12263_9_gram34_right_eq : splitChild? row12263Orientation.signs box12263_9_gram34_run0 0 0 8 11 (-69358615698396) true = box12263_9_gram34_right := by decide +kernel

private theorem box12263_9_gram35_run : box12263_9_gram34_left.bind (run row12263Orientation.signs 0 0x0) = box12263_9_gram34_left :=
  run_from_zero row12263Orientation.signs 0 box12263_9_gram34_left

private def box12263_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram34_left 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box12263_9_gram35_left : Option (Grid 12) := box12263_9_gram35_leftRows.map Grid.ofRows
private theorem box12263_9_gram35_left_eq : splitChild? row12263Orientation.signs box12263_9_gram34_left 0 0 6 8 (-46338011280155) false = box12263_9_gram35_left := by decide +kernel

private def box12263_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram34_left 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box12263_9_gram35_right : Option (Grid 12) := box12263_9_gram35_rightRows.map Grid.ofRows
private theorem box12263_9_gram35_right_eq : splitChild? row12263Orientation.signs box12263_9_gram34_left 0 0 6 8 (-46338011280155) true = box12263_9_gram35_right := by decide +kernel

private def box12263_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram35_left.bind (run row12263Orientation.signs 17 0xb698b896b986b985b8969586b98565b865a8b8a6a896a986958665b865a8a8b6a896))).map Grid.toRows)
private def box12263_9_gram36_run0 : Option (Grid 12) := box12263_9_gram36_run0Rows.map Grid.ofRows
private theorem box12263_9_gram36_run0_eq : (box12263_9_gram35_left.bind (run row12263Orientation.signs 17 0xb698b896b986b985b8969586b98565b865a8b8a6a896a986958665b865a8a8b6a896)) = box12263_9_gram36_run0 := by decide +kernel

private theorem box12263_9_gram36_run : box12263_9_gram35_left.bind (run row12263Orientation.signs 17 0xb698b896b986b985b8969586b98565b865a8b8a6a896a986958665b865a8a8b6a896) = box12263_9_gram36_run0 :=
  box12263_9_gram36_run0_eq

def box12263_9_gram36 : Tree 12 := .close 17 0xb698b896b986b985b8969586b98565b865a8b8a6a896a986958665b865a8a8b6a896
private theorem box12263_9_gram36_checked : box12263_9_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram36_run (by decide +kernel)

private def box12263_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram35_right.bind (run row12263Orientation.signs 32 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210219772b6b2969271903121303210219772b6b296917497a6a19493b8a9b6b9a6928682b5b2a5b985a9b6a986a5869586b98565b863b865a8b387a8b687b69586))).map Grid.toRows)
private def box12263_9_gram37_run0 : Option (Grid 12) := box12263_9_gram37_run0Rows.map Grid.ofRows
private theorem box12263_9_gram37_run0_eq : (box12263_9_gram35_right.bind (run row12263Orientation.signs 32 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210219772b6b2969271903121303210219772b6b296917497a6a19493b8a9b6b9a6928682b5b2a5b985a9b6a986a5869586b98565b863b865a8b387a8b687b69586)) = box12263_9_gram37_run0 := by decide +kernel

private def box12263_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram37_run0.bind (run row12263Orientation.signs 24 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210))).map Grid.toRows)
private def box12263_9_gram37_run32 : Option (Grid 12) := box12263_9_gram37_run32Rows.map Grid.ofRows
private theorem box12263_9_gram37_run32_eq : (box12263_9_gram37_run0.bind (run row12263Orientation.signs 24 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210)) = box12263_9_gram37_run32 := by decide +kernel

private theorem box12263_9_gram37_run : box12263_9_gram35_right.bind (run row12263Orientation.signs 56 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210219772b6b2969271903121303210219772b6b296917497a6a19493b8a9b6b9a6928682b5b2a5b985a9b6a986a5869586b98565b863b865a8b387a8b687b69586) = box12263_9_gram37_run32 :=
  run_from_eq row12263Orientation.signs 32 24 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210219772b6b2969271903121303210219772b6b296917497a6a19493b8a9b6b9a6928682b5b2a5b985a9b6a986a5869586b98565b863b865a8b387a8b687b69586 box12263_9_gram37_run0_eq (box12263_9_gram37_run32_eq)

def box12263_9_gram37 : Tree 12 := .close 56 0x3190931091a49062a13260329231213093103210219772b6b29690626032927121303210219772b6b296927121303210219772b6b2969271903121303210219772b6b296917497a6a19493b8a9b6b9a6928682b5b2a5b985a9b6a986a5869586b98565b863b865a8b387a8b687b69586
private theorem box12263_9_gram37_checked : box12263_9_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram37_run (by decide +kernel)

def box12263_9_gram35 : Tree 12 := .split 0 0x0 6 8 (-46338011280155) box12263_9_gram36 box12263_9_gram37
private theorem box12263_9_gram35_checked : box12263_9_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box12263_9_gram35_run box12263_9_gram35_left_eq box12263_9_gram35_right_eq box12263_9_gram36_checked box12263_9_gram37_checked

private def box12263_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram34_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083))).map Grid.toRows)
private def box12263_9_gram38_run0 : Option (Grid 12) := box12263_9_gram38_run0Rows.map Grid.ofRows
private theorem box12263_9_gram38_run0_eq : (box12263_9_gram34_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083)) = box12263_9_gram38_run0 := by decide +kernel

private theorem box12263_9_gram38_run : box12263_9_gram34_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083) = box12263_9_gram38_run0 :=
  box12263_9_gram38_run0_eq

private def box12263_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram38_run0 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box12263_9_gram38_left : Option (Grid 12) := box12263_9_gram38_leftRows.map Grid.ofRows
private theorem box12263_9_gram38_left_eq : splitChild? row12263Orientation.signs box12263_9_gram38_run0 0 0 6 8 (-46338011280155) false = box12263_9_gram38_left := by decide +kernel

private def box12263_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_9_gram38_run0 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box12263_9_gram38_right : Option (Grid 12) := box12263_9_gram38_rightRows.map Grid.ofRows
private theorem box12263_9_gram38_right_eq : splitChild? row12263Orientation.signs box12263_9_gram38_run0 0 0 6 8 (-46338011280155) true = box12263_9_gram38_right := by decide +kernel

private def box12263_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram38_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_9_gram39_run0 : Option (Grid 12) := box12263_9_gram39_run0Rows.map Grid.ofRows
private theorem box12263_9_gram39_run0_eq : (box12263_9_gram38_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_9_gram39_run0 := by decide +kernel

private theorem box12263_9_gram39_run : box12263_9_gram38_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_9_gram39_run0 :=
  box12263_9_gram39_run0_eq

def box12263_9_gram39 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_9_gram39_checked : box12263_9_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box12263_9_gram39_run (by decide +kernel)

private def box12263_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram38_right.bind (run row12263Orientation.signs 32 0x9130931093b8b38787a6a894b98390629231903184a084909130213093103210219772b6b286a086a083a0b29062903193b860b8b387a8b687b6b9a682a6b986a9869286b08682b5b2a5))).map Grid.toRows)
private def box12263_9_gram40_run0 : Option (Grid 12) := box12263_9_gram40_run0Rows.map Grid.ofRows
private theorem box12263_9_gram40_run0_eq : (box12263_9_gram38_right.bind (run row12263Orientation.signs 32 0x9130931093b8b38787a6a894b98390629231903184a084909130213093103210219772b6b286a086a083a0b29062903193b860b8b387a8b687b6b9a682a6b986a9869286b08682b5b2a5)) = box12263_9_gram40_run0 := by decide +kernel

private def box12263_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_9_gram40_run0.bind (run row12263Orientation.signs 5 0x9130931093b8b38787a6))).map Grid.toRows)
private def box12263_9_gram40_run32 : Option (Grid 12) := box12263_9_gram40_run32Rows.map Grid.ofRows
private theorem box12263_9_gram40_run32_eq : (box12263_9_gram40_run0.bind (run row12263Orientation.signs 5 0x9130931093b8b38787a6)) = box12263_9_gram40_run32 := by decide +kernel

private theorem box12263_9_gram40_run : box12263_9_gram38_right.bind (run row12263Orientation.signs 37 0x9130931093b8b38787a6a894b98390629231903184a084909130213093103210219772b6b286a086a083a0b29062903193b860b8b387a8b687b6b9a682a6b986a9869286b08682b5b2a5) = box12263_9_gram40_run32 :=
  run_from_eq row12263Orientation.signs 32 5 0x9130931093b8b38787a6a894b98390629231903184a084909130213093103210219772b6b286a086a083a0b29062903193b860b8b387a8b687b6b9a682a6b986a9869286b08682b5b2a5 box12263_9_gram40_run0_eq (box12263_9_gram40_run32_eq)

def box12263_9_gram40 : Tree 12 := .close 37 0x9130931093b8b38787a6a894b98390629231903184a084909130213093103210219772b6b286a086a083a0b29062903193b860b8b387a8b687b6b9a682a6b986a9869286b08682b5b2a5
private theorem box12263_9_gram40_checked : box12263_9_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box12263_9_gram40_run (by decide +kernel)

def box12263_9_gram38 : Tree 12 := .split 4 0xa586a8b6b085b083 6 8 (-46338011280155) box12263_9_gram39 box12263_9_gram40
private theorem box12263_9_gram38_checked : box12263_9_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram38_run box12263_9_gram38_left_eq box12263_9_gram38_right_eq box12263_9_gram39_checked box12263_9_gram40_checked

def box12263_9_gram34 : Tree 12 := .split 2 0xa8b787b6 8 11 (-69358615698396) box12263_9_gram35 box12263_9_gram38
private theorem box12263_9_gram34_checked : box12263_9_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram34_run box12263_9_gram34_left_eq box12263_9_gram34_right_eq box12263_9_gram35_checked box12263_9_gram38_checked

def box12263_9_gram28 : Tree 12 := .split 0 0x0 6 8 (-69358615698396) box12263_9_gram29 box12263_9_gram34
private theorem box12263_9_gram28_checked : box12263_9_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram28_run box12263_9_gram28_left_eq box12263_9_gram28_right_eq box12263_9_gram29_checked box12263_9_gram34_checked

def box12263_9_gram4 : Tree 12 := .split 10 0x9580904140314310403143104031431040314310 8 11 (-115399824534878) box12263_9_gram5 box12263_9_gram28
private theorem box12263_9_gram4_checked : box12263_9_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_9_gram4_run box12263_9_gram4_left_eq box12263_9_gram4_right_eq box12263_9_gram5_checked box12263_9_gram28_checked

def box12263_9_gram0 : Tree 12 := .split 17 0x927140312130321021303210213032104391937121303210649772b6b976a9749174 6 8 (-115399824534878) box12263_9_gram1 box12263_9_gram4
private theorem box12263_9_gram0_checked : box12263_9_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_9_start = true :=
  Tree.checkToFrom_split_eq box12263_9_gram0_run box12263_9_gram0_left_eq box12263_9_gram0_right_eq box12263_9_gram1_checked box12263_9_gram4_checked

def box12263_9 : CoherenceTree 12 := .box box12263_9_gram0

theorem box12263_9_checked : box12263_9.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12263_9_gram0)
    box12263_9_start_eq box12263_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
