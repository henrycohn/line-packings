module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10459_4_start : Option (Grid 12) := box10459_4_startRows.map Grid.ofRows
private theorem box10459_4_start_eq : (some (angleStart row10459Pattern row10459Cuts (205265626766245, 205635062673177))) = box10459_4_start := by decide +kernel

private def box10459_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270))).map Grid.toRows)
private def box10459_4_gram0_run0 : Option (Grid 12) := box10459_4_gram0_run0Rows.map Grid.ofRows
private theorem box10459_4_gram0_run0_eq : (box10459_4_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270)) = box10459_4_gram0_run0 := by decide +kernel

private theorem box10459_4_gram0_run : box10459_4_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270) = box10459_4_gram0_run0 :=
  box10459_4_gram0_run0_eq

private def box10459_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram0_run0 0 0 4 7 (-116820359830849) false).map Grid.toRows)
private def box10459_4_gram0_left : Option (Grid 12) := box10459_4_gram0_leftRows.map Grid.ofRows
private theorem box10459_4_gram0_left_eq : splitChild? row10459Orientation.signs box10459_4_gram0_run0 0 0 4 7 (-116820359830849) false = box10459_4_gram0_left := by decide +kernel

private def box10459_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram0_run0 0 0 4 7 (-116820359830849) true).map Grid.toRows)
private def box10459_4_gram0_right : Option (Grid 12) := box10459_4_gram0_rightRows.map Grid.ofRows
private theorem box10459_4_gram0_right_eq : splitChild? row10459Orientation.signs box10459_4_gram0_run0 0 0 4 7 (-116820359830849) true = box10459_4_gram0_right := by decide +kernel

private def box10459_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_4_gram1_run0 : Option (Grid 12) := box10459_4_gram1_run0Rows.map Grid.ofRows
private theorem box10459_4_gram1_run0_eq : (box10459_4_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_4_gram1_run0 := by decide +kernel

private theorem box10459_4_gram1_run : box10459_4_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_4_gram1_run0 :=
  box10459_4_gram1_run0_eq

def box10459_4_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_4_gram1_checked : box10459_4_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_4_gram1_run (by decide +kernel)

private def box10459_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram0_right.bind (run row10459Orientation.signs 9 0xa97440314380431040314380431040314380))).map Grid.toRows)
private def box10459_4_gram2_run0 : Option (Grid 12) := box10459_4_gram2_run0Rows.map Grid.ofRows
private theorem box10459_4_gram2_run0_eq : (box10459_4_gram0_right.bind (run row10459Orientation.signs 9 0xa97440314380431040314380431040314380)) = box10459_4_gram2_run0 := by decide +kernel

private theorem box10459_4_gram2_run : box10459_4_gram0_right.bind (run row10459Orientation.signs 9 0xa97440314380431040314380431040314380) = box10459_4_gram2_run0 :=
  box10459_4_gram2_run0_eq

private def box10459_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram2_run0 0 0 3 4 (91021476941440) false).map Grid.toRows)
private def box10459_4_gram2_left : Option (Grid 12) := box10459_4_gram2_leftRows.map Grid.ofRows
private theorem box10459_4_gram2_left_eq : splitChild? row10459Orientation.signs box10459_4_gram2_run0 0 0 3 4 (91021476941440) false = box10459_4_gram2_left := by decide +kernel

private def box10459_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram2_run0 0 0 3 4 (91021476941440) true).map Grid.toRows)
private def box10459_4_gram2_right : Option (Grid 12) := box10459_4_gram2_rightRows.map Grid.ofRows
private theorem box10459_4_gram2_right_eq : splitChild? row10459Orientation.signs box10459_4_gram2_run0 0 0 3 4 (91021476941440) true = box10459_4_gram2_right := by decide +kernel

private def box10459_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram2_left.bind (run row10459Orientation.signs 13 0x42104031438040314380a1838031403143808143403143804031))).map Grid.toRows)
private def box10459_4_gram3_run0 : Option (Grid 12) := box10459_4_gram3_run0Rows.map Grid.ofRows
private theorem box10459_4_gram3_run0_eq : (box10459_4_gram2_left.bind (run row10459Orientation.signs 13 0x42104031438040314380a1838031403143808143403143804031)) = box10459_4_gram3_run0 := by decide +kernel

private theorem box10459_4_gram3_run : box10459_4_gram2_left.bind (run row10459Orientation.signs 13 0x42104031438040314380a1838031403143808143403143804031) = box10459_4_gram3_run0 :=
  box10459_4_gram3_run0_eq

private def box10459_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram3_run0 0 0 4 7 (-78263018015161) false).map Grid.toRows)
private def box10459_4_gram3_left : Option (Grid 12) := box10459_4_gram3_leftRows.map Grid.ofRows
private theorem box10459_4_gram3_left_eq : splitChild? row10459Orientation.signs box10459_4_gram3_run0 0 0 4 7 (-78263018015161) false = box10459_4_gram3_left := by decide +kernel

private def box10459_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram3_run0 0 0 4 7 (-78263018015161) true).map Grid.toRows)
private def box10459_4_gram3_right : Option (Grid 12) := box10459_4_gram3_rightRows.map Grid.ofRows
private theorem box10459_4_gram3_right_eq : splitChild? row10459Orientation.signs box10459_4_gram3_run0 0 0 4 7 (-78263018015161) true = box10459_4_gram3_right := by decide +kernel

private def box10459_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram3_left.bind (run row10459Orientation.signs 3 0x7054a04154a7))).map Grid.toRows)
private def box10459_4_gram4_run0 : Option (Grid 12) := box10459_4_gram4_run0Rows.map Grid.ofRows
private theorem box10459_4_gram4_run0_eq : (box10459_4_gram3_left.bind (run row10459Orientation.signs 3 0x7054a04154a7)) = box10459_4_gram4_run0 := by decide +kernel

private theorem box10459_4_gram4_run : box10459_4_gram3_left.bind (run row10459Orientation.signs 3 0x7054a04154a7) = box10459_4_gram4_run0 :=
  box10459_4_gram4_run0_eq

private def box10459_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram4_run0 0 0 3 4 (68133938857597) false).map Grid.toRows)
private def box10459_4_gram4_left : Option (Grid 12) := box10459_4_gram4_leftRows.map Grid.ofRows
private theorem box10459_4_gram4_left_eq : splitChild? row10459Orientation.signs box10459_4_gram4_run0 0 0 3 4 (68133938857597) false = box10459_4_gram4_left := by decide +kernel

private def box10459_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram4_run0 0 0 3 4 (68133938857597) true).map Grid.toRows)
private def box10459_4_gram4_right : Option (Grid 12) := box10459_4_gram4_rightRows.map Grid.ofRows
private theorem box10459_4_gram4_right_eq : splitChild? row10459Orientation.signs box10459_4_gram4_run0 0 0 3 4 (68133938857597) true = box10459_4_gram4_right := by decide +kernel

private def box10459_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram4_left.bind (run row10459Orientation.signs 28 0xb0a8b052a052a2b0b2a0ba80a840a0b8b0a8a254a0435043b052b2714380427021704210b18453745074b4a3708340838743814380437043))).map Grid.toRows)
private def box10459_4_gram5_run0 : Option (Grid 12) := box10459_4_gram5_run0Rows.map Grid.ofRows
private theorem box10459_4_gram5_run0_eq : (box10459_4_gram4_left.bind (run row10459Orientation.signs 28 0xb0a8b052a052a2b0b2a0ba80a840a0b8b0a8a254a0435043b052b2714380427021704210b18453745074b4a3708340838743814380437043)) = box10459_4_gram5_run0 := by decide +kernel

private theorem box10459_4_gram5_run : box10459_4_gram4_left.bind (run row10459Orientation.signs 28 0xb0a8b052a052a2b0b2a0ba80a840a0b8b0a8a254a0435043b052b2714380427021704210b18453745074b4a3708340838743814380437043) = box10459_4_gram5_run0 :=
  box10459_4_gram5_run0_eq

def box10459_4_gram5 : Tree 12 := .close 28 0xb0a8b052a052a2b0b2a0ba80a840a0b8b0a8a254a0435043b052b2714380427021704210b18453745074b4a3708340838743814380437043
private theorem box10459_4_gram5_checked : box10459_4_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_4_gram5_run (by decide +kernel)

private def box10459_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram4_right.bind (run row10459Orientation.signs 15 0x32404210213032404210213032404210b184b4a3b3a8a840a04380434031))).map Grid.toRows)
private def box10459_4_gram6_run0 : Option (Grid 12) := box10459_4_gram6_run0Rows.map Grid.ofRows
private theorem box10459_4_gram6_run0_eq : (box10459_4_gram4_right.bind (run row10459Orientation.signs 15 0x32404210213032404210213032404210b184b4a3b3a8a840a04380434031)) = box10459_4_gram6_run0 := by decide +kernel

private theorem box10459_4_gram6_run : box10459_4_gram4_right.bind (run row10459Orientation.signs 15 0x32404210213032404210213032404210b184b4a3b3a8a840a04380434031) = box10459_4_gram6_run0 :=
  box10459_4_gram6_run0_eq

private def box10459_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram6_run0 0 0 4 7 (-97541688923005) false).map Grid.toRows)
private def box10459_4_gram6_left : Option (Grid 12) := box10459_4_gram6_leftRows.map Grid.ofRows
private theorem box10459_4_gram6_left_eq : splitChild? row10459Orientation.signs box10459_4_gram6_run0 0 0 4 7 (-97541688923005) false = box10459_4_gram6_left := by decide +kernel

private def box10459_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_4_gram6_run0 0 0 4 7 (-97541688923005) true).map Grid.toRows)
private def box10459_4_gram6_right : Option (Grid 12) := box10459_4_gram6_rightRows.map Grid.ofRows
private theorem box10459_4_gram6_right_eq : splitChild? row10459Orientation.signs box10459_4_gram6_run0 0 0 4 7 (-97541688923005) true = box10459_4_gram6_right := by decide +kernel

private def box10459_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram6_left.bind (run row10459Orientation.signs 27 0x408280428231423142a0a280a84021303210218782b5a074b2a3704387408540324054a774a55074a2544231324054a7427387437043))).map Grid.toRows)
private def box10459_4_gram7_run0 : Option (Grid 12) := box10459_4_gram7_run0Rows.map Grid.ofRows
private theorem box10459_4_gram7_run0_eq : (box10459_4_gram6_left.bind (run row10459Orientation.signs 27 0x408280428231423142a0a280a84021303210218782b5a074b2a3704387408540324054a774a55074a2544231324054a7427387437043)) = box10459_4_gram7_run0 := by decide +kernel

private theorem box10459_4_gram7_run : box10459_4_gram6_left.bind (run row10459Orientation.signs 27 0x408280428231423142a0a280a84021303210218782b5a074b2a3704387408540324054a774a55074a2544231324054a7427387437043) = box10459_4_gram7_run0 :=
  box10459_4_gram7_run0_eq

def box10459_4_gram7 : Tree 12 := .close 27 0x408280428231423142a0a280a84021303210218782b5a074b2a3704387408540324054a774a55074a2544231324054a7427387437043
private theorem box10459_4_gram7_checked : box10459_4_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_4_gram7_run (by decide +kernel)

private def box10459_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram6_right.bind (run row10459Orientation.signs 32 0xb0525042b271b7a042a0b1a0ba80a280a840a14080baa0b8b0a882b5a174b2a371838743b052b271a840874085403240b3a854a7a374a07450747143704342712130))).map Grid.toRows)
private def box10459_4_gram8_run0 : Option (Grid 12) := box10459_4_gram8_run0Rows.map Grid.ofRows
private theorem box10459_4_gram8_run0_eq : (box10459_4_gram6_right.bind (run row10459Orientation.signs 32 0xb0525042b271b7a042a0b1a0ba80a280a840a14080baa0b8b0a882b5a174b2a371838743b052b271a840874085403240b3a854a7a374a07450747143704342712130)) = box10459_4_gram8_run0 := by decide +kernel

private def box10459_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram8_run0.bind (run row10459Orientation.signs 1 0xb052))).map Grid.toRows)
private def box10459_4_gram8_run32 : Option (Grid 12) := box10459_4_gram8_run32Rows.map Grid.ofRows
private theorem box10459_4_gram8_run32_eq : (box10459_4_gram8_run0.bind (run row10459Orientation.signs 1 0xb052)) = box10459_4_gram8_run32 := by decide +kernel

private theorem box10459_4_gram8_run : box10459_4_gram6_right.bind (run row10459Orientation.signs 33 0xb0525042b271b7a042a0b1a0ba80a280a840a14080baa0b8b0a882b5a174b2a371838743b052b271a840874085403240b3a854a7a374a07450747143704342712130) = box10459_4_gram8_run32 :=
  run_from_eq row10459Orientation.signs 32 1 0xb0525042b271b7a042a0b1a0ba80a280a840a14080baa0b8b0a882b5a174b2a371838743b052b271a840874085403240b3a854a7a374a07450747143704342712130 box10459_4_gram8_run0_eq (box10459_4_gram8_run32_eq)

def box10459_4_gram8 : Tree 12 := .close 33 0xb0525042b271b7a042a0b1a0ba80a280a840a14080baa0b8b0a882b5a174b2a371838743b052b271a840874085403240b3a854a7a374a07450747143704342712130
private theorem box10459_4_gram8_checked : box10459_4_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_4_gram8_run (by decide +kernel)

def box10459_4_gram6 : Tree 12 := .split 15 0x32404210213032404210213032404210b184b4a3b3a8a840a04380434031 4 7 (-97541688923005) box10459_4_gram7 box10459_4_gram8
private theorem box10459_4_gram6_checked : box10459_4_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_4_gram6_run box10459_4_gram6_left_eq box10459_4_gram6_right_eq box10459_4_gram7_checked box10459_4_gram8_checked

def box10459_4_gram4 : Tree 12 := .split 3 0x7054a04154a7 3 4 (68133938857597) box10459_4_gram5 box10459_4_gram6
private theorem box10459_4_gram4_checked : box10459_4_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_4_gram4_run box10459_4_gram4_left_eq box10459_4_gram4_right_eq box10459_4_gram5_checked box10459_4_gram6_checked

private def box10459_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram3_right.bind (run row10459Orientation.signs 32 0xa052a2b0b2a0ba80a84080baa0b8b0a8a074a254b052b271b7957495b184b08450747183b453874095a77495a9745374a0434271a0412170534095a75497a1977495a9747043))).map Grid.toRows)
private def box10459_4_gram9_run0 : Option (Grid 12) := box10459_4_gram9_run0Rows.map Grid.ofRows
private theorem box10459_4_gram9_run0_eq : (box10459_4_gram3_right.bind (run row10459Orientation.signs 32 0xa052a2b0b2a0ba80a84080baa0b8b0a8a074a254b052b271b7957495b184b08450747183b453874095a77495a9745374a0434271a0412170534095a75497a1977495a9747043)) = box10459_4_gram9_run0 := by decide +kernel

private def box10459_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram9_run0.bind (run row10459Orientation.signs 3 0xa052a2b0b2a0))).map Grid.toRows)
private def box10459_4_gram9_run32 : Option (Grid 12) := box10459_4_gram9_run32Rows.map Grid.ofRows
private theorem box10459_4_gram9_run32_eq : (box10459_4_gram9_run0.bind (run row10459Orientation.signs 3 0xa052a2b0b2a0)) = box10459_4_gram9_run32 := by decide +kernel

private theorem box10459_4_gram9_run : box10459_4_gram3_right.bind (run row10459Orientation.signs 35 0xa052a2b0b2a0ba80a84080baa0b8b0a8a074a254b052b271b7957495b184b08450747183b453874095a77495a9745374a0434271a0412170534095a75497a1977495a9747043) = box10459_4_gram9_run32 :=
  run_from_eq row10459Orientation.signs 32 3 0xa052a2b0b2a0ba80a84080baa0b8b0a8a074a254b052b271b7957495b184b08450747183b453874095a77495a9745374a0434271a0412170534095a75497a1977495a9747043 box10459_4_gram9_run0_eq (box10459_4_gram9_run32_eq)

def box10459_4_gram9 : Tree 12 := .close 35 0xa052a2b0b2a0ba80a84080baa0b8b0a8a074a254b052b271b7957495b184b08450747183b453874095a77495a9745374a0434271a0412170534095a75497a1977495a9747043
private theorem box10459_4_gram9_checked : box10459_4_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box10459_4_gram9_run (by decide +kernel)

def box10459_4_gram3 : Tree 12 := .split 13 0x42104031438040314380a1838031403143808143403143804031 4 7 (-78263018015161) box10459_4_gram4 box10459_4_gram9
private theorem box10459_4_gram3_checked : box10459_4_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_4_gram3_run box10459_4_gram3_left_eq box10459_4_gram3_right_eq box10459_4_gram4_checked box10459_4_gram9_checked

private def box10459_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram2_right.bind (run row10459Orientation.signs 32 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a8403240a14021304310b3a8b0a8a0438043504342314031a840324021304310539793a4a0438043a04142314031324043104210a18381434031431042a340314310))).map Grid.toRows)
private def box10459_4_gram10_run0 : Option (Grid 12) := box10459_4_gram10_run0Rows.map Grid.ofRows
private theorem box10459_4_gram10_run0_eq : (box10459_4_gram2_right.bind (run row10459Orientation.signs 32 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a8403240a14021304310b3a8b0a8a0438043504342314031a840324021304310539793a4a0438043a04142314031324043104210a18381434031431042a340314310)) = box10459_4_gram10_run0 := by decide +kernel

private def box10459_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram10_run0.bind (run row10459Orientation.signs 32 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a840))).map Grid.toRows)
private def box10459_4_gram10_run32 : Option (Grid 12) := box10459_4_gram10_run32Rows.map Grid.ofRows
private theorem box10459_4_gram10_run32_eq : (box10459_4_gram10_run0.bind (run row10459Orientation.signs 32 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a840)) = box10459_4_gram10_run32 := by decide +kernel

private def box10459_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_4_gram10_run32.bind (run row10459Orientation.signs 1 0xb096))).map Grid.toRows)
private def box10459_4_gram10_run64 : Option (Grid 12) := box10459_4_gram10_run64Rows.map Grid.ofRows
private theorem box10459_4_gram10_run64_eq : (box10459_4_gram10_run32.bind (run row10459Orientation.signs 1 0xb096)) = box10459_4_gram10_run64 := by decide +kernel

private theorem box10459_4_gram10_run : box10459_4_gram2_right.bind (run row10459Orientation.signs 65 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a8403240a14021304310b3a8b0a8a0438043504342314031a840324021304310539793a4a0438043a04142314031324043104210a18381434031431042a340314310) = box10459_4_gram10_run64 :=
  run_from_eq row10459Orientation.signs 32 33 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a8403240a14021304310b3a8b0a8a0438043504342314031a840324021304310539793a4a0438043a04142314031324043104210a18381434031431042a340314310 box10459_4_gram10_run0_eq (run_from_eq row10459Orientation.signs 32 1 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a840 box10459_4_gram10_run32_eq (box10459_4_gram10_run64_eq))

def box10459_4_gram10 : Tree 12 := .close 65 0xb096b0846072b432b9714231b721b94032402130b420b4a8b3a8b1a8b0a872a542a591a490a4b184a2b3b2a3a243a1438143a04380437043b05242314031b4a0a8403240a14021304310b3a8b0a8a0438043504342314031a840324021304310539793a4a0438043a04142314031324043104210a18381434031431042a340314310
private theorem box10459_4_gram10_checked : box10459_4_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_4_gram10_run (by decide +kernel)

def box10459_4_gram2 : Tree 12 := .split 9 0xa97440314380431040314380431040314380 3 4 (91021476941440) box10459_4_gram3 box10459_4_gram10
private theorem box10459_4_gram2_checked : box10459_4_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_4_gram2_run box10459_4_gram2_left_eq box10459_4_gram2_right_eq box10459_4_gram3_checked box10459_4_gram10_checked

def box10459_4_gram0 : Tree 12 := .split 7 0xb0832130b3a842969276a0833270 4 7 (-116820359830849) box10459_4_gram1 box10459_4_gram2
private theorem box10459_4_gram0_checked : box10459_4_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_4_start = true :=
  Tree.checkToFrom_split_eq box10459_4_gram0_run box10459_4_gram0_left_eq box10459_4_gram0_right_eq box10459_4_gram1_checked box10459_4_gram2_checked

def box10459_4 : CoherenceTree 12 := .box box10459_4_gram0

theorem box10459_4_checked : box10459_4.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10459_4_gram0)
    box10459_4_start_eq box10459_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
